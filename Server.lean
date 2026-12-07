import Lean.Data.Json
import SoftLean
/-!
# ledgerd – the ledger core as a process (NOT verified)

Reads one JSON request per line from standard input and writes one JSON
response per line to standard output. Accepted requests are appended to a
journal file; at start the file is loaded by replaying it through the core.

Nothing in this file is proved. What the type checker enforces: the ledger is
held as a `Book`, so it can only come from `Book.load` and `Book.post`, and is
therefore always a reachable state of the verified core.

Usage: `ledgerd <chart.json> <journal file>`
-/
open Lean (Json toJson)
open SoftLean.Ledger

/-- An account as described in the chart file. The name is only passed through. -/
structure AccountInfo where
  id : Nat
  name : String
  floor : Option Int

def parseChart (text : String) : Except String (List AccountInfo) := do
  let j ← Json.parse text
  let arr ← (← j.getObjVal? "accounts").getArr?
  arr.toList.mapM fun a => do
    let id ← (← a.getObjVal? "id").getNat?
    let name := match a.getObjVal? "name" with
      | .ok (.str s) => s
      | _ => s!"Account {id}"
    let floor ← match a.getObjVal? "floor" with
      | .ok .null => pure none
      | .ok f => some <$> f.getInt?
      | .error _ => pure none
    pure ⟨id, name, floor⟩

def parsePostings (j : Json) : Except String (List Posting) := do
  let arr ← (← j.getObjVal? "postings").getArr?
  arr.toList.mapM fun p => do
    let account ← (← p.getObjVal? "account").getNat?
    let amount ← (← p.getObjVal? "amount").getInt?
    pure ⟨account, amount⟩

def reasonFields : Reason → List (String × Json)
  | .unbalanced =>
    [("reason", "unbalanced"), ("message", "debit and credit differ")]
  | .unknownAccount a =>
    [("reason", "unknownAccount"), ("account", toJson a),
     ("message", s!"account {a} is not in the chart")]
  | .belowFloor a =>
    [("reason", "belowFloor"), ("account", toJson a),
     ("message", s!"account {a} would drop below its floor")]
  | .noSuchEntry =>
    [("reason", "noSuchEntry"), ("message", "no such journal entry")]
  | .isReversal =>
    [("reason", "isReversal"), ("message", "the entry is itself a reversal")]
  | .alreadyReversed =>
    [("reason", "alreadyReversed"), ("message", "the entry has already been reversed")]

def failure (error : String) (fields : List (String × Json)) : Json :=
  Json.mkObj ([("ok", toJson false), ("error", toJson error)] ++ fields)

def success (fields : List (String × Json)) : Json :=
  Json.mkObj (("ok", toJson true) :: fields)

def entryJson (i : Nat) (e : Entry) : Json :=
  Json.mkObj [
    ("entry", toJson i),
    ("reversalOf", match e.reversalOf with
      | some k => toJson k
      | none => Json.null),
    ("postings", Json.arr (e.txn.postings.map (fun p =>
      Json.mkObj [("account", toJson p.account), ("amount", toJson p.amount)])).toArray)]

def journalJson {C : Chart} (b : Book C) : Json :=
  Json.arr ((List.range b.size).filterMap (fun i => (b.entry i).map (entryJson i))).toArray

def balancesJson {C : Chart} (infos : List AccountInfo) (b : Book C) : Json :=
  Json.arr (infos.map (fun a =>
    Json.mkObj [
      ("account", toJson a.id),
      ("name", toJson a.name),
      ("floor", match a.floor with
        | some m => toJson m
        | none => Json.null),
      ("balance", toJson (b.balance a.id))])).toArray

/-- A request that changes the ledger, or a query. -/
inductive Command where
  | change (r : Request)
  | balances
  | journal

def parseCommand (line : String) : Except String Command := do
  let j ← Json.parse line
  let op ← (← j.getObjVal? "op").getStr?
  match op with
  | "post" => return .change (.txn ⟨← parsePostings j⟩)
  | "reverse" => return .change (.reversal (← (← j.getObjVal? "entry").getNat?))
  | "balances" => return .balances
  | "journal" => return .journal
  | other => throw s!"unknown op '{other}'"

/-- The journal file as lines of tokens. A missing file is an empty journal. -/
def readStored (path : System.FilePath) : IO Stored := do
  if !(← path.pathExists) then return []
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").filterMap fun line =>
    let tokens := (line.splitOn " ").filter (· ≠ "")
    if tokens.isEmpty then none else some tokens

def storedLine (r : Request) : String :=
  " ".intercalate (renderLine (encodeRequest r))

def serve (C : Chart) (infos : List AccountInfo) (start : Book C)
    (journalPath : System.FilePath) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let file ← IO.FS.Handle.mk journalPath .append
  let reply (j : Json) : IO Unit := do
    stdout.putStrLn j.compress
    stdout.flush
  reply (success [("ready", toJson true), ("entries", toJson start.size)])
  let mut book := start
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.all Char.isWhitespace then continue
    match parseCommand line with
    | .error msg => reply (failure "badRequest" [("message", toJson msg)])
    | .ok .balances =>
      reply (success [("balances", balancesJson infos book),
        ("sum", toJson (C.accounts.map book.balance).sum)])
    | .ok .journal => reply (success [("journal", journalJson book)])
    | .ok (.change r) =>
      match book.post r with
      | .error ρ => reply (failure "rejected" (reasonFields ρ))
      | .ok next =>
        -- write first, then switch to the new state: what was answered with
        -- "ok" is in the file
        let written ← try
            file.putStrLn (storedLine r)
            file.flush
            pure true
          catch _ => pure false
        if written then
          reply (success [("entry", toJson book.size)])
          book := next
        else
          reply (failure "storage" [("message", "could not write the journal file")])

def chartErrorText : ChartError → String
  | .duplicateAccount => "an account number occurs twice"
  | .positiveFloor => "a floor is above 0"

def loadErrorText : LoadError → String
  | .malformed => "a line is not a request"
  | .rejected ρ =>
    match (reasonFields ρ).lookup "message" with
    | some (.str m) => s!"a stored request was rejected: {m}"
    | _ => "a stored request was rejected"

def main (args : List String) : IO UInt32 := do
  let [chartPath, journalPath] := args
    | IO.eprintln "usage: ledgerd <chart.json> <journal file>"
      return 2
  let infos ← match parseChart (← IO.FS.readFile chartPath) with
    | .ok infos => pure infos
    | .error msg =>
      IO.eprintln s!"chart file: {msg}"
      return 1
  let C ← match Chart.build (infos.map (fun a => (a.id, a.floor))) with
    | .ok C => pure C
    | .error e =>
      IO.eprintln s!"chart file: {chartErrorText e}"
      return 1
  let book : Book C ← match Book.load (← readStored journalPath) with
    | .ok b => pure b
    | .error e =>
      IO.eprintln s!"journal file: {loadErrorText e}"
      return 1
  serve C infos book journalPath
  return 0
