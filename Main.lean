import SoftLean
open SoftLean.Ledger

def describe : Reason → String
  | .unbalanced => "debit and credit differ"
  | .unknownAccount a => s!"account {a} is not in the chart"
  | .belowFloor a => s!"account {a} would drop below its floor"
  | .noSuchEntry => "no such journal entry"
  | .isReversal => "the entry is itself a reversal"
  | .alreadyReversed => "the entry has already been reversed"

def report (name : String) (s : State) (r : Request) : IO State := do
  match post exampleChart s r with
  | .ok s' =>
    IO.println s!"{name}: posted"
    return s'
  | .error ρ =>
    IO.println s!"{name}: REJECTED ({describe ρ})"
    return s

def main : IO Unit := do
  let s : State := {}
  let s ← report "0: deposit 1000.00 into the bank" s (.txn deposit)
  let s ← report "1: withdrawal 200.00 to cash" s (.txn withdrawal)
  let s ← report "unbalanced transaction" s (.txn unbalanced)
  let s ← report "transaction on unknown account 99" s (.txn unknownAccount)
  let s ← report "withdrawal 2000.00 (over the limit)" s (.txn tooMuch)
  let s ← report "2: reversal of entry 1" s (.reversal 1)
  let s ← report "reversal of entry 1, second attempt" s (.reversal 1)
  let s ← report "reversal of the reversal entry (entry 2)" s (.reversal 2)
  let s ← report "reversal of entry 7" s (.reversal 7)
  IO.println s!"journal entries: {size s}"
  for i in [0:size s] do
    match entry s i with
    | some e =>
      let kind := match e.reversalOf with
        | some k => s!"reversal of entry {k}"
        | none => "transaction"
      IO.println s!"  entry {i}: {kind}, {e.txn.postings.length} postings"
    | none => pure ()
  for a in exampleChart.accounts do
    IO.println s!"account {a}: {balance s a}"
  IO.println s!"sum: {(exampleChart.accounts.map (balance s)).sum}"
  IO.println "stored form:"
  let st := save (impl exampleChart) s
  for line in st do
    IO.println s!"  {" ".intercalate line}"
  match load (impl exampleChart) st with
  | .ok s' =>
    let same := exampleChart.accounts.all (fun a => balance s' a == balance s a)
    IO.println s!"loaded again: {size s'} entries, balances unchanged: {same}"
  | .error _ => IO.println "loading failed"
