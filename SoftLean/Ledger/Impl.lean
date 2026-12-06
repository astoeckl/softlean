import Std.Data.HashMap
import Std.Data.HashSet
import SoftLean.Ledger.Spec
/-!
# Buchungskern – Implementierung (NICHT vertrauenswürdig, KI-erzeugt)

Hält Salden in einer Hashtabelle, statt bei jeder Abfrage das Journal
zu durchlaufen, prüft Untergrenzen nur für die Konten, die eine Buchung
berührt, und merkt sich stornierte Einträge in einer Hashmenge, statt das
Journal danach zu durchsuchen. Dass das der Spezifikation entspricht,
zeigt `Proof.lean`.
-/
namespace SoftLean.Ledger

structure State where
  balances : Std.HashMap Account Int := {}
  journal : Array Entry := #[]
  storniert : Std.HashSet Nat := {}

def applyPosting (m : Std.HashMap Account Int) (p : Posting) : Std.HashMap Account Int :=
  m.insert p.account (m.getD p.account 0 + p.amount)

def floorOk (C : Chart) (a : Account) (v : Int) : Bool :=
  match C.floor a with
  | none => true
  | some m => decide (m ≤ v)

def check (C : Chart) (s : State) (t : Txn) : Bool :=
  let m' := t.postings.foldl applyPosting s.balances
  decide (t.total = 0) &&
    t.postings.all (fun p =>
      C.accounts.contains p.account && floorOk C p.account (m'.getD p.account 0))

def markiere (h : Std.HashSet Nat) : Option Nat → Std.HashSet Nat
  | none => h
  | some i => h.insert i

/-- Buchung `t` prüfen und verbuchen; `von` ist die Nummer des stornierten Eintrags. -/
def tryTxn (C : Chart) (s : State) (t : Txn) (von : Option Nat) : Option State :=
  if check C s t then
    some { balances := t.postings.foldl applyPosting s.balances
           journal := s.journal.push ⟨t, von⟩
           storniert := markiere s.storniert von }
  else none

def post (C : Chart) (s : State) : Request → Option State
  | .buchung t => tryTxn C s t none
  | .storno i =>
    match s.journal[i]? with
    | none => none
    | some o =>
      if o.stornoVon.isNone && !s.storniert.contains i then
        tryTxn C s o.txn.reverse (some i)
      else none

def balance (s : State) (a : Account) : Int := s.balances.getD a 0

def size (s : State) : Nat := s.journal.size

def impl (C : Chart) : Impl :=
  { State := State, empty := {}, post := post C, balance := balance, size := size }

end SoftLean.Ledger
