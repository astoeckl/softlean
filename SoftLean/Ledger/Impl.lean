import Std.Data.HashMap
import Std.Data.HashSet
import SoftLean.Ledger.Spec
/-!
# Ledger core – implementation (NOT trusted, AI-generated)

Keeps balances in a hash map instead of walking the journal on every query,
checks floors only for the accounts a transaction touches, and remembers
reversed entries in a hash set instead of searching the journal for them.
`Proof.lean` shows that this matches the specification.
-/
namespace SoftLean.Ledger

structure State where
  balances : Std.HashMap Account Int := {}
  journal : Array Entry := #[]
  reversed : Std.HashSet Nat := {}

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

def mark (h : Std.HashSet Nat) : Option Nat → Std.HashSet Nat
  | none => h
  | some i => h.insert i

/-- Check and post transaction `t`; `ref` is the number of the reversed entry. -/
def tryTxn (C : Chart) (s : State) (t : Txn) (ref : Option Nat) : Option State :=
  if check C s t then
    some { balances := t.postings.foldl applyPosting s.balances
           journal := s.journal.push ⟨t, ref⟩
           reversed := mark s.reversed ref }
  else none

def post (C : Chart) (s : State) : Request → Option State
  | .txn t => tryTxn C s t none
  | .reversal i =>
    match s.journal[i]? with
    | none => none
    | some o =>
      if o.reversalOf.isNone && !s.reversed.contains i then
        tryTxn C s o.txn.reverse (some i)
      else none

def balance (s : State) (a : Account) : Int := s.balances.getD a 0

def size (s : State) : Nat := s.journal.size

def impl (C : Chart) : Impl :=
  { State := State, empty := {}, post := post C, balance := balance, size := size }

end SoftLean.Ledger
