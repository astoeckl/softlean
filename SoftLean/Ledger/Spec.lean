/-!
# Ledger core – specification (TRUSTED PART)

This file is the only thing a human has to read and judge to be right.
It contains no implementation and no proof, only the statement of what a
correct ledger core is.

Model: double-entry bookkeeping. Amounts are integers in the smallest
currency unit (cents). Positive = debit, negative = credit.
-/
namespace SoftLean.Ledger

/-- An account, identified by its number. -/
abbrev Account := Nat

/-- A posting: an amount on an account. -/
structure Posting where
  account : Account
  amount : Int
  deriving Repr, DecidableEq

/-- A transaction: several postings that belong together. -/
structure Txn where
  postings : List Posting
  deriving Repr

/-- Sum of the amounts of those postings in a list that concern account `a`. -/
def sumFor (ps : List Posting) (a : Account) : Int :=
  ((ps.filter (fun p => p.account = a)).map (·.amount)).sum

/-- Sum of all amounts of a transaction. -/
def Txn.total (t : Txn) : Int := (t.postings.map (·.amount)).sum

/-- A transaction is balanced if debit = credit, i.e. the sum is 0. -/
def Txn.Balanced (t : Txn) : Prop := t.total = 0

/-- Effect of a transaction on account `a`. -/
def Txn.delta (t : Txn) (a : Account) : Int := sumFor t.postings a

/-- The reverse of `t`: the same postings with the sign flipped. -/
def Txn.reverse (t : Txn) : Txn :=
  ⟨t.postings.map (fun p => ⟨p.account, -p.amount⟩)⟩

/-- A journal entry: the posted transaction and, if it is a reversal, the
number of the entry it reverses. -/
structure Entry where
  txn : Txn
  reversalOf : Option Nat
  deriving Repr

/-- The journal: all accepted entries in order. The number of an entry is its
position, starting at 0. -/
abbrev Journal := List Entry

/-- The balance of an account according to the journal. This is the reference
definition. -/
def balanceOf (j : Journal) (a : Account) : Int := (j.map (·.txn.delta a)).sum

/-- The chart of accounts: which accounts exist and which floor their balance has.

`floor a = some m` means: the balance of `a` must never drop below `m`
(`some 0` = no overdraft, `some (-50000)` = overdraft up to 500.00).
`floor a = none` means: no limit. A floor above 0 is not allowed, because
otherwise the empty ledger would already be invalid. -/
structure Chart where
  accounts : List Account
  nodup : accounts.Nodup
  floor : Account → Option Int
  floor_nonpos : ∀ a m, floor a = some m → m ≤ 0

/-- The balances `bal` respect all floors of the chart. -/
def FloorsOk (C : Chart) (bal : Account → Int) : Prop :=
  ∀ a ∈ C.accounts, ∀ m, C.floor a = some m → m ≤ bal a

/-- A transaction `t` is admissible at journal `j` if
1. it is balanced,
2. it only names accounts from the chart,
3. all floors hold after posting it. -/
structure Admissible (C : Chart) (j : Journal) (t : Txn) : Prop where
  balanced : t.Balanced
  known : ∀ p ∈ t.postings, p.account ∈ C.accounts
  floors : FloorsOk C (fun a => balanceOf j a + t.delta a)

/-- What one can ask of the ledger core. -/
inductive Request where
  /-- post a new transaction -/
  | txn (t : Txn)
  /-- reverse the journal entry with number `i` -/
  | reversal (i : Nat)
  deriving Repr

/-- `Accepts C j r e`: at journal `j`, request `r` is admissible and leads to
the new journal entry `e`.

Reversing entry `i` is admissible if
1. entry `i` exists,
2. it is not itself a reversal,
3. it has not been reversed yet,
4. its reverse transaction is admissible (in particular respects the floors). -/
inductive Accepts (C : Chart) (j : Journal) : Request → Entry → Prop
  | txn (t : Txn) :
      Admissible C j t → Accepts C j (.txn t) ⟨t, none⟩
  | reversal (i : Nat) (o : Entry) :
      j[i]? = some o →
      o.reversalOf = none →
      (∀ e ∈ j, e.reversalOf ≠ some i) →
      Admissible C j o.txn.reverse →
      Accepts C j (.reversal i) ⟨o.txn.reverse, some i⟩

/-- The interface an implementation has to provide. -/
structure Impl where
  /-- internal state, free to choose -/
  State : Type
  /-- empty ledger -/
  empty : State
  /-- execute a request; `none` = rejected -/
  post : State → Request → Option State
  /-- query a balance -/
  balance : State → Account → Int
  /-- number of journal entries; the next entry gets this number -/
  size : State → Nat

/-- `Reachable C I s j`: state `s` is reachable from the empty ledger through
admissible requests, and `j` is the journal that resulted. -/
inductive Reachable (C : Chart) (I : Impl) : I.State → Journal → Prop
  | empty : Reachable C I I.empty []
  | step {s s' : I.State} {j : Journal} {r : Request} {e : Entry} :
      Reachable C I s j → I.post s r = some s' → Accepts C j r e →
      Reachable C I s' (j ++ [e])

/-- **The specification.** An implementation is correct for the chart `C` if it
1. accepts every admissible request,
2. rejects every inadmissible request,
3. always returns exactly the journal balance as the balance,
4. always returns the length of the journal as the size. -/
structure Correct (C : Chart) (I : Impl) : Prop where
  accepts : ∀ {s j} (r : Request) (e : Entry),
    Reachable C I s j → Accepts C j r e → (I.post s r).isSome
  rejects : ∀ {s j} (r : Request),
    Reachable C I s j → (∀ e, ¬ Accepts C j r e) → I.post s r = none
  balance_eq : ∀ {s j}, Reachable C I s j → ∀ a, I.balance s a = balanceOf j a
  size_eq : ∀ {s j}, Reachable C I s j → I.size s = j.length

end SoftLean.Ledger
