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

/-- Why a request was rejected. -/
inductive Reason where
  /-- debit and credit of the transaction differ -/
  | unbalanced
  /-- the transaction names account `a`, which is not in the chart -/
  | unknownAccount (a : Account)
  /-- account `a` would drop below its floor -/
  | belowFloor (a : Account)
  /-- there is no journal entry with the given number -/
  | noSuchEntry
  /-- the entry to be reversed is itself a reversal -/
  | isReversal
  /-- the entry has already been reversed -/
  | alreadyReversed
  deriving Repr, DecidableEq

/-- `TxnViolates C j t ρ`: at journal `j`, reason `ρ` truly applies to the
transaction `t`, i.e. `t` violates the corresponding condition of `Admissible`. -/
inductive TxnViolates (C : Chart) (j : Journal) (t : Txn) : Reason → Prop
  | unbalanced : ¬ t.Balanced → TxnViolates C j t .unbalanced
  | unknownAccount (p : Posting) :
      p ∈ t.postings → p.account ∉ C.accounts →
      TxnViolates C j t (.unknownAccount p.account)
  | belowFloor (a : Account) (m : Int) :
      a ∈ C.accounts → C.floor a = some m → balanceOf j a + t.delta a < m →
      TxnViolates C j t (.belowFloor a)

/-- `Justified C j r ρ`: at journal `j`, reason `ρ` truly applies to the
request `r`. If several reasons apply, each of them is justified; the
specification does not prescribe which one an implementation reports. -/
inductive Justified (C : Chart) (j : Journal) : Request → Reason → Prop
  | txn (t : Txn) (ρ : Reason) :
      TxnViolates C j t ρ → Justified C j (.txn t) ρ
  | noSuchEntry (i : Nat) :
      j[i]? = none → Justified C j (.reversal i) .noSuchEntry
  | isReversal (i : Nat) (o : Entry) :
      j[i]? = some o → o.reversalOf ≠ none → Justified C j (.reversal i) .isReversal
  | alreadyReversed (i : Nat) (e : Entry) :
      e ∈ j → e.reversalOf = some i → Justified C j (.reversal i) .alreadyReversed
  | reversal (i : Nat) (o : Entry) (ρ : Reason) :
      j[i]? = some o → TxnViolates C j o.txn.reverse ρ →
      Justified C j (.reversal i) ρ

/-- The interface an implementation has to provide. -/
structure Impl where
  /-- internal state, free to choose -/
  State : Type
  /-- empty ledger -/
  empty : State
  /-- execute a request; `.error ρ` = rejected for reason `ρ` -/
  post : State → Request → Except Reason State
  /-- query a balance -/
  balance : State → Account → Int
  /-- number of journal entries; the next entry gets this number -/
  size : State → Nat
  /-- read the journal entry with number `i`, if it exists -/
  entry : State → Nat → Option Entry

/-- `Reachable C I s j`: state `s` is reachable from the empty ledger through
admissible requests, and `j` is the journal that resulted. -/
inductive Reachable (C : Chart) (I : Impl) : I.State → Journal → Prop
  | empty : Reachable C I I.empty []
  | step {s s' : I.State} {j : Journal} {r : Request} {e : Entry} :
      Reachable C I s j → I.post s r = .ok s' → Accepts C j r e →
      Reachable C I s' (j ++ [e])

/-- **The specification.** An implementation is correct for the chart `C` if it
1. accepts every admissible request,
2. rejects every inadmissible request,
3. reports only reasons that truly apply,
4. always returns exactly the journal balance as the balance,
5. always returns the length of the journal as the size,
6. returns exactly the journal entries when read. -/
structure Correct (C : Chart) (I : Impl) : Prop where
  accepts : ∀ {s j} (r : Request) (e : Entry),
    Reachable C I s j → Accepts C j r e → ∃ s', I.post s r = .ok s'
  rejects : ∀ {s j} (r : Request),
    Reachable C I s j → (∀ e, ¬ Accepts C j r e) → ∃ ρ, I.post s r = .error ρ
  reason_valid : ∀ {s j} (r : Request) (ρ : Reason),
    Reachable C I s j → I.post s r = .error ρ → Justified C j r ρ
  balance_eq : ∀ {s j}, Reachable C I s j → ∀ a, I.balance s a = balanceOf j a
  size_eq : ∀ {s j}, Reachable C I s j → I.size s = j.length
  entry_eq : ∀ {s j}, Reachable C I s j → ∀ i, I.entry s i = j[i]?

end SoftLean.Ledger
