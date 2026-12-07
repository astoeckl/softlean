import SoftLean.Audit
import SoftLean.Ledger.Proof
/-!
# Ledger core – gate

Checked at build time: the main theorem has exactly the type from the
specification, and neither it nor the consequences depend on disallowed axioms.
In addition, executable examples as a plausibility check of the specification.
-/
namespace SoftLean.Ledger

example (C : Chart) : Correct C (impl C) := correct C

#assert_axioms correct conservation floors_respected untouched journal_valid
  reachable_of_post reversal_cancels reversal_once reversal_bound reverse_balanced

-- The consequences, applied to the concrete implementation
example (C : Chart) {s : State} {j : Journal} (hr : Reachable C (impl C) s j) :
    (C.accounts.map (balance s)).sum = 0 :=
  conservation (correct C) hr

example (C : Chart) {s : State} {j : Journal} (hr : Reachable C (impl C) s j) :
    FloorsOk C (balance s) :=
  floors_respected (correct C) hr

/-- Example chart: 1 = bank (overdraft up to 500.00), 2 = equity (no limit),
3 = cash (no overdraft). -/
def exampleChart : Chart where
  accounts := [1, 2, 3]
  nodup := by decide
  floor := fun a => if a = 1 then some (-50000) else if a = 3 then some 0 else none
  floor_nonpos := by
    intro a m h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · cases h

def deposit : Txn := ⟨[⟨1, 100000⟩, ⟨2, -100000⟩]⟩        -- 1000.00 paid into the bank
def withdrawal : Txn := ⟨[⟨3, 20000⟩, ⟨1, -20000⟩]⟩       -- 200.00 bank → cash
def unbalanced : Txn := ⟨[⟨1, 500⟩, ⟨2, -400⟩]⟩
def unknownAccount : Txn := ⟨[⟨1, 500⟩, ⟨99, -500⟩]⟩      -- account 99 does not exist
def tooMuch : Txn := ⟨[⟨3, 200000⟩, ⟨1, -200000⟩]⟩        -- bank would drop to -1000.00
def cashEmpty : Txn := ⟨[⟨1, 30000⟩, ⟨3, -30000⟩]⟩        -- cash would drop to -100.00

def run (rs : List Request) : Option State :=
  rs.foldlM (post exampleChart) {}

def tx (t : Txn) : Request := .txn t

#guard (run [tx deposit, tx withdrawal]).map (balance · 1) = some 80000
#guard (run [tx deposit, tx withdrawal]).map (balance · 3) = some 20000
#guard (run [tx deposit, tx withdrawal]).map size = some 2
#guard (run [tx unbalanced]).isNone
#guard (run [tx unknownAccount]).isNone
#guard (run [tx deposit, tx tooMuch]).isNone
#guard (run [tx deposit, tx withdrawal, tx cashEmpty]).isNone
-- an overdraft within the limit is allowed: bank at -500.00
#guard (run [tx ⟨[⟨3, 50000⟩, ⟨1, -50000⟩]⟩]).map (balance · 1) = some (-50000)

-- reversing entry 1 (the withdrawal) restores the balances
#guard (run [tx deposit, tx withdrawal, .reversal 1]).map (balance · 1) = some 100000
#guard (run [tx deposit, tx withdrawal, .reversal 1]).map (balance · 3) = some 0
-- the same entry cannot be reversed a second time
#guard (run [tx deposit, tx withdrawal, .reversal 1, .reversal 1]).isNone
-- not even if something else was posted in between
#guard (run [tx deposit, tx withdrawal, .reversal 1, tx withdrawal, .reversal 1]).isNone
-- the second withdrawal (entry 3) is an entry of its own and can be reversed
#guard (run [tx deposit, tx withdrawal, .reversal 1, tx withdrawal, .reversal 3]).isSome
-- a reversal entry (entry 2) cannot itself be reversed
#guard (run [tx deposit, tx withdrawal, .reversal 1, .reversal 2]).isNone
-- an entry that does not exist cannot be reversed
#guard (run [tx deposit, .reversal 5]).isNone
-- a reversal can fail at a floor: the deposit (entry 0) has already been partly
-- withdrawn, the bank would drop to -1200.00
#guard (run [tx deposit, tx withdrawal, tx withdrawal, tx withdrawal, .reversal 0]).isNone

end SoftLean.Ledger
