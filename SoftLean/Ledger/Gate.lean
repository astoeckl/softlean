import SoftLean.Audit
import SoftLean.Ledger.Proof
import SoftLean.Ledger.Store
import SoftLean.Ledger.Book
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
  Justified.not_accepts exists_reason error_not_accepts
  replay_journal replay_reachable journalOf_eq decode_encode
  load_save load_save_same load_reachable
  Book.conservation Book.floors Book.load_save floorIn_nonpos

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

def run (rs : List Request) : Except Reason State :=
  rs.foldlM (post exampleChart) {}

/-- The state after `rs`, if every request was accepted. -/
def after (rs : List Request) : Option State := (run rs).toOption

/-- The reason for which the sequence `rs` was rejected, if it was. -/
def reason (rs : List Request) : Option Reason :=
  match run rs with
  | .ok _ => none
  | .error ρ => some ρ

def tx (t : Txn) : Request := .txn t

#guard (after [tx deposit, tx withdrawal]).map (balance · 1) = some 80000
#guard (after [tx deposit, tx withdrawal]).map (balance · 3) = some 20000
#guard (after [tx deposit, tx withdrawal]).map size = some 2
#guard reason [tx unbalanced] = some .unbalanced
#guard reason [tx unknownAccount] = some (.unknownAccount 99)
#guard reason [tx deposit, tx tooMuch] = some (.belowFloor 1)
#guard reason [tx deposit, tx withdrawal, tx cashEmpty] = some (.belowFloor 3)
-- an overdraft within the limit is allowed: bank at -500.00
#guard (after [tx ⟨[⟨3, 50000⟩, ⟨1, -50000⟩]⟩]).map (balance · 1) = some (-50000)

-- reversing entry 1 (the withdrawal) restores the balances
#guard (after [tx deposit, tx withdrawal, .reversal 1]).map (balance · 1) = some 100000
#guard (after [tx deposit, tx withdrawal, .reversal 1]).map (balance · 3) = some 0
-- the same entry cannot be reversed a second time
#guard reason [tx deposit, tx withdrawal, .reversal 1, .reversal 1] = some .alreadyReversed
-- not even if something else was posted in between
#guard reason [tx deposit, tx withdrawal, .reversal 1, tx withdrawal, .reversal 1]
  = some .alreadyReversed
-- the second withdrawal (entry 3) is an entry of its own and can be reversed
#guard (after [tx deposit, tx withdrawal, .reversal 1, tx withdrawal, .reversal 3]).isSome
-- a reversal entry (entry 2) cannot itself be reversed
#guard reason [tx deposit, tx withdrawal, .reversal 1, .reversal 2] = some .isReversal
-- an entry that does not exist cannot be reversed
#guard reason [tx deposit, .reversal 5] = some .noSuchEntry
-- a reversal can fail at a floor: the deposit (entry 0) has already been partly
-- withdrawn, the bank would drop to -1200.00
#guard reason [tx deposit, tx withdrawal, tx withdrawal, tx withdrawal, .reversal 0]
  = some (.belowFloor 1)

-- reading the journal: entry 2 is the reversal of entry 1, entry 3 does not exist
#guard (after [tx deposit, tx withdrawal, .reversal 1]).map
  (fun s => (entry s 2).map (·.reversalOf)) = some (some (some 1))
#guard (after [tx deposit, tx withdrawal, .reversal 1]).map
  (fun s => (entry s 3).isNone) = some true

-- Persistence

/-- The recovery theorem, applied to the concrete implementation. -/
example (C : Chart) {s : State} {j : Journal} (hr : Reachable C (impl C) s j) :
    ∃ s', load (impl C) (save (impl C) s) = .ok s' ∧ Reachable C (impl C) s' j :=
  load_save (correct C) hr

def stored (rs : List Request) : Option Stored :=
  (after rs).map (save (impl exampleChart))

/-- Load a stored ledger; on success the balance of account `a`. -/
def loadBalance (st : Stored) (a : Account) : Option Int :=
  (load (impl exampleChart) st).toOption.map (balance · a)

/-- The error with which loading a stored ledger fails, if it does. -/
def loadError (st : Stored) : Option LoadError :=
  match load (impl exampleChart) st with
  | .ok _ => none
  | .error e => some e

-- the stored form: one line per request
#guard stored [tx deposit, tx withdrawal, .reversal 1] = some
  [["0", "1", "100000", "2", "-100000"], ["0", "3", "20000", "1", "-20000"], ["1", "1"]]
-- loading it restores the balances
#guard (stored [tx deposit, tx withdrawal, .reversal 1]).map (loadBalance · 1)
  = some (some 100000)
-- a stored request that breaks the rules is rejected when loading
#guard loadError [["0", "1", "500", "2", "-400"]] = some (.rejected .unbalanced)
#guard loadError [["0", "1", "100000", "2", "-100000"], ["1", "0"], ["1", "0"]]
  = some (.rejected .alreadyReversed)
-- lines that are not requests are malformed
#guard loadError [["7"]] = some .malformed
#guard loadError [["0", "1", "x"]] = some .malformed
#guard loadError [["0", "1", "500", "2"]] = some .malformed

-- Building a chart at run time

def built (rows : List (Account × Option Int)) : Option ChartError :=
  match Chart.build rows with
  | .ok _ => none
  | .error e => some e

#guard built [(1, some (-50000)), (2, none), (3, some 0)] = none
#guard built [(1, none), (2, none), (1, some 0)] = some .duplicateAccount
#guard built [(1, some 100), (2, none)] = some .positiveFloor
#guard (Chart.build [(1, some (-50000)), (2, none)]).toOption.map (·.floor 1)
  = some (some (-50000))

end SoftLean.Ledger
