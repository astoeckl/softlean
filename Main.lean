import SoftLean
open SoftLean.Ledger

def report (name : String) (s : State) (r : Request) : IO State := do
  match post exampleChart s r with
  | some s' =>
    IO.println s!"{name}: posted"
    return s'
  | none =>
    IO.println s!"{name}: REJECTED"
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
  IO.println s!"journal entries: {size s}"
  for a in exampleChart.accounts do
    IO.println s!"account {a}: {balance s a}"
  IO.println s!"sum: {(exampleChart.accounts.map (balance s)).sum}"
