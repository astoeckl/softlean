import SoftLean
open SoftLean.Ledger

def zeige (name : String) (s : State) (t : Txn) : IO State := do
  match post beispielPlan s t with
  | some s' =>
    IO.println s!"{name}: verbucht"
    return s'
  | none =>
    IO.println s!"{name}: ABGELEHNT"
    return s

def main : IO Unit := do
  let s : State := {}
  let s ← zeige "Einlage 1000,00 auf Bank" s einlage
  let s ← zeige "Abhebung 200,00 in die Kasse" s abhebung
  let s ← zeige "Unausgeglichene Buchung" s unausgeglichen
  let s ← zeige "Buchung auf unbekanntes Konto 99" s unbekannt
  let s ← zeige "Abhebung 2000,00 (über dem Limit)" s zuViel
  let s ← zeige "Storno der Abhebung" s abhebung.reverse
  for a in beispielPlan.accounts do
    IO.println s!"Konto {a}: {balance s a}"
  IO.println s!"Summe: {(beispielPlan.accounts.map (balance s)).sum}"
