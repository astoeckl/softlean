import SoftLean
open SoftLean.Ledger

def zeige (name : String) (s : State) (r : Request) : IO State := do
  match post beispielPlan s r with
  | some s' =>
    IO.println s!"{name}: verbucht"
    return s'
  | none =>
    IO.println s!"{name}: ABGELEHNT"
    return s

def main : IO Unit := do
  let s : State := {}
  let s ← zeige "0: Einlage 1000,00 auf Bank" s (.buchung einlage)
  let s ← zeige "1: Abhebung 200,00 in die Kasse" s (.buchung abhebung)
  let s ← zeige "Unausgeglichene Buchung" s (.buchung unausgeglichen)
  let s ← zeige "Buchung auf unbekanntes Konto 99" s (.buchung unbekannt)
  let s ← zeige "Abhebung 2000,00 (über dem Limit)" s (.buchung zuViel)
  let s ← zeige "2: Storno von Eintrag 1" s (.storno 1)
  let s ← zeige "Storno von Eintrag 1, zweiter Versuch" s (.storno 1)
  let s ← zeige "Storno der Stornobuchung (Eintrag 2)" s (.storno 2)
  IO.println s!"Journaleinträge: {size s}"
  for a in beispielPlan.accounts do
    IO.println s!"Konto {a}: {balance s a}"
  IO.println s!"Summe: {(beispielPlan.accounts.map (balance s)).sum}"
