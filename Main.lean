import SoftLean
open SoftLean.Ledger

def zeige (name : String) (s : State) (t : Txn) : IO State := do
  match post s t with
  | some s' =>
    IO.println s!"{name}: verbucht"
    return s'
  | none =>
    IO.println s!"{name}: ABGELEHNT (Soll ≠ Haben)"
    return s

def main : IO Unit := do
  let s : State := {}
  let s ← zeige "Miete 800,00" s ⟨[⟨1, 80000⟩, ⟨2, -80000⟩]⟩
  let s ← zeige "Fehlbuchung" s ⟨[⟨1, 500⟩, ⟨2, -400⟩]⟩
  let s ← zeige "Aufteilung 10,00" s ⟨[⟨1, 300⟩, ⟨3, 700⟩, ⟨2, -1000⟩]⟩
  for a in [1, 2, 3] do
    IO.println s!"Konto {a}: {balance s a}"
  IO.println s!"Summe: {([1, 2, 3].map (balance s)).sum}"
