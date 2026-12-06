import Std.Data.HashMap
import SoftLean.Ledger.Spec
/-!
# Buchungskern – Implementierung (NICHT vertrauenswürdig, KI-erzeugt)

Hält Salden in einer Hashtabelle, statt bei jeder Abfrage das Journal
zu durchlaufen, und prüft Untergrenzen nur für die Konten, die eine Buchung
berührt. Dass das der Spezifikation entspricht, zeigt `Proof.lean`.
-/
namespace SoftLean.Ledger

structure State where
  balances : Std.HashMap Account Int := {}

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

def post (C : Chart) (s : State) (t : Txn) : Option State :=
  if check C s t then some ⟨t.postings.foldl applyPosting s.balances⟩ else none

def balance (s : State) (a : Account) : Int := s.balances.getD a 0

def impl (C : Chart) : Impl :=
  { State := State, empty := {}, post := post C, balance := balance }

end SoftLean.Ledger
