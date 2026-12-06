import Std.Data.HashMap
import SoftLean.Ledger.Spec
/-!
# Buchungskern – Implementierung (NICHT vertrauenswürdig, KI-erzeugt)

Hält Salden in einer Hashtabelle, statt bei jeder Abfrage das Journal
zu durchlaufen. Dass das dasselbe Ergebnis liefert, zeigt `Proof.lean`.
-/
namespace SoftLean.Ledger

structure State where
  balances : Std.HashMap Account Int := {}

def applyPosting (m : Std.HashMap Account Int) (p : Posting) : Std.HashMap Account Int :=
  m.insert p.account (m.getD p.account 0 + p.amount)

def post (s : State) (t : Txn) : Option State :=
  if t.total = 0 then some ⟨t.postings.foldl applyPosting s.balances⟩ else none

def balance (s : State) (a : Account) : Int := s.balances.getD a 0

def impl : Impl := { State := State, empty := {}, post := post, balance := balance }

end SoftLean.Ledger
