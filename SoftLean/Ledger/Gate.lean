import SoftLean.Audit
import SoftLean.Ledger.Proof
/-!
# Buchungskern – Gate

Prüft beim Bauen: der Hauptsatz hat genau den Typ aus der Spezifikation,
und weder er noch die Folgerungen hängen an unerlaubten Axiomen.
Dazu ausführbare Beispiele als Plausibilitätsprüfung der Spezifikation.
-/
namespace SoftLean.Ledger

example : Correct impl := correct

#assert_axioms correct conservation untouched journal_balanced

-- Bilanzerhaltung, auf die konkrete Implementierung angewandt
example {s : State} {j : Journal} (hr : Reachable impl s j) (accts : List Account)
    (hnd : accts.Nodup) (hcov : ∀ t ∈ j, ∀ p ∈ t.postings, p.account ∈ accts) :
    (accts.map (balance s)).sum = 0 :=
  conservation correct hr accts hnd hcov

-- Beispiele: Spezifikation und Implementierung verhalten sich wie erwartet
def miete : Txn := ⟨[⟨1, 80000⟩, ⟨2, -80000⟩]⟩
def split : Txn := ⟨[⟨1, 300⟩, ⟨3, 700⟩, ⟨2, -1000⟩]⟩
def falsch : Txn := ⟨[⟨1, 500⟩, ⟨2, -400⟩]⟩

#guard balanceOf [miete, split] 1 = 80300
#guard balanceOf [miete, split] 2 = -81000
#guard (post {} falsch).isNone
#guard ((post {} miete).bind (post · split)).map (balance · 1) = some 80300
#guard ((post {} miete).bind (post · split)).map (balance · 2) = some (-81000)
#guard ((post {} miete).bind (post · split)).map (balance · 3) = some 700
#guard ((post {} miete).bind (post · split)).map (balance · 99) = some 0

end SoftLean.Ledger
