import SoftLean.Audit
import SoftLean.Ledger.Proof
/-!
# Buchungskern – Gate

Prüft beim Bauen: der Hauptsatz hat genau den Typ aus der Spezifikation,
und weder er noch die Folgerungen hängen an unerlaubten Axiomen.
Dazu ausführbare Beispiele als Plausibilitätsprüfung der Spezifikation.
-/
namespace SoftLean.Ledger

example (C : Chart) : Correct C (impl C) := correct C

#assert_axioms correct conservation floors_respected untouched journal_valid
  storno_cancels reverse_balanced

-- Die Folgerungen, auf die konkrete Implementierung angewandt
example (C : Chart) {s : State} {j : Journal} (hr : Reachable (impl C) s j) :
    (C.accounts.map (balance s)).sum = 0 :=
  conservation (correct C) hr

example (C : Chart) {s : State} {j : Journal} (hr : Reachable (impl C) s j) :
    FloorsOk C (balance s) :=
  floors_respected (correct C) hr

/-- Beispiel-Kontenplan: 1 = Bank (Überziehung bis 500,00), 2 = Eigenkapital
(keine Grenze), 3 = Kasse (nicht überziehbar). -/
def beispielPlan : Chart where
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

def einlage : Txn := ⟨[⟨1, 100000⟩, ⟨2, -100000⟩]⟩      -- 1000,00 Einlage auf die Bank
def abhebung : Txn := ⟨[⟨3, 20000⟩, ⟨1, -20000⟩]⟩       -- 200,00 Bank → Kasse
def unausgeglichen : Txn := ⟨[⟨1, 500⟩, ⟨2, -400⟩]⟩
def unbekannt : Txn := ⟨[⟨1, 500⟩, ⟨99, -500⟩]⟩         -- Konto 99 gibt es nicht
def zuViel : Txn := ⟨[⟨3, 200000⟩, ⟨1, -200000⟩]⟩       -- Bank fiele auf -1000,00
def kasseLeer : Txn := ⟨[⟨1, 30000⟩, ⟨3, -30000⟩]⟩      -- Kasse fiele auf -100,00

def nach (ts : List Txn) : Option State :=
  ts.foldlM (post beispielPlan) {}

#guard (nach [einlage, abhebung]).map (balance · 1) = some 80000
#guard (nach [einlage, abhebung]).map (balance · 3) = some 20000
#guard (nach [unausgeglichen]).isNone
#guard (nach [unbekannt]).isNone
#guard (nach [einlage, zuViel]).isNone
#guard (nach [einlage, abhebung, kasseLeer]).isNone
-- Überziehung innerhalb der Grenze ist erlaubt: Bank auf -500,00
#guard (nach [⟨[⟨3, 50000⟩, ⟨1, -50000⟩]⟩]).map (balance · 1) = some (-50000)
-- Storno stellt die Salden wieder her
#guard (nach [einlage, abhebung, abhebung.reverse]).map (balance · 1) = some 100000
#guard (nach [einlage, abhebung, abhebung.reverse]).map (balance · 3) = some 0
-- Storno kann an einer Untergrenze scheitern: Einlage ist schon teilweise abgehoben,
-- die Bank fiele auf -1200,00
#guard (nach [einlage, abhebung, abhebung, abhebung, einlage.reverse]).isNone

end SoftLean.Ledger
