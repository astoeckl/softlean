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
  reachable_of_post storno_cancels storno_einmal storno_gebunden reverse_balanced

-- Die Folgerungen, auf die konkrete Implementierung angewandt
example (C : Chart) {s : State} {j : Journal} (hr : Reachable C (impl C) s j) :
    (C.accounts.map (balance s)).sum = 0 :=
  conservation (correct C) hr

example (C : Chart) {s : State} {j : Journal} (hr : Reachable C (impl C) s j) :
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

def nach (rs : List Request) : Option State :=
  rs.foldlM (post beispielPlan) {}

def b (t : Txn) : Request := .buchung t

#guard (nach [b einlage, b abhebung]).map (balance · 1) = some 80000
#guard (nach [b einlage, b abhebung]).map (balance · 3) = some 20000
#guard (nach [b einlage, b abhebung]).map size = some 2
#guard (nach [b unausgeglichen]).isNone
#guard (nach [b unbekannt]).isNone
#guard (nach [b einlage, b zuViel]).isNone
#guard (nach [b einlage, b abhebung, b kasseLeer]).isNone
-- Überziehung innerhalb der Grenze ist erlaubt: Bank auf -500,00
#guard (nach [b ⟨[⟨3, 50000⟩, ⟨1, -50000⟩]⟩]).map (balance · 1) = some (-50000)

-- Storno von Eintrag 1 (der Abhebung) stellt die Salden wieder her
#guard (nach [b einlage, b abhebung, .storno 1]).map (balance · 1) = some 100000
#guard (nach [b einlage, b abhebung, .storno 1]).map (balance · 3) = some 0
-- derselbe Eintrag lässt sich kein zweites Mal stornieren
#guard (nach [b einlage, b abhebung, .storno 1, .storno 1]).isNone
-- auch nicht, wenn dazwischen anderes gebucht wurde
#guard (nach [b einlage, b abhebung, .storno 1, b abhebung, .storno 1]).isNone
-- die zweite Abhebung (Eintrag 3) ist ein eigener Eintrag und stornierbar
#guard (nach [b einlage, b abhebung, .storno 1, b abhebung, .storno 3]).isSome
-- eine Stornobuchung (Eintrag 2) lässt sich nicht selbst stornieren
#guard (nach [b einlage, b abhebung, .storno 1, .storno 2]).isNone
-- einen Eintrag, den es nicht gibt, kann man nicht stornieren
#guard (nach [b einlage, .storno 5]).isNone
-- Storno kann an einer Untergrenze scheitern: die Einlage (Eintrag 0) ist schon
-- teilweise abgehoben, die Bank fiele auf -1200,00
#guard (nach [b einlage, b abhebung, b abhebung, b abhebung, .storno 0]).isNone

end SoftLean.Ledger
