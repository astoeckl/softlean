/-!
# Buchungskern – Spezifikation (VERTRAUENSWÜRDIGER TEIL)

Diese Datei ist das Einzige, was ein Mensch lesen und für richtig befinden muss.
Sie enthält keine Implementierung und keinen Beweis, nur die Aussage,
was ein korrekter Buchungskern ist.

Modell: doppelte Buchführung. Beträge sind ganze Zahlen in der kleinsten
Währungseinheit (Cent). Positiv = Soll, negativ = Haben.
-/
namespace SoftLean.Ledger

/-- Ein Konto, identifiziert durch seine Nummer. -/
abbrev Account := Nat

/-- Eine Buchungszeile: Betrag auf einem Konto. -/
structure Posting where
  account : Account
  amount : Int
  deriving Repr, DecidableEq

/-- Eine Buchung (Transaktion): mehrere Buchungszeilen, die zusammengehören. -/
structure Txn where
  postings : List Posting
  deriving Repr

/-- Summe der Beträge einer Liste von Buchungszeilen, die Konto `a` betreffen. -/
def sumFor (ps : List Posting) (a : Account) : Int :=
  ((ps.filter (fun p => p.account = a)).map (·.amount)).sum

/-- Summe aller Beträge einer Buchung. -/
def Txn.total (t : Txn) : Int := (t.postings.map (·.amount)).sum

/-- Eine Buchung ist ausgeglichen, wenn Soll = Haben, also die Summe 0 ist. -/
def Txn.Balanced (t : Txn) : Prop := t.total = 0

instance (t : Txn) : Decidable t.Balanced := inferInstanceAs (Decidable (t.total = 0))

/-- Wirkung einer Buchung auf Konto `a`. -/
def Txn.delta (t : Txn) (a : Account) : Int := sumFor t.postings a

/-- Das Journal: alle akzeptierten Buchungen in Reihenfolge. -/
abbrev Journal := List Txn

/-- Der Saldo eines Kontos laut Journal. Das ist die Referenzdefinition. -/
def balanceOf (j : Journal) (a : Account) : Int := (j.map (·.delta a)).sum

/-- Die Schnittstelle, die eine Implementierung liefern muss. -/
structure Impl where
  /-- interner Zustand, beliebig wählbar -/
  State : Type
  /-- leeres Hauptbuch -/
  empty : State
  /-- Buchung verbuchen; `none` = abgelehnt -/
  post : State → Txn → Option State
  /-- Saldo abfragen -/
  balance : State → Account → Int

/-- `Reachable I s j`: Zustand `s` ist vom leeren Hauptbuch aus erreichbar,
und `j` ist die Folge der dabei akzeptierten Buchungen. -/
inductive Reachable (I : Impl) : I.State → Journal → Prop
  | empty : Reachable I I.empty []
  | post {s s' : I.State} {j : Journal} {t : Txn} :
      Reachable I s j → I.post s t = some s' → Reachable I s' (j ++ [t])

/-- **Die Spezifikation.** Eine Implementierung ist korrekt, wenn sie
1. jede ausgeglichene Buchung annimmt,
2. jede unausgeglichene Buchung ablehnt,
3. als Saldo immer genau den Saldo laut Journal liefert. -/
structure Correct (I : Impl) : Prop where
  accepts_balanced : ∀ {s j} (t : Txn), Reachable I s j → t.Balanced → (I.post s t).isSome
  rejects_unbalanced : ∀ {s j} (t : Txn), Reachable I s j → ¬ t.Balanced → I.post s t = none
  balance_eq : ∀ {s j}, Reachable I s j → ∀ a, I.balance s a = balanceOf j a

end SoftLean.Ledger
