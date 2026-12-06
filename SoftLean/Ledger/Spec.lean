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

/-- Wirkung einer Buchung auf Konto `a`. -/
def Txn.delta (t : Txn) (a : Account) : Int := sumFor t.postings a

/-- Die Stornobuchung zu `t`: dieselben Zeilen mit umgekehrtem Vorzeichen. -/
def Txn.reverse (t : Txn) : Txn :=
  ⟨t.postings.map (fun p => ⟨p.account, -p.amount⟩)⟩

/-- Das Journal: alle akzeptierten Buchungen in Reihenfolge. -/
abbrev Journal := List Txn

/-- Der Saldo eines Kontos laut Journal. Das ist die Referenzdefinition. -/
def balanceOf (j : Journal) (a : Account) : Int := (j.map (·.delta a)).sum

/-- Der Kontenplan: welche Konten es gibt und welche Untergrenze ihr Saldo hat.

`floor a = some m` heißt: der Saldo von `a` darf nie unter `m` fallen
(`some 0` = nicht überziehbar, `some (-50000)` = Überziehung bis 500,00).
`floor a = none` heißt: keine Grenze. Eine Untergrenze über 0 ist nicht
erlaubt, weil sonst schon das leere Hauptbuch ungültig wäre. -/
structure Chart where
  accounts : List Account
  nodup : accounts.Nodup
  floor : Account → Option Int
  floor_nonpos : ∀ a m, floor a = some m → m ≤ 0

/-- Die Salden `bal` halten alle Untergrenzen des Kontenplans ein. -/
def FloorsOk (C : Chart) (bal : Account → Int) : Prop :=
  ∀ a ∈ C.accounts, ∀ m, C.floor a = some m → m ≤ bal a

/-- Eine Buchung `t` ist beim Journalstand `j` zulässig, wenn sie
1. ausgeglichen ist,
2. nur Konten aus dem Kontenplan anspricht,
3. nach dem Verbuchen alle Untergrenzen eingehalten sind. -/
structure Admissible (C : Chart) (j : Journal) (t : Txn) : Prop where
  balanced : t.Balanced
  known : ∀ p ∈ t.postings, p.account ∈ C.accounts
  floors : FloorsOk C (balanceOf (j ++ [t]))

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

/-- **Die Spezifikation.** Eine Implementierung ist für den Kontenplan `C`
korrekt, wenn sie
1. jede zulässige Buchung annimmt,
2. jede unzulässige Buchung ablehnt,
3. als Saldo immer genau den Saldo laut Journal liefert. -/
structure Correct (C : Chart) (I : Impl) : Prop where
  accepts : ∀ {s j} (t : Txn), Reachable I s j → Admissible C j t → (I.post s t).isSome
  rejects : ∀ {s j} (t : Txn), Reachable I s j → ¬ Admissible C j t → I.post s t = none
  balance_eq : ∀ {s j}, Reachable I s j → ∀ a, I.balance s a = balanceOf j a

end SoftLean.Ledger
