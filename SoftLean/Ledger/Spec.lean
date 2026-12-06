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

/-- Ein Journaleintrag: die verbuchte Buchung und, falls sie eine Stornobuchung
ist, die Nummer des Eintrags, den sie storniert. -/
structure Entry where
  txn : Txn
  stornoVon : Option Nat
  deriving Repr

/-- Das Journal: alle akzeptierten Einträge in Reihenfolge. Die Nummer eines
Eintrags ist seine Position, beginnend bei 0. -/
abbrev Journal := List Entry

/-- Der Saldo eines Kontos laut Journal. Das ist die Referenzdefinition. -/
def balanceOf (j : Journal) (a : Account) : Int := (j.map (·.txn.delta a)).sum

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
  floors : FloorsOk C (fun a => balanceOf j a + t.delta a)

/-- Was man vom Buchungskern verlangen kann. -/
inductive Request where
  /-- eine neue Buchung verbuchen -/
  | buchung (t : Txn)
  /-- den Journaleintrag mit Nummer `i` stornieren -/
  | storno (i : Nat)
  deriving Repr

/-- `Accepts C j r e`: beim Journalstand `j` ist die Anfrage `r` zulässig und
führt zum neuen Journaleintrag `e`.

Ein Storno von Eintrag `i` ist zulässig, wenn
1. es den Eintrag `i` gibt,
2. er selbst keine Stornobuchung ist,
3. er noch nicht storniert wurde,
4. seine Umkehrbuchung zulässig ist (insbesondere die Untergrenzen hält). -/
inductive Accepts (C : Chart) (j : Journal) : Request → Entry → Prop
  | buchung (t : Txn) :
      Admissible C j t → Accepts C j (.buchung t) ⟨t, none⟩
  | storno (i : Nat) (o : Entry) :
      j[i]? = some o →
      o.stornoVon = none →
      (∀ e ∈ j, e.stornoVon ≠ some i) →
      Admissible C j o.txn.reverse →
      Accepts C j (.storno i) ⟨o.txn.reverse, some i⟩

/-- Die Schnittstelle, die eine Implementierung liefern muss. -/
structure Impl where
  /-- interner Zustand, beliebig wählbar -/
  State : Type
  /-- leeres Hauptbuch -/
  empty : State
  /-- Anfrage ausführen; `none` = abgelehnt -/
  post : State → Request → Option State
  /-- Saldo abfragen -/
  balance : State → Account → Int
  /-- Anzahl der Journaleinträge; der nächste Eintrag bekommt diese Nummer -/
  size : State → Nat

/-- `Reachable C I s j`: Zustand `s` ist vom leeren Hauptbuch aus über zulässige
Anfragen erreichbar, und `j` ist das dabei entstandene Journal. -/
inductive Reachable (C : Chart) (I : Impl) : I.State → Journal → Prop
  | empty : Reachable C I I.empty []
  | step {s s' : I.State} {j : Journal} {r : Request} {e : Entry} :
      Reachable C I s j → I.post s r = some s' → Accepts C j r e →
      Reachable C I s' (j ++ [e])

/-- **Die Spezifikation.** Eine Implementierung ist für den Kontenplan `C`
korrekt, wenn sie
1. jede zulässige Anfrage annimmt,
2. jede unzulässige Anfrage ablehnt,
3. als Saldo immer genau den Saldo laut Journal liefert,
4. als Größe immer die Länge des Journals liefert. -/
structure Correct (C : Chart) (I : Impl) : Prop where
  accepts : ∀ {s j} (r : Request) (e : Entry),
    Reachable C I s j → Accepts C j r e → (I.post s r).isSome
  rejects : ∀ {s j} (r : Request),
    Reachable C I s j → (∀ e, ¬ Accepts C j r e) → I.post s r = none
  balance_eq : ∀ {s j}, Reachable C I s j → ∀ a, I.balance s a = balanceOf j a
  size_eq : ∀ {s j}, Reachable C I s j → I.size s = j.length

end SoftLean.Ledger
