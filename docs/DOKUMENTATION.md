# SoftLean – Dokumentation

Diese Dokumentation beschreibt den Stand des Prototyps: wie das Repository aufgebaut ist, was der Buchungskern garantiert, wie das Gate arbeitet und wie man den Kern benutzt und erweitert.

Die Begründung des Ansatzes (warum Lean 4, welche Alternativen es gibt, wohin das Projekt will) steht in [KONZEPT.md](../KONZEPT.md). Einen kurzen Einstieg gibt das [README](../README.md).

## Inhalt

1. [Das Vertrauensmodell](#1-das-vertrauensmodell)
2. [Aufbau des Repositorys](#2-aufbau-des-repositorys)
3. [Einrichten, bauen, prüfen](#3-einrichten-bauen-prüfen)
4. [Der Buchungskern: Fachmodell](#4-der-buchungskern-fachmodell)
5. [Die Spezifikation](#5-die-spezifikation)
6. [Bewiesene Sätze](#6-bewiesene-sätze)
7. [Implementierung und Beweis](#7-implementierung-und-beweis)
8. [Das Gate](#8-das-gate)
9. [Den Kern benutzen](#9-den-kern-benutzen)
10. [Erweitern](#10-erweitern)
11. [Grenzen der Garantie](#11-grenzen-der-garantie)
12. [Glossar](#12-glossar)

## 1. Das Vertrauensmodell

Der Code ist nach einer einzigen Frage geordnet: Wem muss man glauben?

| Teil | Wer schreibt ihn? | Wer prüft ihn? |
|---|---|---|
| Spezifikation | Mensch, oder KI mit menschlicher Abnahme | **ein Mensch, durch Lesen** |
| Folgerungen (Aussagen) | beliebig | ein Mensch liest die Aussagen, der Lean-Kernel prüft die Beweise |
| Implementierung | beliebig, auch eine KI | der Lean-Kernel |
| Beweis | beliebig, auch eine KI | der Lean-Kernel |

Implementierung und Beweis dürfen also fehlerhaft, unleserlich oder von einer unzuverlässigen Quelle sein. Wenn der Kernel den Beweis annimmt, erfüllt die Implementierung die Spezifikation. Ein falscher Beweis wird nicht angenommen.

Was man glauben muss, ist damit:

- die Spezifikation in [Spec.lean](../SoftLean/Ledger/Spec.lean), rund 140 Zeilen,
- den Lean-Kernel und die drei Standardaxiome `propext`, `Classical.choice`, `Quot.sound`,
- dass das [Gate](#8-das-gate) tatsächlich gelaufen ist,
- für das laufende Programm zusätzlich Compiler und Laufzeitumgebung, siehe [Grenzen](#11-grenzen-der-garantie).

## 2. Aufbau des Repositorys

```text
KONZEPT.md                    Konzept: Ansatz, Sprachwahl, Architektur, Risiken
README.md                     Kurzer Einstieg
docs/DOKUMENTATION.md         diese Datei
lean-toolchain                festgelegte Lean-Version (v4.36.0)
lakefile.toml                 Build-Beschreibung: Bibliothek SoftLean, Programm demo
SoftLean.lean                 Wurzel der Bibliothek, importiert alle Module
SoftLean/Audit.lean           das Kommando #assert_axioms
SoftLean/Ledger/Spec.lean     Spezifikation des Buchungskerns   (vertraut)
SoftLean/Ledger/Theory.lean   Folgerungen aus der Spezifikation
SoftLean/Ledger/Impl.lean     Implementierung                   (nicht vertraut)
SoftLean/Ledger/Proof.lean    Beweis: Implementierung erfüllt Spezifikation
SoftLean/Ledger/Gate.lean     Axiom-Audit und ausführbare Beispiele
Main.lean                     Demo-Programm
scripts/gate.sh               das Gate
.githooks/pre-push            führt das Gate vor jedem Push aus
.github/workflows/gate.yml    führt das Gate auf GitHub aus
```

Die Module hängen so voneinander ab:

```text
Spec ──► Theory
  │
  └────► Impl ──► Proof ──► Gate ◄── Audit
```

`Theory` kennt die Implementierung nicht. Seine Sätze gelten deshalb für jede Implementierung, die die Spezifikation erfüllt, nicht nur für die vorhandene.

Das Projekt verwendet nur Lean selbst und dessen Standardbibliothek `Std`, kein Mathlib.

## 3. Einrichten, bauen, prüfen

Voraussetzung ist [elan](https://github.com/leanprover/elan), der Versionsmanager von Lean. Die Lean-Version wählt elan anhand von `lean-toolchain` selbst.

Einmal pro Klon den Pre-Push-Hook aktivieren:

```bash
git config core.hooksPath .githooks
```

Alles prüfen (verbotene Konstrukte, vollständiger Neubau, Axiom-Audit, Beispiele):

```bash
./scripts/gate.sh
```

Nur bauen, ohne Neubau von Grund auf:

```bash
lake build
```

Das Demo-Programm ausführen:

```bash
lake exe demo
```

Die Ausgabe der Demo:

```text
0: Einlage 1000,00 auf Bank: verbucht
1: Abhebung 200,00 in die Kasse: verbucht
Unausgeglichene Buchung: ABGELEHNT
Buchung auf unbekanntes Konto 99: ABGELEHNT
Abhebung 2000,00 (über dem Limit): ABGELEHNT
2: Storno von Eintrag 1: verbucht
Storno von Eintrag 1, zweiter Versuch: ABGELEHNT
Storno der Stornobuchung (Eintrag 2): ABGELEHNT
Journaleinträge: 3
Konto 1: 100000
Konto 2: -100000
Konto 3: 0
Summe: 0
```

## 4. Der Buchungskern: Fachmodell

Der Kern bildet doppelte Buchführung in ihrer einfachsten Form ab.

| Begriff | Lean-Name | Bedeutung |
|---|---|---|
| Konto | `Account` | eine natürliche Zahl, die Kontonummer |
| Buchungszeile | `Posting` | ein Betrag auf einem Konto |
| Buchung | `Txn` | mehrere Buchungszeilen, die zusammengehören |
| Journaleintrag | `Entry` | eine verbuchte Buchung, dazu bei Stornobuchungen die Nummer des stornierten Eintrags |
| Journal | `Journal` | alle angenommenen Einträge in Reihenfolge |
| Kontenplan | `Chart` | die vorhandenen Konten und ihre Untergrenzen |
| Anfrage | `Request` | eine Buchung oder der Storno eines Eintrags |

Dazu einige Festlegungen:

- **Beträge** sind ganze Zahlen in der kleinsten Währungseinheit (Cent). Positiv bedeutet Soll, negativ Haben. Es gibt eine Währung.
- **Die Nummer eines Journaleintrags** ist seine Position im Journal, beginnend bei 0. Der Kern vergibt sie selbst; `size` liefert die Nummer, die der nächste Eintrag bekommt.
- **Die Untergrenze** eines Kontos ist entweder ein Betrag (`some m`: der Saldo darf nie unter `m` fallen) oder fehlt (`none`: keine Grenze). `some 0` heißt nicht überziehbar, `some (-50000)` heißt Überziehung bis 500,00. Eine Untergrenze über 0 lässt der Kontenplan nicht zu, weil sonst schon das leere Hauptbuch ungültig wäre.
- **Der Kontenplan ist fest.** Er ist ein Parameter des Kerns und ändert sich im Betrieb nicht.

## 5. Die Spezifikation

Die Spezifikation steht vollständig in [Spec.lean](../SoftLean/Ledger/Spec.lean). Sie enthält keine Implementierung und keinen Beweis. Dieser Abschnitt erklärt ihre Teile in der Reihenfolge der Datei; maßgeblich ist immer die Datei selbst.

### Saldo laut Journal

`balanceOf j a` ist der Saldo von Konto `a`, berechnet als Summe der Wirkungen aller Journaleinträge auf `a`. Das ist die Referenz, an der sich jede Implementierung messen lassen muss. Sie ist absichtlich langsam und offensichtlich richtig.

### Zulässige Buchung

`Admissible C j t` sagt, wann die Buchung `t` beim Journalstand `j` verbucht werden darf:

1. `balanced`: Die Summe ihrer Beträge ist 0.
2. `known`: Jede Zeile nennt ein Konto aus dem Kontenplan.
3. `floors`: Nach dem Verbuchen hält jedes Konto des Plans seine Untergrenze ein.

### Zulässige Anfrage

`Accepts C j r e` sagt, wann die Anfrage `r` zulässig ist, und legt zugleich fest, welcher Eintrag `e` dabei ins Journal kommt.

- **Buchung `t`:** zulässig, wenn `t` zulässig ist. Der Eintrag ist `t` ohne Stornoverweis.
- **Storno von Eintrag `i`:** zulässig, wenn
  1. es den Eintrag `i` gibt,
  2. er selbst keine Stornobuchung ist,
  3. kein Eintrag im Journal ihn bereits storniert,
  4. seine Umkehrbuchung zulässig ist.

  Der Eintrag ist die Umkehrbuchung des Originals mit Verweis auf `i`. Die Umkehrbuchung (`Txn.reverse`) hat dieselben Zeilen mit umgekehrtem Vorzeichen.

Der Aufrufer gibt beim Storno nur die Nummer an. Welche Beträge storniert werden, bestimmt allein der Journaleintrag.

### Schnittstelle der Implementierung

`Impl` beschreibt, was eine Implementierung liefern muss: einen frei wählbaren Zustandstyp, das leere Hauptbuch und drei Operationen.

| Operation | Typ | Bedeutung |
|---|---|---|
| `post` | `State → Request → Option State` | Anfrage ausführen; `none` bedeutet abgelehnt |
| `balance` | `State → Account → Int` | Saldo abfragen |
| `size` | `State → Nat` | Anzahl der Journaleinträge |

Über den inneren Aufbau des Zustands sagt die Spezifikation nichts. Ob die Implementierung ein Journal speichert, ist ihre Sache.

### Erreichbare Zustände

`Reachable C I s j` verbindet einen Zustand `s` der Implementierung mit einem Journal `j`: `s` ist vom leeren Hauptbuch aus über zulässige Anfragen entstanden, und `j` ist das Journal, das dabei laut Spezifikation entstanden ist.

Das Journal ist hier ein gedachtes Protokoll neben der Implementierung. Es dient als Maßstab und muss in der Implementierung nicht vorkommen.

### Korrektheit

`Correct C I` ist die eigentliche Spezifikation. Eine Implementierung `I` ist für den Kontenplan `C` korrekt, wenn in jedem erreichbaren Zustand gilt:

1. `accepts`: Jede zulässige Anfrage wird angenommen.
2. `rejects`: Jede unzulässige Anfrage wird abgelehnt.
3. `balance_eq`: Der abgefragte Saldo ist der Saldo laut Journal.
4. `size_eq`: Die abgefragte Größe ist die Länge des Journals.

Punkt 1 und 2 zusammen legen das Verhalten von `post` vollständig fest: Die Implementierung hat keinen Spielraum, was sie annimmt.

### Worauf beim Gegenlesen zu achten ist

Eine Spezifikation kann auf zwei Arten falsch sein, und beide bemerkt kein Beweis:

- **Zu schwach:** Sie erlaubt Verhalten, das fachlich falsch ist. Die Frage beim Lesen von `Admissible` und `Accepts` ist: Fehlt eine Bedingung?
- **Zu stark oder unerfüllbar:** Sie verbietet legitimes Verhalten. Dagegen helfen die ausführbaren Beispiele in [Gate.lean](../SoftLean/Ledger/Gate.lean), die zeigen, dass typische Abläufe tatsächlich durchgehen.

## 6. Bewiesene Sätze

Alle Sätze stehen in [Theory.lean](../SoftLean/Ledger/Theory.lean), der Hauptsatz in [Proof.lean](../SoftLean/Ledger/Proof.lean). Jeder ist vom Kernel geprüft und im Axiom-Audit erfasst.

### Hauptsatz

| Satz | Aussage |
|---|---|
| `correct` | Für jeden Kontenplan `C` ist die Implementierung `impl C` korrekt: `Correct C (impl C)`. |

### Folgerungen für jede korrekte Implementierung

Diese Sätze setzen `Correct C I` voraus und sprechen über das, was die Implementierung liefert.

| Satz | Aussage |
|---|---|
| `conservation` | In jedem erreichbaren Zustand ist die Summe der Salden aller Konten des Kontenplans 0. |
| `floors_respected` | In keinem erreichbaren Zustand liegt ein Konto unter seiner Untergrenze. |
| `untouched` | Eine angenommene Anfrage ändert den Saldo keines Kontos, das in ihrem Eintrag nicht vorkommt. |
| `reachable_of_post` | Nimmt die Implementierung in einem erreichbaren Zustand eine Anfrage an, dann war die Anfrage zulässig, und der Folgezustand ist erreichbar. |

`reachable_of_post` schließt eine Lücke, die leicht übersehen wird. „Erreichbar“ ist über die Zulässigkeit laut Spezifikation definiert. Der Satz zeigt, dass eine korrekte Implementierung gar keine anderen Zustände erzeugen kann. Die übrigen Sätze gelten damit für alles, was im Betrieb wirklich auftritt.

### Aussagen über jedes erreichbare Journal

Diese Sätze brauchen keine Korrektheit, sie folgen schon aus der Definition von „erreichbar“.

| Satz | Aussage |
|---|---|
| `journal_valid` | Jeder Eintrag ist ausgeglichen und nennt nur Konten des Plans; die Salden laut Journal halten alle Untergrenzen ein. |
| `storno_einmal` | Zu jedem Eintrag gibt es höchstens eine Stornobuchung. |
| `storno_gebunden` | Jede Stornobuchung verweist auf einen früheren Eintrag, der selbst keine Stornobuchung ist, und enthält genau dessen Umkehrbuchung. |

### Reine Rechenregeln

| Satz | Aussage |
|---|---|
| `reverse_balanced` | Die Umkehrbuchung einer ausgeglichenen Buchung ist ausgeglichen. |
| `storno_cancels` | Steht zu einem Eintrag später seine Umkehrbuchung im Journal, sind alle Salden so, als gäbe es beide nicht, gleich was dazwischen gebucht wurde. |

## 7. Implementierung und Beweis

Diesen Abschnitt muss niemand lesen, um der Garantie zu vertrauen. Er hilft, wenn man die Implementierung ändern will.

### Implementierung

[Impl.lean](../SoftLean/Ledger/Impl.lean) weicht an drei Stellen bewusst von der Spezifikation ab, um schneller zu sein:

| Spezifikation | Implementierung |
|---|---|
| Saldo = Summe über das ganze Journal | Salden in einer Hashtabelle, bei jeder Buchung fortgeschrieben |
| Untergrenzen aller Konten prüfen | nur die Konten prüfen, die die Buchung berührt |
| Journal nach einer früheren Stornobuchung durchsuchen | stornierte Nummern in einer Hashmenge nachschlagen |

Der Zustand besteht aus diesen drei Teilen: `balances`, `journal` (als Array, für den Zugriff über die Nummer) und `storniert`.

### Beweisidee

[Proof.lean](../SoftLean/Ledger/Proof.lean) führt eine Invariante `Inv C s j` ein, die den Zustand `s` an das Journal `j` bindet:

| Feld | Aussage |
|---|---|
| `bal` | Die Hashtabelle liefert für jedes Konto den Saldo laut Journal. |
| `floors` | Die Salden laut Journal halten alle Untergrenzen ein. |
| `journal` | Das gespeicherte Journal ist `j`. |
| `storniert` | Eine Nummer steht genau dann in der Hashmenge, wenn ein Eintrag in `j` sie storniert. |

Der Beweis läuft in drei Schritten:

1. `impl_inv`: Die Invariante gilt in jedem erreichbaren Zustand.
2. `post_of_accepts` und `accepts_of_post`: Unter der Invariante nimmt `post` genau die zulässigen Anfragen an.
3. `correct`: Aus beidem folgen die vier Punkte von `Correct`.

Dass es genügt, nur die berührten Konten zu prüfen, liegt an `floors`: Alle anderen Konten hielten ihre Grenze schon vorher ein und ändern sich nicht.

## 8. Das Gate

Das Gate ist die Stelle, an der aus „es gibt einen Beweis“ ein „der Beweis wurde geprüft und führt an nichts vorbei“ wird. Es besteht aus [scripts/gate.sh](../scripts/gate.sh) und [Gate.lean](../SoftLean/Ledger/Gate.lean).

### Was es prüft

1. **Verbotene Konstrukte im Quelltext.** Eine Textsuche über alle Lean-Dateien schlägt an bei `sorry`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `@[csimp`, eigenen `axiom`-Deklarationen, `partial def`, `debug.skipKernelTC` und abgeschalteten Lintern. Das sind die bekannten Wege, dem Kernel etwas ungeprüft unterzuschieben oder dem Compiler anderen Code zu geben als dem Beweis.
2. **Vollständiger Neubau.** Das Build-Verzeichnis wird gelöscht und alles neu gebaut. Jede Warnung gilt als Fehler.
3. **Typ des Hauptsatzes.** `Gate.lean` verlangt, dass `correct` genau die Aussage `Correct C (impl C)` beweist.
4. **Axiom-Audit.** `#assert_axioms` aus [Audit.lean](../SoftLean/Audit.lean) bricht den Bau ab, wenn einer der genannten Sätze von etwas anderem abhängt als den drei Standardaxiomen. Damit fällt auch ein Schlupfloch auf, das über einen Umweg oder eine Abhängigkeit hereinkommt und das die Textsuche nicht sieht.
5. **Ausführbare Beispiele.** 16 `#guard`-Zeilen rechnen konkrete Abläufe gegen einen Beispiel-Kontenplan durch. Sie beweisen nichts Neues, zeigen aber, dass die Spezifikation das Erwartete zulässt und ablehnt.

### Wo es läuft

| Ort | Auslöser | Wirkung |
|---|---|---|
| lokal | `./scripts/gate.sh` | Rückmeldung beim Entwickeln |
| Pre-Push-Hook | `git push` | prüft den Commit, der gepusht wird, nicht das Arbeitsverzeichnis; bricht den Push ab |
| GitHub Actions | Pull Request, Push auf `main` | Check `gate`; ohne ihn lässt sich nicht nach `main` mergen |

Der Hook lässt sich lokal umgehen, der Check auf GitHub nicht: `main` nimmt keine direkten Pushes an, auch nicht von Administratoren.

### Was es nicht prüft

- Ob die Spezifikation fachlich stimmt. Das bleibt Aufgabe eines Menschen.
- Sätze, die nicht in der Liste von `#assert_axioms` stehen. Ein neuer Satz muss dort eingetragen werden, sonst gilt für ihn nur die Textsuche.
- Die Textsuche ist grob. Sie schlägt auch an, wenn eines der Wörter in einem Kommentar steht. Das ist gewollt: lieber ein Fehlalarm als eine Lücke.

## 9. Den Kern benutzen

Der Kern ist eine Lean-Bibliothek. Man definiert einen Kontenplan, ruft `post` auf und kann die Sätze auf den eigenen Plan anwenden.

```lean
import SoftLean
open SoftLean.Ledger

/-- Zwei Konten: 10 = Girokonto (nicht überziehbar), 20 = Erlöse (keine Grenze). -/
def meinPlan : Chart where
  accounts := [10, 20]
  nodup := by decide
  floor := fun a => if a = 10 then some 0 else none
  floor_nonpos := by
    intro a m h
    split at h
    · cases h; decide
    · cases h

def zahlung : Txn := ⟨[⟨10, 2500⟩, ⟨20, -2500⟩]⟩   -- 25,00 Erlös aufs Girokonto

def ablauf : Option State := do
  let s ← post meinPlan {} (.buchung zahlung)   -- Eintrag 0
  let s ← post meinPlan s (.storno 0)           -- Eintrag 1
  return s

#guard ablauf.map (balance · 10) = some 0
#guard ablauf.map size = some 2
#guard (ablauf.bind (post meinPlan · (.storno 0))).isNone   -- kein zweiter Storno

-- Bilanzerhaltung für den eigenen Kontenplan, ohne neuen Beweis
example {s : State} {j : Journal} (hr : Reachable meinPlan (impl meinPlan) s j) :
    (meinPlan.accounts.map (balance s)).sum = 0 :=
  conservation (correct meinPlan) hr
```

Zum Kontenplan gehören zwei Beweispflichten: `nodup` (kein Konto kommt doppelt vor) und `floor_nonpos` (keine Untergrenze liegt über 0). Für einen konkreten Plan erledigt Lean beide wie im Beispiel durch Ausrechnen.

`post` liefert bei einer Ablehnung `none` ohne Grund. Wer den Grund braucht, muss ihn derzeit selbst ermitteln.

## 10. Erweitern

### Eine fachliche Anforderung ergänzen

Die Reihenfolge ist immer dieselbe, und sie beginnt bei der Spezifikation:

1. **Spezifikation ändern** in `Spec.lean`. Das ist der Schritt, der eine menschliche Abnahme braucht.
2. **Folgerungen formulieren** in `Theory.lean`: Was soll aus der neuen Regel folgen? Lässt sich eine erwartete Eigenschaft nicht beweisen, ist meist die Spezifikation zu schwach.
3. **Implementierung anpassen** in `Impl.lean`.
4. **Beweis nachziehen** in `Proof.lean`, in der Regel über ein neues Feld der Invariante.
5. **Gate ergänzen** in `Gate.lean`: neue Sätze in `#assert_axioms` eintragen, Beispiele für den neuen Fall und für seine Ablehnung hinzufügen.
6. `./scripts/gate.sh` laufen lassen und einen Pull Request öffnen.

Schritt 3 und 4 sind die Schritte, die eine KI übernehmen kann, ohne dass man ihr vertrauen muss.

### Die Implementierung austauschen

Eine andere Implementierung braucht eine eigene Datei mit einem Wert vom Typ `Impl` und einem Beweis von `Correct C` dafür. Die Sätze aus `Theory.lean` gelten dann ohne weitere Arbeit, denn sie setzen nur `Correct` voraus.

### Einen neuen Baustein anlegen

Ein neuer Baustein folgt demselben Muster in einem eigenen Verzeichnis `SoftLean/<Name>/` mit den fünf Dateien `Spec`, `Theory`, `Impl`, `Proof`, `Gate`, eingetragen in `SoftLean.lean`. Das Kommando `#assert_axioms` ist nicht an den Buchungskern gebunden.

### Regeln für Beiträge

- Änderungen kommen über einen Pull Request; der Check `gate` muss grün sein.
- Keines der verbotenen Konstrukte, auch nicht vorübergehend auf `main`.
- Eine Änderung an `Spec.lean` wird im Pull Request ausdrücklich genannt, damit sie jemand liest.

## 11. Grenzen der Garantie

### Was bewiesen ist und was nicht

Bewiesen ist eine Aussage über die Lean-Definition der Implementierung. Im Sinn der Garantiestufen aus [KONZEPT.md](../KONZEPT.md) ist das Stufe S3. Nicht bewiesen ist, dass das kompilierte Programm sich genauso verhält: Compiler, Laufzeitumgebung und die in C geschriebenen Teile der Hashtabelle gehören zur Vertrauensbasis.

Ebenfalls außerhalb des Beweises liegen Laufzeit und Speicherbedarf, das Verhalten bei Speichermangel und alles, was um den Kern herum gebaut wird, etwa Ein- und Ausgabe.

### Was der Buchungskern fachlich nicht kann

- eine Währung, keine Kontenarten, keine Obergrenzen
- keine Buchungsdaten, Perioden oder Abschlüsse
- kein Anlegen oder Schließen von Konten im Betrieb
- keine Nebenläufigkeit und keine Persistenz
- nur Vollstorno; eine Stornobuchung lässt sich nicht selbst stornieren

### Bekannte Eigenheiten

- Ein Storno kann an einer Untergrenze scheitern, wenn das Geld schon weitergebucht wurde.
- Wer eine Umkehrbuchung von Hand als gewöhnliche Buchung einreicht, umgeht die Storno-Regeln. Der Kern kann sie nicht von einer legitimen Gegenbuchung unterscheiden.

## 12. Glossar

| Begriff | Bedeutung |
|---|---|
| Axiom-Audit | Prüfung, von welchen Axiomen ein Satz abhängt; hier über `#assert_axioms` |
| Gate | die Gesamtprüfung, die bestanden sein muss, bevor Code nach `main` kommt |
| Invariante | Aussage, die in jedem erreichbaren Zustand gilt; im Beweis das Bindeglied zwischen Zustand und Journal |
| Kernel | der kleine Teil von Lean, der Beweise prüft; ihm allein muss man glauben |
| Schlupfloch | Sprachkonstrukt, mit dem etwas ohne Prüfung durch den Kernel als bewiesen gilt, etwa `sorry` |
| Spezifikation | die formale Aussage, was ein korrektes Programm ist |
| Standardaxiome | `propext`, `Classical.choice`, `Quot.sound`; die in Lean üblichen Grundannahmen |
| Vertrauensbasis | alles, was richtig sein muss, damit die Garantie gilt, ohne selbst geprüft zu sein |
