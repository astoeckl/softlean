# SoftLean

Formale Überprüfung von Software nach dem Vorbild von Lean und Mathlib, als Vertrauensgrundlage für KI-generierten Code.

Die Idee: Eine KI darf beliebig unzuverlässig sein, solange ein kleiner, vertrauenswürdiger Kern prüft, dass ihr Programm die Spezifikation erfüllt. Der Mensch liest dann nicht mehr den Code, sondern nur noch die Spezifikation.

Das ausführliche Konzept mit Sprachvergleich, Architektur und Risiken steht in [KONZEPT.md](KONZEPT.md).

**Status:** früher Prototyp. Es gibt einen ersten verifizierten Baustein, keine Bibliothek.

## Was es bisher gibt: ein verifizierter Buchungskern

Ein minimaler Kern für doppelte Buchführung in Lean 4, aufgeteilt nach Vertrauen:

| Datei | Rolle | Muss ein Mensch lesen? |
|---|---|---|
| [Spec.lean](SoftLean/Ledger/Spec.lean) | Spezifikation: was ein korrekter Buchungskern ist | **ja** |
| [Theory.lean](SoftLean/Ledger/Theory.lean) | Folgerungen, die für jede korrekte Implementierung gelten | nur die Aussagen |
| [Impl.lean](SoftLean/Ledger/Impl.lean) | Implementierung mit Salden in einer Hashtabelle | nein |
| [Proof.lean](SoftLean/Ledger/Proof.lean) | Beweis, dass die Implementierung die Spezifikation erfüllt | nein |
| [Gate.lean](SoftLean/Ledger/Gate.lean) | Axiom-Audit und ausführbare Beispiele | nein |

Der Kontenplan legt fest, welche Konten es gibt und welche Untergrenze ihr Saldo hat (nicht überziehbar, Überziehung bis zu einem Limit oder unbegrenzt). Eine Buchung ist zulässig, wenn sie ausgeglichen ist (Soll = Haben), nur Konten aus dem Kontenplan anspricht und danach alle Untergrenzen eingehalten sind.

Die Spezifikation verlangt:

1. Jede zulässige Buchung wird angenommen.
2. Jede unzulässige Buchung wird abgelehnt.
3. Der abgefragte Saldo ist immer genau der Saldo laut Journal.

Daraus folgen, für jede korrekte Implementierung und jeden Kontenplan bewiesen:

- **Bilanzerhaltung:** In jedem erreichbaren Zustand ist die Summe der Salden aller Konten 0.
- **Untergrenzen halten:** In keinem erreichbaren Zustand liegt ein Konto unter seiner Untergrenze.
- **Unbeteiligte Konten:** Eine Buchung ändert kein Konto, das in ihr nicht vorkommt.
- **Storno:** Wird zu einer Buchung später ihre Stornobuchung verbucht, stehen alle Salden so, als hätte es die Buchung nie gegeben, egal was dazwischen gebucht wurde.

Die Implementierung prüft Untergrenzen nur für die Konten, die eine Buchung berührt. Der Beweis zeigt, dass das zur Prüfung aller Konten gleichwertig ist.

## Bauen und prüfen

Voraussetzung ist [elan](https://github.com/leanprover/elan); die passende Lean-Version wird über `lean-toolchain` automatisch gewählt.

```bash
./scripts/gate.sh
```

Das Gate schlägt fehl, wenn

- der Quelltext ein Konstrukt enthält, das am Kernel vorbeiführt (`sorry`, `native_decide`, `unsafe`, `implemented_by`, eigene Axiome und weitere),
- ein Beweis nicht durchgeht oder eine Warnung auftritt,
- ein geprüfter Satz von etwas anderem abhängt als den drei Standardaxiomen von Lean (`propext`, `Classical.choice`, `Quot.sound`).

Das Demo-Programm verbucht Buchungen gegen einen Beispiel-Kontenplan, lehnt drei unzulässige ab und storniert eine:

```bash
lake exe demo
```

## Was die Garantie nicht abdeckt

- Der Beweis gilt für die Lean-Definition, nicht für das kompilierte Binary. Compiler, Laufzeitumgebung und die C-Implementierung der Hashtabelle gehören zur Vertrauensbasis.
- Ein Beweis ist nur so gut wie die Spezifikation. Ist sie falsch oder zu schwach, hilft er nicht.
- Der Buchungskern ist bewusst klein: eine Währung, keine Kontenarten, keine Obergrenzen, keine Buchungsdaten oder Perioden, keine Nebenläufigkeit, keine Persistenz.
- Der Kontenplan ist fest; Konten lassen sich im laufenden Betrieb nicht anlegen oder schließen.
- Ein Storno ist eine gewöhnliche Buchung und kann an einer Untergrenze scheitern. Dass eine Stornobuchung zu einer bestimmten früheren Buchung gehört oder nur einmal verbucht wird, prüft der Kern nicht.

## Mitarbeiten

`main` ist geschützt: Änderungen laufen über einen Pull Request, und der Check `gate` muss grün sein.

Ein Pre-Push-Hook führt das Gate schon lokal aus. Er wird einmal pro Klon aktiviert:

```bash
git config core.hooksPath .githooks
```

## Lizenz

Apache License 2.0, siehe [LICENSE](LICENSE). Copyright 2026 Andreas Stöckl.
