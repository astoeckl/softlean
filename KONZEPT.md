# SoftLean – Konzept (Entwurf v0.1)

Ein System zur formalen Überprüfung von Software nach dem Vorbild von Lean/Mathlib, als Vertrauensgrundlage für KI-generierten Code.

Stand: 2026-12-06. Aussagen zum Stand einzelner Projekte stammen aus meinem Wissensstand (Mitte 2026) und sollten vor einer endgültigen Festlegung gezielt nachrecherchiert werden.

---

## 1. Kernidee

In Lean muss man weder dem Beweisautor noch den Taktiken vertrauen, sondern nur einem kleinen Kern, der den fertigen Beweis prüft. Genau diese Eigenschaft macht das Modell für KI-generierte Software interessant:

| Lean / Mathematik | SoftLean / Software |
|---|---|
| Satz (Aussage) | Spezifikation: was das Programm tun soll |
| Beweis | Programm **plus** Korrektheitsbeweis |
| Kernel prüft Beweisterm | Kernel prüft, dass das Programm die Spezifikation erfüllt |
| Taktiken, Automatisierung (nicht vertrauenswürdig) | KI-Generator, SMT-Solver, Taktiken (nicht vertrauenswürdig) |
| Mathlib | Bibliothek geprüfter Bausteine und Spezifikationsmuster |

Die Konsequenz: Die KI darf beliebig unzuverlässig sein. Was den Checker passiert, ist korrekt bezüglich der Spezifikation. Der Mensch muss nicht mehr den Code lesen, sondern nur noch die Spezifikation.

Damit verschiebt sich das Problem, es verschwindet nicht: **Die Spezifikation wird zum eigentlichen Engpass** (Abschnitt 6).

## 2. Was Software von Mathematik unterscheidet

Diese Punkte bestimmen, wo eine 1:1-Übertragung nicht funktioniert:

1. **Effekte.** Programme haben Zustand, I/O, Netzwerk, Nebenläufigkeit, Zeit. Ein mathematischer Satz hat das nicht. Man braucht ein Modell der Umgebung, und dieses Modell ist Teil der vertrauenswürdigen Basis.
2. **Lücke zwischen bewiesenem Modell und laufendem Binary.** Der Beweis gilt für eine Definition im Beweiser. Was läuft, ist Compiler-Output auf einer Runtime auf einem Betriebssystem.
3. **Spezifikationen sind selten vollständig.** "Sortiert korrekt" ist leicht zu formulieren, "die Rechnungsstellung ist korrekt" nicht.
4. **Nichtfunktionale Eigenschaften.** Laufzeit, Speicher, Seitenkanäle, Verfügbarkeit sind schwer bis gar nicht abgedeckt.
5. **Software ändert sich laufend.** Beweise müssen Refactorings überleben; Beweisstabilität ist ein Wirtschaftlichkeitsfaktor.

## 3. Sprachwahl: die Optionen

### Option A – Lean 4 direkt nutzen und erweitern

Lean 4 ist nicht nur Beweiser, sondern eine vollwertige funktionale Programmiersprache (kompiliert über C zu nativem Code, in sich selbst implementiert).

- **Dafür:** kleiner Kernel mit unabhängigen Nachprüfern; starke Metaprogrammierung (eigene DSLs und Taktiken ohne Kerneländerung); Mathlib verfügbar, sobald man Mathematik braucht (Krypto, Numerik, Wahrscheinlichkeit); mit Abstand das meiste KI-Momentum unter den Beweisern (Trainingsdaten, Werkzeuge, Modelle); wachsendes Software-Verifikations-Ökosystem (monadische Programmverifikation in der Standardbibliothek, `grind`, `bv_decide`, Aeneas für Rust, CSLib, industrielle Nutzung u. a. bei AWS).
- **Dagegen:** Compiler und Runtime sind nicht verifiziert; für imperativen, performancekritischen oder nebenläufigen Code noch unreif; kleiner Entwicklerpool; Sprache und Bibliotheken ändern sich noch schnell.

### Option B – SMT-basierte Verifikationssprachen (Dafny, Verus, F\*, Why3)

- **Dafür:** hohe Automatisierung, Spezifikation direkt am Code (Vor-/Nachbedingungen, Invarianten), näher an der Gewohnheit normaler Entwickler; Verus prüft echten Rust-Code; viele KI-Benchmarks.
- **Dagegen:** **kein kleiner Kern.** Vertraut werden muss dem VC-Generator und dem SMT-Solver (hunderttausende Zeilen). Das widerspricht dem Lean-Prinzip, das hier die Grundlage sein soll. Dazu Beweis-Instabilität (kleine Änderungen lassen den Solver in Timeouts laufen) und kaum Bibliothekskultur im Stil von Mathlib.

### Option C – Rocq (Coq) oder Isabelle/HOL

- **Dafür:** die größten Erfolge der Softwareverifikation stammen von hier (CompCert, seL4, Iris, CakeML als durchgängig verifizierter Compiler).
- **Dagegen:** weniger als Programmiersprache nutzbar, geringeres KI-Momentum, zersplittertere Bibliothekslandschaft. Als Ideenquelle sehr wertvoll, als Basis weniger.

### Option D – Bestehende Mainstream-Sprachen verifizieren (Rust, C, Python, TypeScript)

- Rust ist realistisch: Besitzsystem beseitigt Aliasing, und es gibt Übersetzer in Beweiser (Aeneas → Lean, hax, Verus).
- C ist möglich, aber teuer (VST, AutoCorres).
- Python/TypeScript in voller Breite sind praktisch nicht verifizierbar (dynamische Semantik, riesige Laufzeitumgebung). Nur stark eingeschränkte Teilmengen.

### Option E – Komplett neue Sprache mit eigenem Kern

- **Dafür:** maximale Gestaltungsfreiheit; man könnte Effekte, Ressourcen und Spezifikation von Anfang an zusammen entwerfen.
- **Dagegen:** Jahre bis zur Nutzbarkeit; kein Ökosystem; die Korrektheit eines neuen Kerns muss erst Vertrauen gewinnen; und entscheidend für den KI-Anwendungsfall: **keine Trainingsdaten**. LLMs sind in Sprachen mit großem Korpus deutlich besser.

### Bewertung

| Kriterium | A Lean 4 | B Dafny/Verus | C Rocq/Isabelle | D Rust+Übersetzer | E Neu |
|---|---|---|---|---|---|
| Kleiner vertrauenswürdiger Kern | ++ | – – | ++ | abhängig vom Ziel | offen |
| Automatisierung | + | ++ | + | + | – – |
| Bibliotheks-Ökosystem | ++ | – | + | + (Rust) | – – |
| KI-Tauglichkeit (Korpus, Tools) | ++ | + | o | + | – – |
| Praxisnähe des erzeugten Codes | o | + | – | ++ | offen |
| Aufwand bis zum ersten Ergebnis | gering | gering | mittel | mittel | sehr hoch |

## 4. Empfehlung

**Lean 4 adaptieren, keine neue Sprache, kein eigener Kern.** Konkret eine Kombination:

1. **Kern = Lean-4-Kernel**, unverändert. Der Wert des Systems entsteht darüber, nicht darin.
2. **SoftLean als Lean-Bibliothek plus eingebettete Spezifikationssprache** (über Leans Makro- und Elaborator-System). Das ist die "Adaption": eigene Syntax für Verträge, Zustandsmaschinen, Effekte, ohne den Kern anzufassen.
3. **SMT-Automatisierung nur mit Zertifikat.** Solver dürfen Beweise finden, aber der Kernel prüft das Ergebnis nach (so arbeitet z. B. `bv_decide`). Damit bekommt man den Komfort von Option B ohne deren Vertrauensproblem.
4. **Zwei Wege zum ausführbaren Code:**
   - *Lean-nativ* für reine Logik (Geschäftsregeln, Parser, Protokolle, Policies): in Lean schreiben, beweisen, kompilieren.
   - *Rust als Zielsprache* für systemnahen Code: KI schreibt Rust, Übersetzung nach Lean (Aeneas-Ansatz), Beweis dort.
5. Eine eigene Sprache höchstens später und nur als **Oberfläche**, die nach Lean elaboriert, falls sich die Lean-Syntax für Zielnutzer als Hürde erweist.

## 5. Architektur

```
┌───────────────────────────────────────────────────────────────┐
│ 6  Auslieferung: Zertifikat, CI-Gate, Audit                   │
├───────────────────────────────────────────────────────────────┤
│ 5  KI-Schleife: Spec → Code+Beweis → Check → Fehler → erneut  │   nicht
├───────────────────────────────────────────────────────────────┤   vertrauens-
│ 4  Automatisierung: Taktiken, SMT mit Zertifikat, VC-Erzeugung│   würdig
├───────────────────────────────────────────────────────────────┤
│ 3  SoftLib: geprüfte Bausteine + Spezifikationsmuster         │ ← geprüft
├───────────────────────────────────────────────────────────────┤
│ 2  Spezifikationsschicht: Verträge, Effekte, Umgebungsmodelle │ ← vertraut (Review!)
├───────────────────────────────────────────────────────────────┤
│ 1  Kernel (Lean 4) + unabhängige Nachprüfer                   │ ← vertraut
└───────────────────────────────────────────────────────────────┘
```

### 5.1 Kernel und vertrauenswürdige Basis

Ehrliche Liste dessen, dem man am Ende vertrauen muss:

- Lean-Kernel (abgesichert durch unabhängige Reimplementierungen als Zweitprüfer)
- die Spezifikation selbst
- Umgebungsmodelle (Dateisystem, Netzwerk, Uhr, Datenbank)
- verwendete Axiome
- Compiler, Runtime, FFI-Grenzen

Daraus folgen harte Regeln, die das CI-Gate maschinell durchsetzt: kein `sorry`, keine zusätzlichen Axiome außerhalb einer Positivliste, kein `native_decide`, kein `unsafe`/`implemented_by`/`extern` außerhalb ausgewiesener, separat geprüfter Module. Gerade bei KI-Autoren ist das wichtig, weil ein Modell unter Optimierungsdruck genau diese Schlupflöcher findet.

### 5.2 Spezifikationsschicht

Mehrere Stile, je nach Baustein:

- **Eigenschaften reiner Funktionen** (Sätze über Definitionen)
- **Verträge** an effektbehaftetem Code (Hoare-Tripel, Vor-/Nachbedingungen, Invarianten)
- **Verfeinerung**: abstraktes Modell (Zustandsmaschine) ← konkrete Implementierung
- **Typen als Spezifikation**: ungültige Zustände nicht darstellbar machen

Beispiel einer wiederverwendbaren Spezifikation:

```lean
structure SortSpec (sort : List Int → List Int) : Prop where
  sorted : ∀ l, (sort l).Pairwise (· ≤ ·)
  perm   : ∀ l, (sort l).Perm l
```

Die KI liefert `sort` und einen Beweis von `SortSpec sort`. Der Mensch liest nur diese vier Zeilen.

### 5.3 SoftLib, das Gegenstück zu Mathlib

Zwei Arten von Inhalt:

- **Geprüfte Bausteine:** Datenstrukturen, Parser/Serialisierer mit Roundtrip-Beweis, Geld- und Datumsarithmetik, Zustandsmaschinen, Zugriffskontrolle, Ratenbegrenzung, Idempotenz- und Retry-Logik, Protokollkerne, kryptografische Primitive.
- **Spezifikationsmuster:** fertige, begutachtete Formulierungen häufiger Anforderungen ("Roundtrip", "Bilanz bleibt erhalten", "kein Zugriff ohne Berechtigung", "monoton", "idempotent"). Diese sind fast wertvoller als die Bausteine, weil sie das Spezifikationsproblem entschärfen: Man wählt geprüfte Muster aus, statt jedes Mal neu zu formulieren.

Organisation nach **Domänen** (Finanzen, Auth, Datenformate, verteilte Systeme …), jeweils mit Domänenmodell, Mustern, Bausteinen und Kompositionssätzen ("wenn A und B ihre Spezifikation erfüllen, erfüllt A∘B …"). Von Mathlib zu übernehmen: ein einziges Repository, strenge Reviews, einheitliche Konventionen, durchgängige CI. Ein sinnvoller Ausgangspunkt ist die Lean-Standardbibliothek plus bestehende Informatik-Bibliotheken, nicht die grüne Wiese.

### 5.4 KI-Schleife

```
Anforderung (natürliche Sprache)
   → Spezifikationsentwurf (KI)  → Review + Validierung (Mensch, Tests)   ← kritischer Schritt
   → Implementierung + Beweis (KI, iterativ gegen Kernel-Feedback)
   → Kernel-Check + Axiom-Audit
   → Zertifikat
```

Der Checker liefert präzise, maschinenlesbare Fehler; das ist ein ideales Rückkopplungssignal für Agenten. Die Bibliothek dient zugleich als Suchraum (Lemma-Suche) und als Trainingskorpus.

### 5.5 Auslieferung

Jedes Artefakt trägt ein **Zertifikat**: Hash der Spezifikation, Liste der Axiome, Kernel-Version, Hash des Quelltexts, verwendete Umgebungsmodelle. Dazu abgestufte Garantiestufen, weil nicht alles vollen Beweis lohnt:

| Stufe | Garantie |
|---|---|
| S0 | typkorrekt |
| S1 | Spezifikation vorhanden, eigenschaftsbasiert getestet |
| S2 | Kerneigenschaften bewiesen (z. B. keine Abstürze, Invarianten) |
| S3 | volle funktionale Korrektheit gegen Spezifikation bewiesen |
| S4 | S3 plus abgesicherte Übersetzung bis zum Binary |

## 6. Zentrale Risiken

1. **Falsche oder zu schwache Spezifikation.** Ein Beweis gegen `True` ist wertlos. Gegenmittel: Musterbibliothek, Ausführbarkeit der Spezifikation gegen Beispiele, eigenschaftsbasierte Tests, Mutationstests für Spezifikationen (lässt die Spezifikation eine absichtlich falsche Implementierung durch?), Rückübersetzung in natürliche Sprache zum Review, getrennte Modelle für Spezifikation und Implementierung.
2. **Compiler-Lücke.** Kurzfristig akzeptieren und dokumentieren (S3 statt S4), mittelfristig über den Rust-Weg oder Übersetzungsvalidierung verkleinern.
3. **Umgebungsmodelle.** Klein halten, zentral in SoftLib pflegen, gegen die echte Umgebung testen.
4. **Beweisaufwand.** Historisch ein Vielfaches des Codeaufwands. Die Wette des Projekts ist, dass KI genau diese Kosten drastisch senkt; das sollte der Prototyp früh messen.
5. **Bibliotheksaufbau.** Mathlib hat viele Jahre und hunderte Beitragende gebraucht. Ohne enge Domänenfokussierung am Anfang verläuft das im Sand.

## 7. Vorschlag für die nächsten Schritte

1. **Recherche und Abgrenzung** (kurz): aktueller Stand der Lean-Softwareverifikation und verwandter Initiativen, damit SoftLean darauf aufbaut statt dupliziert.
2. **Vertikaler Prototyp in einer engen Domäne:** eine Spezifikation, eine KI-erzeugte Implementierung mit Beweis, CI-Gate mit Axiom-Audit, Zertifikat. Kandidaten: Buchungskern (Bilanzerhaltung), Berechtigungsprüfung, Parser/Serialisierer, Ratenbegrenzer.
3. **Messen:** Wie oft schließt die KI den Beweis ohne Hilfe? Wie lesbar sind die Spezifikationen für Nicht-Experten? Wie stabil sind Beweise bei Änderungen?
4. **Erst danach:** Spezifikations-DSL, SoftLib-Struktur, Rust-Pfad.

## 8. Offene Entscheidungen

- **Zieldomäne** des ersten Prototyps
- **Zielgruppe:** Forschungsprojekt, internes Werkzeug oder Produkt?
- **Ausführungsziel:** reicht Lean-nativ zunächst, oder ist Rust/Integration in bestehende Systeme von Anfang an Pflicht?
- **Offenheit:** SoftLib als Open-Source-Gemeinschaftsprojekt (Mathlib-Modell) oder proprietär?
