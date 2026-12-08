# SoftLean – Concept (draft v0.1)

A system for the formal verification of software, modelled on Lean/Mathlib, as a basis of trust for AI-generated code.

As of 2026-12-06. Statements about the state of individual projects reflect the author's knowledge as of mid-2026 and should be checked specifically before any final commitment.

---

## 1. Core idea

In Lean you have to trust neither the author of a proof nor the tactics, only a small kernel that checks the finished proof. Exactly this property makes the model interesting for AI-generated software:

| Lean / mathematics | SoftLean / software |
|---|---|
| Theorem (statement) | Specification: what the program is supposed to do |
| Proof | Program **plus** correctness proof |
| Kernel checks the proof term | Kernel checks that the program satisfies the specification |
| Tactics, automation (not trusted) | AI generator, SMT solvers, tactics (not trusted) |
| Mathlib | Library of verified building blocks and specification patterns |

The consequence: the AI may be as unreliable as it likes. Whatever passes the checker is correct with respect to the specification. The human no longer has to read the code, only the specification.

This moves the problem, it does not make it disappear: **the specification becomes the real bottleneck** (section 6).

## 2. What distinguishes software from mathematics

These points determine where a one-to-one transfer does not work:

1. **Effects.** Programs have state, I/O, network, concurrency, time. A mathematical theorem does not. You need a model of the environment, and this model is part of the trusted base.
2. **The gap between the proved model and the running binary.** The proof is about a definition inside the prover. What runs is compiler output on a runtime on an operating system.
3. **Specifications are rarely complete.** "Sorts correctly" is easy to state, "invoicing is correct" is not.
4. **Non-functional properties.** Running time, memory, side channels and availability are covered poorly or not at all.
5. **Software changes all the time.** Proofs have to survive refactorings; proof stability is an economic factor.

## 3. Choice of language: the options

### Option A – Use and extend Lean 4 directly

Lean 4 is not only a prover but a full functional programming language (compiled via C to native code, implemented in itself).

- **For:** small kernel with independent re-checkers; strong metaprogramming (custom DSLs and tactics without touching the kernel); Mathlib available as soon as mathematics is needed (cryptography, numerics, probability); by far the most AI momentum among provers (training data, tooling, models); a growing software verification ecosystem (monadic program verification in the standard library, `grind`, `bv_decide`, Aeneas for Rust, CSLib, industrial use at AWS among others).
- **Against:** compiler and runtime are not verified; still immature for imperative, performance-critical or concurrent code; small pool of developers; language and libraries still change quickly.

### Option B – SMT-based verification languages (Dafny, Verus, F\*, Why3)

- **For:** high automation, specification right at the code (pre- and postconditions, invariants), closer to what ordinary developers are used to; Verus checks real Rust code; many AI benchmarks.
- **Against:** **no small kernel.** You have to trust the VC generator and the SMT solver (hundreds of thousands of lines). That contradicts the Lean principle that is supposed to be the foundation here. On top of that come proof instability (small changes send the solver into timeouts) and hardly any library culture in the style of Mathlib.

### Option C – Rocq (Coq) or Isabelle/HOL

- **For:** the greatest successes of software verification come from here (CompCert, seL4, Iris, CakeML as an end-to-end verified compiler).
- **Against:** less usable as a programming language, less AI momentum, a more fragmented library landscape. Very valuable as a source of ideas, less so as a base.

### Option D – Verify existing mainstream languages (Rust, C, Python, TypeScript)

- Rust is realistic: the ownership system removes aliasing, and there are translators into provers (Aeneas → Lean, hax, Verus).
- C is possible but expensive (VST, AutoCorres).
- Python and TypeScript in full are practically not verifiable (dynamic semantics, huge runtime). Only heavily restricted subsets.

### Option E – A completely new language with its own kernel

- **For:** maximum design freedom; effects, resources and specification could be designed together from the start.
- **Against:** years until it is usable; no ecosystem; the correctness of a new kernel first has to earn trust; and decisive for the AI use case: **no training data**. LLMs are markedly better in languages with a large corpus.

### Assessment

| Criterion | A Lean 4 | B Dafny/Verus | C Rocq/Isabelle | D Rust+translator | E New |
|---|---|---|---|---|---|
| Small trusted kernel | ++ | – – | ++ | depends on target | open |
| Automation | + | ++ | + | + | – – |
| Library ecosystem | ++ | – | + | + (Rust) | – – |
| Fitness for AI (corpus, tools) | ++ | + | o | + | – – |
| Practicality of the produced code | o | + | – | ++ | open |
| Effort to a first result | low | low | medium | medium | very high |

## 4. Recommendation

**Adapt Lean 4; no new language, no kernel of our own.** Concretely, a combination:

1. **Kernel = the Lean 4 kernel**, unchanged. The value of the system is built on top of it, not inside it.
2. **SoftLean as a Lean library plus an embedded specification language** (via Lean's macro and elaborator system). This is the "adaptation": custom syntax for contracts, state machines and effects, without touching the kernel.
3. **SMT automation only with a certificate.** Solvers may find proofs, but the kernel re-checks the result (this is how `bv_decide` works, for example). This gives the comfort of option B without its trust problem.
4. **Two paths to executable code:**
   - *Lean-native* for pure logic (business rules, parsers, protocols, policies): write it in Lean, prove it, compile it.
   - *Rust as a target language* for systems code: the AI writes Rust, it is translated to Lean (the Aeneas approach), and proved there.
5. A language of our own later at most, and only as a **surface** that elaborates to Lean, should the Lean syntax turn out to be a hurdle for the intended users.

## 5. Architecture

```
┌───────────────────────────────────────────────────────────────┐
│ 6  Delivery: certificate, CI gate, audit                      │
├───────────────────────────────────────────────────────────────┤
│ 5  AI loop: spec → code+proof → check → errors → again        │   not
├───────────────────────────────────────────────────────────────┤   trusted
│ 4  Automation: tactics, SMT with certificate, VC generation   │
├───────────────────────────────────────────────────────────────┤
│ 3  SoftLib: verified building blocks + specification patterns │ ← verified
├───────────────────────────────────────────────────────────────┤
│ 2  Specification layer: contracts, effects, environment models│ ← trusted (review!)
├───────────────────────────────────────────────────────────────┤
│ 1  Kernel (Lean 4) + independent re-checkers                  │ ← trusted
└───────────────────────────────────────────────────────────────┘
```

### 5.1 Kernel and trusted base

An honest list of what you have to trust in the end:

- the Lean kernel (backed by independent reimplementations as second checkers)
- the specification itself
- environment models (file system, network, clock, database)
- the axioms used
- compiler, runtime, FFI boundaries

From this follow hard rules that the CI gate enforces mechanically: no `sorry`, no additional axioms outside an allow-list, no `native_decide`, no `unsafe`/`implemented_by`/`extern` outside designated, separately reviewed modules. This matters especially with AI authors, because a model under optimisation pressure finds exactly these loopholes.

### 5.2 Specification layer

Several styles, depending on the building block:

- **Properties of pure functions** (theorems about definitions)
- **Contracts** on effectful code (Hoare triples, pre- and postconditions, invariants)
- **Refinement**: abstract model (state machine) ← concrete implementation
- **Types as specification**: make invalid states unrepresentable

Example of a reusable specification:

```lean
structure SortSpec (sort : List Int → List Int) : Prop where
  sorted : ∀ l, (sort l).Pairwise (· ≤ ·)
  perm   : ∀ l, (sort l).Perm l
```

The AI delivers `sort` and a proof of `SortSpec sort`. The human reads only these four lines.

### 5.3 SoftLib, the counterpart to Mathlib

Two kinds of content:

- **Verified building blocks:** data structures, parsers/serialisers with a round-trip proof, money and date arithmetic, state machines, access control, rate limiting, idempotency and retry logic, protocol cores, cryptographic primitives.
- **Specification patterns:** ready-made, reviewed formulations of common requirements ("round trip", "balance is conserved", "no access without permission", "monotone", "idempotent"). These are almost more valuable than the building blocks, because they defuse the specification problem: you pick verified patterns instead of formulating from scratch each time.

Organised by **domain** (finance, auth, data formats, distributed systems, …), each with a domain model, patterns, building blocks and composition theorems ("if A and B satisfy their specifications, then A∘B satisfies …"). To be adopted from Mathlib: a single repository, strict reviews, uniform conventions, CI throughout. A sensible starting point is the Lean standard library plus existing computer science libraries, not a green field.

### 5.4 AI loop

```
Requirement (natural language)
   → Draft specification (AI)  → review + validation (human, tests)   ← critical step
   → Implementation + proof (AI, iterating against kernel feedback)
   → Kernel check + axiom audit
   → Certificate
```

The checker returns precise, machine-readable errors; this is an ideal feedback signal for agents. The library serves both as a search space (lemma search) and as a training corpus.

### 5.5 Delivery

Every artefact carries a **certificate**: hash of the specification, list of axioms, kernel version, hash of the source, environment models used. In addition, graded guarantee levels, because not everything is worth a full proof:

| Level | Guarantee |
|---|---|
| S0 | type-correct |
| S1 | specification exists, property-based tested |
| S2 | core properties proved (e.g. no crashes, invariants) |
| S3 | full functional correctness proved against the specification |
| S4 | S3 plus a secured translation down to the binary |

## 6. Main risks

1. **Wrong or too weak a specification.** A proof against `True` is worthless. Countermeasures: a pattern library, running the specification against examples, property-based tests, mutation tests for specifications (does the specification let a deliberately wrong implementation through?), translation back into natural language for review, separate models for specification and implementation.
2. **Compiler gap.** Accept and document it in the short term (S3 instead of S4); shrink it in the medium term via the Rust path or translation validation.
3. **Environment models.** Keep them small, maintain them centrally in SoftLib, test them against the real environment.
4. **Proof effort.** Historically a multiple of the coding effort. The bet of the project is that AI cuts exactly this cost drastically; the prototype should measure that early.
5. **Building the library.** Mathlib took many years and hundreds of contributors. Without a narrow domain focus at the start, this peters out.

## 7. Proposed next steps

1. **Research and scoping** (short): the current state of software verification in Lean and of related initiatives, so that SoftLean builds on it instead of duplicating it.
2. **A vertical prototype in a narrow domain:** one specification, one AI-generated implementation with proof, a CI gate with axiom audit, a certificate. Candidates: ledger core (conservation), permission checking, parser/serialiser, rate limiter.
3. **Measure:** How often does the AI close the proof without help? How readable are the specifications for non-experts? How stable are proofs under change?
4. **Only then:** specification DSL, SoftLib structure, Rust path.

Status as of 2026-12-08: step 2 exists for the ledger core, with the CI gate and axiom audit but without a certificate, and with a small application around the core. It is described in the [documentation](docs/DOCUMENTATION.md). Steps 1, 3 and 4 are open.

## 8. Open decisions

- **Target domain** of the first prototype
- **Audience:** research project, internal tool or product?
- **Execution target:** is Lean-native enough for now, or is Rust/integration into existing systems mandatory from the start?
- **Openness:** SoftLib as an open-source community project (the Mathlib model) or proprietary?
