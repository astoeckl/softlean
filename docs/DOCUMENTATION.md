# SoftLean – Documentation

This documentation describes the current state of the prototype: a verified ledger core, and around it a small bookkeeping application that runs in the browser. It covers how the repository is laid out, what the core guarantees, how the gate works, how to use the core as a library, as a process and through the web page, and how to extend all of it.

The prototype has three layers, and only the innermost is proved:

| Layer | Files | Status |
|---|---|---|
| Ledger core | `SoftLean/Ledger/` | specified and proved in Lean |
| `ledgerd`, the core as a process | `Server.lean` | not verified; the type checker ensures it holds only valid ledgers |
| Web server and page | `web/` | not verified; reaches the ledger only through `ledgerd` |

The rationale for the approach (why Lean 4, which alternatives exist, where the project is heading) is in [CONCEPT.md](../CONCEPT.md). The [README](../README.md) gives a short introduction.

## Contents

1. [The trust model](#1-the-trust-model)
2. [Repository layout](#2-repository-layout)
3. [Setting up, building, checking](#3-setting-up-building-checking)
4. [The ledger core: domain model](#4-the-ledger-core-domain-model)
5. [The specification](#5-the-specification)
6. [Proved theorems](#6-proved-theorems)
7. [Implementation and proof](#7-implementation-and-proof)
8. [The gate](#8-the-gate)
9. [Using the core](#9-using-the-core)
10. [Extending](#10-extending)
11. [Limits of the guarantee](#11-limits-of-the-guarantee)
12. [Glossary](#12-glossary)

## 1. The trust model

The code is organised around a single question: whom do you have to believe?

| Part | Who writes it? | Who checks it? |
|---|---|---|
| Specification | a human, or an AI with human sign-off | **a human, by reading** |
| Consequences (statements) | anyone | a human reads the statements, the Lean kernel checks the proofs |
| Implementation | anyone, including an AI | the Lean kernel |
| Proof | anyone, including an AI | the Lean kernel |

So the implementation and the proof may be faulty, unreadable or from an unreliable source. If the kernel accepts the proof, the implementation satisfies the specification. A wrong proof is not accepted.

The programs around the core, `ledgerd` and the web page, are outside this table: nobody proves them, and tests check them only by example. They are built so that their mistakes stay harmless for the ledger itself. They can only pass requests to the core, and the core accepts exactly the admissible ones. A mistake in them can send a different request than the user meant or show an answer wrongly; it cannot produce a ledger that breaks the rules. The [limits](#11-limits-of-the-guarantee) say precisely where this line runs.

What you have to believe is therefore:

- the specification in [Spec.lean](../SoftLean/Ledger/Spec.lean), about 190 lines,
- the Lean kernel and the three standard axioms `propext`, `Classical.choice`, `Quot.sound`,
- that the [gate](#8-the-gate) has actually run,
- for the running program, additionally the compiler and the runtime, see [limits](#11-limits-of-the-guarantee).

## 2. Repository layout

```text
CONCEPT.md                    Concept: approach, choice of language, architecture, risks
README.md                     Short introduction
docs/DOCUMENTATION.md         this file
lean-toolchain                pinned Lean version (v4.36.0)
lakefile.toml                 Build description: library SoftLean, programs demo and ledgerd
SoftLean.lean                 Root of the library, imports all modules
SoftLean/Audit.lean           the #assert_axioms command
SoftLean/Ledger/Spec.lean     Specification of the ledger core   (trusted)
SoftLean/Ledger/Theory.lean   Consequences of the specification
SoftLean/Ledger/Impl.lean     Implementation                     (not trusted)
SoftLean/Ledger/Proof.lean    Proof: implementation satisfies specification
SoftLean/Ledger/Store.lean    Storage format, saving and loading, with theorems
SoftLean/Ledger/Book.lean     Interface for programs around the core
SoftLean/Ledger/Gate.lean     Axiom audit and executable examples
Main.lean                     Demo program
Server.lean                   ledgerd: the core as a process    (not verified)
web/server.py                 Web server in front of ledgerd    (not verified)
web/index.html                The page it serves                (not verified)
examples/chart.json           Example chart of accounts for ledgerd
scripts/gate.sh               the gate
scripts/smoke.sh              Smoke test of ledgerd, part of the gate
scripts/web_smoke.py          Smoke test of the web server, part of the gate
.githooks/pre-push            runs the gate before every push
.github/workflows/gate.yml    runs the gate on GitHub
```

The modules depend on each other like this:

```text
Spec ──► Theory ──► Store ──┐
  │                         ▼
  └────► Impl ──► Proof ──► Book ──► Gate ◄── Audit
                              │
                              └────► Server (ledgerd) ◄── web/server.py ◄── browser
```

`Theory` and `Store` do not know the implementation. Their theorems therefore hold for every implementation that satisfies the specification, not only for the existing one.

The project uses only Lean itself and its standard library `Std`, no Mathlib. The web server uses only the Python standard library, and the page no JavaScript libraries.

### The layers at run time

```text
browser ── HTTP, JSON ──► web/server.py ── one JSON line ──► ledgerd ── Book.post ──► core
 page                     (Python)         stdin / stdout    (Lean)                   (proved)
                                                                │
                                                                └── appends to the journal file
```

What happens when someone presses **Post** on the page:

1. The page turns the typed amounts into cents and sends the postings to `POST /api/post`.
2. The web server writes them as one `post` line to the standard input of `ledgerd`.
3. `ledgerd` parses the line and calls `Book.post`. The core decides: it returns either the new ledger or a reason.
4. If the request was accepted, `ledgerd` appends it to the journal file and only then answers and switches to the new ledger.
5. The answer travels back unchanged. The page shows the entry number or the reason, and reloads balances and journal.

Only step 3 is covered by the proof. Steps 1, 2, 4 and 5 are ordinary code.

## 3. Setting up, building, checking

You need [elan](https://github.com/leanprover/elan), Lean's version manager. elan picks the Lean version itself from `lean-toolchain`. The web page and its test in the gate also need Python 3, without any packages.

Enable the pre-push hook once per clone:

```bash
git config core.hooksPath .githooks
```

Check everything (forbidden constructs, full rebuild, axiom audit, examples, smoke tests):

```bash
./scripts/gate.sh
```

Only build, without rebuilding from scratch:

```bash
lake build
```

Run the demo program:

```bash
lake exe demo
```

The output of the demo:

```text
0: deposit 1000.00 into the bank: posted
1: withdrawal 200.00 to cash: posted
unbalanced transaction: REJECTED (debit and credit differ)
transaction on unknown account 99: REJECTED (account 99 is not in the chart)
withdrawal 2000.00 (over the limit): REJECTED (account 1 would drop below its floor)
2: reversal of entry 1: posted
reversal of entry 1, second attempt: REJECTED (the entry has already been reversed)
reversal of the reversal entry (entry 2): REJECTED (the entry is itself a reversal)
reversal of entry 7: REJECTED (no such journal entry)
journal entries: 3
  entry 0: transaction, 2 postings
  entry 1: transaction, 2 postings
  entry 2: reversal of entry 1, 2 postings
account 1: 100000
account 2: -100000
account 3: 0
sum: 0
stored form:
  0 1 100000 2 -100000
  0 3 20000 1 -20000
  1 1
loaded again: 3 entries, balances unchanged: true
```

Start the web page, after `lake build`, and open http://localhost:8080:

```bash
python3 web/server.py --journal journal.txt
```

The options and the routes are described under [In the browser: the web page](#in-the-browser-the-web-page).

## 4. The ledger core: domain model

The core models double-entry bookkeeping in its simplest form.

| Term | Lean name | Meaning |
|---|---|---|
| Account | `Account` | a natural number, the account number |
| Posting | `Posting` | an amount on an account |
| Transaction | `Txn` | several postings that belong together |
| Journal entry | `Entry` | a posted transaction, plus, for reversal entries, the number of the reversed entry |
| Journal | `Journal` | all accepted entries in order |
| Chart of accounts | `Chart` | the existing accounts and their floors |
| Request | `Request` | a transaction or the reversal of an entry |
| Reason | `Reason` | why a request was rejected |

Some conventions:

- **Amounts** are integers in the smallest currency unit (cents). Positive means debit, negative means credit. There is one currency.
- **The number of a journal entry** is its position in the journal, starting at 0. The core assigns it itself; `size` returns the number the next entry will get.
- **The floor** of an account is either an amount (`some m`: the balance must never drop below `m`) or absent (`none`: no limit). `some 0` means no overdraft, `some (-50000)` means overdraft up to 500.00. The chart does not allow a floor above 0, because otherwise the empty ledger would already be invalid.
- **The chart of accounts is fixed.** It is a parameter of the core and does not change at run time.

## 5. The specification

The specification is contained entirely in [Spec.lean](../SoftLean/Ledger/Spec.lean). It contains no implementation and no proof. This section explains its parts in the order of the file; the file itself is always authoritative.

### Balance according to the journal

`balanceOf j a` is the balance of account `a`, computed as the sum of the effects of all journal entries on `a`. This is the reference every implementation is measured against. It is deliberately slow and obviously right.

### Admissible transaction

`Admissible C j t` says when the transaction `t` may be posted at journal `j`:

1. `balanced`: The sum of its amounts is 0.
2. `known`: Every posting names an account from the chart.
3. `floors`: After posting, every account in the chart respects its floor.

### Admissible request

`Accepts C j r e` says when the request `r` is admissible, and at the same time fixes which entry `e` goes into the journal.

- **Transaction `t`:** admissible if `t` is admissible. The entry is `t` without a reversal reference.
- **Reversal of entry `i`:** admissible if
  1. entry `i` exists,
  2. it is not itself a reversal,
  3. no entry in the journal already reverses it,
  4. its reverse transaction is admissible.

  The entry is the reverse of the original's transaction with a reference to `i`. The reverse transaction (`Txn.reverse`) has the same postings with the sign flipped.

For a reversal the caller supplies only the number. Which amounts are reversed is determined by the journal entry alone.

### Rejection reasons

`Reason` lists the six reasons for which a request can be rejected.

| Reason | Applies if |
|---|---|
| `unbalanced` | the amounts of the transaction do not sum to 0 |
| `unknownAccount a` | the transaction has a posting on `a`, and `a` is not in the chart |
| `belowFloor a` | `a` is in the chart and would end up below its floor |
| `noSuchEntry` | there is no journal entry with the given number |
| `isReversal` | the entry to be reversed is itself a reversal |
| `alreadyReversed` | some entry in the journal already reverses it |

`TxnViolates C j t ρ` says that reason `ρ` truly applies to the transaction `t`; these are the first three rows. `Justified C j r ρ` says the same for a whole request: for a transaction it is `TxnViolates`, for a reversal it is one of the last three rows or a violation by the reverse transaction.

If several reasons apply, each of them is justified. The specification does not prescribe which one an implementation reports.

### Interface of the implementation

`Impl` describes what an implementation has to provide: a freely chosen state type, the empty ledger and four operations.

| Operation | Type | Meaning |
|---|---|---|
| `post` | `State → Request → Except Reason State` | execute a request; `.error ρ` means rejected for reason `ρ` |
| `balance` | `State → Account → Int` | query a balance |
| `size` | `State → Nat` | number of journal entries |
| `entry` | `State → Nat → Option Entry` | read the journal entry with a given number |

The specification says nothing about the internal structure of the state. Whether the implementation stores a journal is its own business.

### Reachable states

`Reachable C I s j` connects a state `s` of the implementation with a journal `j`: `s` arose from the empty ledger through admissible requests, and `j` is the journal that resulted according to the specification.

The journal here is an imagined log alongside the implementation. It serves as the yardstick and does not have to occur in the implementation.

### Correctness

`Correct C I` is the actual specification. An implementation `I` is correct for the chart `C` if in every reachable state:

1. `accepts`: Every admissible request is accepted.
2. `rejects`: Every inadmissible request is rejected with some reason.
3. `reason_valid`: A reported reason truly applies (`Justified`).
4. `balance_eq`: The balance returned is the balance according to the journal.
5. `size_eq`: The size returned is the length of the journal.
6. `entry_eq`: Reading entry `i` returns exactly entry `i` of the journal.

Points 1 and 2 together fix completely which requests `post` accepts: the implementation has no leeway there. Its only freedom is which of several applicable reasons it reports.

### What to look for when reviewing

A specification can be wrong in two ways, and no proof notices either:

- **Too weak:** It allows behaviour that is wrong in the domain. The question when reading `Admissible` and `Accepts` is: is a condition missing? For `TxnViolates` and `Justified` the question is: does each reason say what its name promises?
- **Too strong or unsatisfiable:** It forbids legitimate behaviour. The executable examples in [Gate.lean](../SoftLean/Ledger/Gate.lean) help against this; they show that typical sequences do go through.

## 6. Proved theorems

The theorems are in [Theory.lean](../SoftLean/Ledger/Theory.lean), those about the storage format in [Store.lean](../SoftLean/Ledger/Store.lean), those about `Book` in [Book.lean](../SoftLean/Ledger/Book.lean), the main theorem in [Proof.lean](../SoftLean/Ledger/Proof.lean). Each is checked by the kernel and covered by the axiom audit.

### Main theorem

| Theorem | Statement |
|---|---|
| `correct` | For every chart `C`, the implementation `impl C` is correct: `Correct C (impl C)`. |

### Consequences for every correct implementation

These theorems assume `Correct C I` and talk about what the implementation returns.

| Theorem | Statement |
|---|---|
| `conservation` | In every reachable state, the balances of all accounts in the chart sum to 0. |
| `floors_respected` | In no reachable state is an account below its floor. |
| `untouched` | An accepted request does not change the balance of any account that does not occur in its entry. |
| `reachable_of_post` | If the implementation accepts a request in a reachable state, then the request was admissible, and the resulting state is reachable. |

`reachable_of_post` closes a gap that is easy to miss. "Reachable" is defined via admissibility in the specification. The theorem shows that a correct implementation cannot produce any other states at all. The other theorems therefore hold for everything that really occurs in operation.

### Statements about every reachable journal

These theorems do not need correctness; they follow from the definition of "reachable" alone.

| Theorem | Statement |
|---|---|
| `journal_valid` | Every entry is balanced and names only accounts in the chart; the journal balances respect all floors. |
| `reversal_once` | Every entry has at most one reversal entry. |
| `reversal_bound` | Every reversal entry refers to an earlier entry that is not itself a reversal, and contains exactly the reverse of its transaction. |

### Rejection reasons

The first two theorems are about the specification alone. They show that the reasons fit the admissibility rules, which is a check on the specification itself.

| Theorem | Statement |
|---|---|
| `Justified.not_accepts` | A request to which a reason applies is not admissible. |
| `exists_reason` | Every inadmissible request has a reason that applies. |
| `error_not_accepts` | If a correct implementation reports a reason, the request was not admissible. |

### Replay and persistence

A ledger is saved as the list of its requests and loaded by replaying them. The statements use a few definitions that have to be read along with them: `Entry.request` (the request that produced an entry), `replay` (execute requests one after the other from the empty ledger, stopping at the first rejection), `journalOf` (the journal read through `size` and `entry`), and `save`, `load` and `LoadError` in `Store.lean`.

| Theorem | Statement |
|---|---|
| `replay_journal` | Replaying the requests of a reachable journal succeeds and leads to a state with exactly that journal. |
| `replay_reachable` | If replaying a list of requests succeeds, the resulting state is reachable and its journal consists of exactly those requests. |
| `journalOf_eq` | Reading the journal from a correct implementation returns the journal. |
| `decode_encode` | Decoding the stored form of a list of requests returns the same requests. |
| `load_save` | Loading what was saved from a reachable state succeeds and leads to a state with the same journal. |
| `load_save_same` | After that, every balance, the size and every entry read the same as before saving. |
| `load_reachable` | If loading succeeds, the resulting state is reachable. |

The state after loading is not claimed to be equal to the state before saving, only to have the same journal. The internal hash tables may be laid out differently; everything the interface returns is the same.

`load_reachable` is what makes a stored ledger safe to accept: whatever is in the file, either loading fails or the result obeys all rules of the ledger. A manipulated file can still describe a different valid ledger than the one that was saved; protecting against that needs a signature or checksum outside the core.

### A ledger that carries its proof

[Book.lean](../SoftLean/Ledger/Book.lean) defines `Book C`: a state of the implementation together with a proof that it is reachable. The proof exists only for the type checker and is erased at run time.

| Theorem | Statement |
|---|---|
| `Book.conservation` | In every `Book`, the balances of all accounts in the chart sum to 0. |
| `Book.floors` | In every `Book`, no account is below its floor. |
| `Book.load_save` | Loading what was saved from a `Book` succeeds, and balances, size and entries read the same. |
| `floorIn_nonpos` | A chart built by `Chart.build` has no floor above 0. |

These are the earlier theorems without the precondition "reachable": a `Book` cannot be anything else.

### Pure calculation rules

| Theorem | Statement |
|---|---|
| `reverse_balanced` | The reverse of a balanced transaction is balanced. |
| `reversal_cancels` | If the reverse of an entry appears later in the journal, all balances are as if neither existed, whatever was posted in between. |

## 7. Implementation and proof

Nobody has to read this section in order to trust the guarantee. It helps if you want to change the implementation.

### Implementation

[Impl.lean](../SoftLean/Ledger/Impl.lean) deliberately deviates from the specification in three places in order to be faster:

| Specification | Implementation |
|---|---|
| Balance = sum over the whole journal | balances in a hash map, updated with every transaction |
| Check the floors of all accounts | check only the accounts the transaction touches |
| Search the journal for an earlier reversal | look up reversed numbers in a hash set |

The state consists of these three parts: `balances`, `journal` (as an array, for access by number) and `reversed`.

When a transaction fails the check, `explain` determines the reason: the first violated condition in the order balanced, known accounts, floors. For a reversal, the order is: entry exists, is not a reversal, has not been reversed, reverse transaction passes the check.

### Proof idea

[Proof.lean](../SoftLean/Ledger/Proof.lean) introduces an invariant `Inv C s j` that ties the state `s` to the journal `j`:

| Field | Statement |
|---|---|
| `bal` | The hash map returns the journal balance for every account. |
| `floors` | The journal balances respect all floors. |
| `journal` | The stored journal is `j`. |
| `reversed` | A number is in the hash set exactly if some entry in `j` reverses it. |

The proof proceeds in four steps:

1. `impl_inv`: The invariant holds in every reachable state.
2. `post_of_accepts` and `accepts_of_post`: Under the invariant, `post` accepts exactly the admissible requests.
3. `justified_of_post`: Under the invariant, a reported reason truly applies.
4. `correct`: The six points of `Correct` follow from these.

That it suffices to check only the touched accounts is due to `floors`: all other accounts already respected their floor before and do not change.

### The interface for programs: `Book`

A program around the core should not handle the bare `State`, because nothing stops it from constructing a state by hand. `Book C` closes this: its only sources are `Book.empty`, `Book.post` and `Book.load`, and each of them has to supply the proof of reachability, which they get from the main theorem. Code that holds a `Book` and passes the gate can therefore not hold an invalid ledger.

`Chart.build` turns a list of accounts with floors, read at run time, into a `Chart`. It checks the two conditions a chart has to satisfy and fails with `duplicateAccount` or `positiveFloor` otherwise.

### Storage format

[Store.lean](../SoftLean/Ledger/Store.lean) stores one line per request, each line a list of decimal integers:

| Request | Line |
|---|---|
| transaction | `0 a₁ m₁ a₂ m₂ …`, account and amount of each posting |
| reversal of entry `i` | `1 i` |

Reversals are stored as a reference, not as the reverse transaction, so that loading runs them through the same checks as the original request.

`save` reads the journal through the interface and encodes it; `load` decodes the lines and replays them. `load` fails with `malformed` if a line is not a request, and with `rejected ρ` if the core rejects a stored request for reason `ρ`.

The file works on lines that are already split into tokens (`List (List String)`). The round trip of each integer through its decimal text is proved, using a theorem from Lean's standard library. Joining tokens with spaces and lines with newlines is left to the caller.

## 8. The gate

The gate is where "there is a proof" turns into "the proof was checked and bypasses nothing". It consists of [scripts/gate.sh](../scripts/gate.sh) and [Gate.lean](../SoftLean/Ledger/Gate.lean).

### What it checks

1. **Forbidden constructs in the source.** A text search over all Lean files, including `Server.lean`, triggers on `sorry`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `@[csimp`, custom `axiom` declarations, `partial def`, `debug.skipKernelTC` and disabled linters. These are the known ways to slip something past the kernel unchecked, or to give the compiler different code than the proof.
2. **Full rebuild.** The build directory is deleted and everything is rebuilt. Every warning counts as an error.
3. **Type of the main theorem.** `Gate.lean` requires that `correct` proves exactly the statement `Correct C (impl C)`.
4. **Axiom audit.** `#assert_axioms` from [Audit.lean](../SoftLean/Audit.lean) aborts the build if one of the named theorems depends on anything other than the three standard axioms. This also catches a loophole that comes in through a detour or a dependency and that the text search does not see.
5. **Executable examples.** 29 `#guard` lines compute concrete sequences against an example chart of accounts, including the reason reported for each rejection and saving and loading. They prove nothing new, but show that the specification admits and rejects what is expected.
6. **Smoke test of `ledgerd`.** [scripts/smoke.sh](../scripts/smoke.sh) runs a fixed sequence of requests against the built binary and compares the responses with the expected ones, restarts on the journal file that was written, and checks that a manipulated journal file is refused. This is a test, not a proof.
7. **Smoke test of the web server.** [scripts/web_smoke.py](../scripts/web_smoke.py) starts the web server on a free port and checks that postings and reversals arrive, that rejections come back with their reason, that the server refuses what it should refuse, and that a restart shows the same state. Also a test, not a proof.

### Where it runs

| Place | Trigger | Effect |
|---|---|---|
| locally | `./scripts/gate.sh` | feedback while developing |
| pre-push hook | `git push` | checks the commit being pushed, not the working directory; aborts the push |
| GitHub Actions | pull request, push to `main` | the `gate` check; without it nothing can be merged into `main` |

The hook can be bypassed locally, the check on GitHub cannot: `main` accepts no direct pushes, not even from administrators.

### What it does not check

- Whether the specification is right in the domain. That remains a human's job.
- Theorems that are not in the `#assert_axioms` list. A new theorem has to be added there, otherwise only the text search applies to it.
- The text search is coarse. It also triggers if one of the words occurs in a comment. That is intended: better a false alarm than a gap.
- The Python and HTML files in `web/`. The text search and the kernel do not apply to them; only the smoke test runs them.
- The two smoke tests cover the cases written into them and nothing else. They show that the programs start and answer as expected on those cases.

## 9. Using the core

There are three ways to use the core, from the inside out:

| Way | For whom | What you get |
|---|---|---|
| Lean library | Lean code | `post`, `save`, `load`, and the theorems applied to your own chart |
| [`ledgerd`](#as-a-process-ledgerd) | programs in any language | a JSON protocol over standard input and output, and a journal file |
| [Web page](#in-the-browser-the-web-page) | a person | posting, reversing and viewing in the browser |

### As a Lean library

You define a chart of accounts, call `post`, and can apply the theorems to your own chart.

```lean
import SoftLean
open SoftLean.Ledger

/-- Two accounts: 10 = current account (no overdraft), 20 = revenue (no limit). -/
def myChart : Chart where
  accounts := [10, 20]
  nodup := by decide
  floor := fun a => if a = 10 then some 0 else none
  floor_nonpos := by
    intro a m h
    split at h
    · cases h; decide
    · cases h

def payment : Txn := ⟨[⟨10, 2500⟩, ⟨20, -2500⟩]⟩   -- 25.00 revenue into the current account

def sequence : Except Reason State := do
  let s ← post myChart {} (.txn payment)   -- entry 0
  let s ← post myChart s (.reversal 0)     -- entry 1
  return s

#guard sequence.toOption.map (balance · 10) = some 0
#guard sequence.toOption.map size = some 2

-- a second reversal is rejected, with the reason
def again : Except Reason State := do
  let s ← sequence
  post myChart s (.reversal 0)

#guard (match again with | .error .alreadyReversed => true | _ => false)

-- save and load: the stored form is one line of tokens per request
#guard sequence.toOption.map (save (impl myChart)) =
  some [["0", "10", "2500", "20", "-2500"], ["1", "0"]]
#guard (match load (impl myChart) [["0", "10", "2500", "20", "-2500"], ["1", "0"]] with
  | .ok s => balance s 10 == 0 && size s == 2
  | .error _ => false)

-- conservation for your own chart, without a new proof
example {s : State} {j : Journal} (hr : Reachable myChart (impl myChart) s j) :
    (myChart.accounts.map (balance s)).sum = 0 :=
  conservation (correct myChart) hr
```

A chart comes with two proof obligations: `nodup` (no account occurs twice) and `floor_nonpos` (no floor is above 0). For a concrete chart, Lean discharges both by computation, as in the example.

`save` and `load` take the implementation as an argument, here `impl myChart`. Writing the lines to a file and reading them back is up to the caller: join the tokens of a line with spaces and the lines with newlines, and split them again when reading.

On rejection, `post` returns `.error ρ` with a reason `ρ` that is proved to apply. Turning the reason into a message for a user is up to the caller; the demo program shows one way.

A program that keeps a ledger over time should hold it as a `Book` rather than as a bare `State`, see [The interface for programs: `Book`](#the-interface-for-programs-book). `Server.lean` is the example for this.

### As a process: `ledgerd`

`ledgerd` wraps the core in a process, so that programs in other languages can use it.

```bash
lake exe ledgerd examples/chart.json journal.txt
```

The first argument is the chart of accounts as JSON, the second the journal file. A missing journal file means an empty ledger. At start the journal file is replayed through the core; if it contains a line that is not a request or a request the core rejects, `ledgerd` prints the reason and exits with code 1.

The chart file lists the accounts. `name` is optional and only passed through; `floor` is optional, and leaving it out means no limit:

```json
{
  "accounts": [
    { "id": 1, "name": "Bank", "floor": -50000 },
    { "id": 2, "name": "Equity" },
    { "id": 3, "name": "Cash", "floor": 0 }
  ]
}
```

The process reads one JSON object per line from standard input and writes one per line to standard output. The first line it writes is `{"entries":n,"ok":true,"ready":true}`.

| Request | Response on success |
|---|---|
| `{"op":"post","postings":[{"account":1,"amount":100000}, …]}` | `{"entry":n,"ok":true}` with the number of the new entry |
| `{"op":"reverse","entry":n}` | `{"entry":m,"ok":true}` with the number of the reversal entry |
| `{"op":"balances"}` | `{"balances":[{"account":…,"name":…,"floor":…,"balance":…}, …],"ok":true,"sum":0}` |
| `{"op":"journal"}` | `{"journal":[{"entry":…,"postings":[…],"reversalOf":…}, …],"ok":true}` |

Failures have `"ok":false` and an `error`:

| `error` | Meaning | Further fields |
|---|---|---|
| `rejected` | the core rejected the request | `reason` (the name of the `Reason`), `message`, and `account` where the reason has one |
| `badRequest` | the line is not a valid request | `message` |
| `storage` | the journal file could not be written; the request did not take effect | `message` |

An accepted request is written to the journal file and flushed before it is answered and before the process switches to the new state. So whatever was answered with `"ok":true` is in the file.

Requests are processed strictly one after the other. A caller that serves several users has to send their requests through this one process.

### In the browser: the web page

[web/server.py](../web/server.py) starts one `ledgerd` process and serves [web/index.html](../web/index.html). It uses only the Python standard library. Build first, so that the `ledgerd` binary exists.

```bash
lake build
```

```bash
python3 web/server.py --journal journal.txt
```

| Option | Default | Meaning |
|---|---|---|
| `--chart` | `examples/chart.json` | chart of accounts |
| `--journal` | `journal.txt` | journal file; created if missing |
| `--port` | `8080` | port on `localhost` |
| `--ledgerd` | `.lake/build/bin/ledgerd` | the binary to start |

The page shows the accounts with floor and balance, a form for a transaction with any number of lines, and the journal with a button to reverse an entry. A rejection appears with the reason the core reported. The form does not check whether debit and credit match; it sends the transaction and lets the core decide.

The server offers three routes besides the page:

| Route | Body | Passed to `ledgerd` as |
|---|---|---|
| `GET /api/state` | | `balances` and `journal`, answered together as `{"balances":…,"sum":…,"journal":…,"ok":true}` |
| `POST /api/post` | `{"postings":[…]}` | `post` |
| `POST /api/reverse` | `{"entry":n}` | `reverse` |

The answer to a `POST` is the response of `ledgerd`, unchanged. The HTTP status is 200 if it was accepted, 422 for `rejected`, 400 for `badRequest`, 500 for `storage`, and 502 if `ledgerd` is no longer running.

The server keeps no state of its own. It sends the requests of all browser windows through the one process, one at a time. If `ledgerd` refuses to start, for example because of a manipulated journal file, the server prints the reason and exits.

There is no login. The server therefore listens on `127.0.0.1` only, answers only requests addressed to `localhost` or `127.0.0.1`, and accepts a `POST` only with the content type `application/json`, so that another website open in the same browser cannot post through it. It is meant for one person on their own machine, not for a network.

## 10. Extending

### Adding a domain requirement

The order is always the same, and it starts with the specification:

1. **Change the specification** in `Spec.lean`. This is the step that needs human sign-off.
2. **State consequences** in `Theory.lean`: what should follow from the new rule? If an expected property cannot be proved, the specification is usually too weak.
3. **Adapt the implementation** in `Impl.lean`.
4. **Update the proof** in `Proof.lean`, usually via a new field of the invariant.
5. **Extend the gate** in `Gate.lean`: add new theorems to `#assert_axioms`, add examples for the new case and for its rejection.
6. Run `./scripts/gate.sh` and open a pull request.

Steps 3 and 4 are the ones an AI can take over without having to be trusted.

### Replacing the implementation

A different implementation needs its own file with a value of type `Impl` and a proof of `Correct C` for it. The theorems from `Theory.lean` then hold without further work, because they only assume `Correct`.

### Adding a new building block

A new building block follows the same pattern in its own directory `SoftLean/<Name>/` with the five files `Spec`, `Theory`, `Impl`, `Proof`, `Gate`, registered in `SoftLean.lean`. The `#assert_axioms` command is not tied to the ledger core.

### Extending `ledgerd` and the web page

This code is not verified, so the rule is about where it may touch the ledger:

- `Server.lean` holds the ledger only as a `Book` and changes it only through `Book.post`. A new operation that changes the ledger is a new kind of `Request` in the specification first, not a shortcut in the server.
- A new query, such as a filtered journal, reads from the `Book` through `balance`, `size` and `entry` and needs no change to the core.
- The web server passes requests on and keeps no ledger state. Anything it or the page computes from the answers is display, and is described as unverified.
- A change to the protocol goes into [scripts/smoke.requests](../scripts/smoke.requests) and [scripts/smoke.expected](../scripts/smoke.expected), a change to the routes into [scripts/web_smoke.py](../scripts/web_smoke.py), and both into [section 9](#9-using-the-core).

### Rules for contributions

- Changes come through a pull request; the `gate` check must be green.
- None of the forbidden constructs, not even temporarily on `main`.
- A change to `Spec.lean` is called out explicitly in the pull request, so that someone reads it.
- Unverified code is named as such, in the file itself and in this documentation.

## 11. Limits of the guarantee

### What is proved and what is not

What is proved is a statement about the Lean definition of the implementation. In terms of the guarantee levels from [CONCEPT.md](../CONCEPT.md), this is level S3. It is not proved that the compiled program behaves the same way: the compiler, the runtime and the parts of the hash map written in C belong to the trusted base.

`ledgerd` is not verified. Parsing the JSON requests, formatting the responses, splitting the journal file into tokens and all file I/O are ordinary code. The type of `Book` guarantees that this code cannot bring the ledger into an invalid state; it does not guarantee that a request is parsed as the caller meant it or that a balance is printed correctly. The request loop uses `repeat` from Lean's library, which is not shown to terminate, as befits a server.

The web server and the page are not verified either, and are not written in Lean. They cannot bring the ledger into an invalid state, because they reach it only through `ledgerd`. They can still be wrong in what they send and show: the page turns a typed amount into cents and cents into text, decides which line is a debit and which a credit, and offers the reverse button from its own reading of the journal. The gate does not look at this code beyond the smoke test.

Persistence is proved down to lines of decimal tokens. Not proved: joining and splitting those lines, writing and reading the file, and what happens if the program crashes in the middle of writing.

Also outside the proof are running time and memory use, behaviour when memory runs out, and everything built around the core, such as input and output.

### What the ledger core cannot do

- one currency, no account types, no upper limits
- no posting dates, periods or closings
- no opening or closing of accounts at run time
- no concurrency
- full reversal only; a reversal entry cannot itself be reversed

### What the application cannot do

- no login and no users; the web server is for one person on their own machine
- no text, date or document reference on an entry: the core stores postings only, and the page adds nothing of its own
- no editing of the chart of accounts in the page; it is the JSON file given at start
- one ledger per `ledgerd` process and per journal file
- no protection of the journal file against being replaced by a different valid one, and no backup
- no reports beyond balances and the journal

### Known peculiarities

- A reversal can fail at a floor if the money has already been moved on.
- If several reasons apply to a rejected request, only one is reported, and the specification does not fix which.
- Submitting a reverse transaction by hand as an ordinary transaction bypasses the reversal rules. The core cannot tell it apart from a legitimate counter-entry.
- The page shows amounts with two decimals and a thousands separator, and accepts both `.` and `,` as the decimal mark. `ledgerd` and the journal file know only whole cents.
- Changing the chart file between two starts can make an existing journal file fail to load, for example if an account it uses was removed or a floor was raised. `ledgerd` then refuses to start and names the reason.

## 12. Glossary

| Term | Meaning |
|---|---|
| Axiom audit | check of which axioms a theorem depends on; here via `#assert_axioms` |
| Book | a ledger state together with the proof that it is reachable; the only form in which programs around the core hold a ledger |
| Gate | the overall check that must pass before code reaches `main` |
| Journal file | the file in which `ledgerd` keeps the accepted requests, one line each; the ledger is rebuilt from it at start |
| Invariant | a statement that holds in every reachable state; in the proof, the link between state and journal |
| Kernel | the small part of Lean that checks proofs; it alone has to be believed |
| `ledgerd` | the program that runs the core as a process and speaks JSON over standard input and output |
| Loophole | a language construct by which something counts as proved without being checked by the kernel, such as `sorry` |
| Reachable | a state that arose from the empty ledger through admissible requests only |
| Replay | executing stored requests one after the other through the core; this is how a ledger is loaded |
| Smoke test | a short run of a built program against fixed inputs; shows that it works on those, proves nothing |
| Specification | the formal statement of what a correct program is |
| Standard axioms | `propext`, `Classical.choice`, `Quot.sound`; the basic assumptions customary in Lean |
| Trusted base | everything that has to be right for the guarantee to hold, without being checked itself |
