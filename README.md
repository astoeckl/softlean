# SoftLean

Formal verification of software, modelled on Lean and Mathlib, as a basis of trust for AI-generated code.

The idea: an AI may be as unreliable as it likes, as long as a small, trustworthy kernel checks that its program satisfies the specification. The human then no longer reads the code, only the specification.

The full concept, with a comparison of languages, the architecture and the risks, is in [CONCEPT.md](CONCEPT.md). How the prototype is built, what it proves and how to use and extend it is described in the [documentation](docs/DOCUMENTATION.md).

**Status:** early prototype. There is one verified building block, a ledger core, and a small bookkeeping application around it that runs in the browser. There is no library yet.

## What exists so far: a verified ledger core

A minimal core for double-entry bookkeeping in Lean 4, split up by trust:

| File | Role | Does a human have to read it? |
|---|---|---|
| [Spec.lean](SoftLean/Ledger/Spec.lean) | Specification: what a correct ledger core is | **yes** |
| [Theory.lean](SoftLean/Ledger/Theory.lean) | Consequences that hold for every correct implementation | only the statements |
| [Impl.lean](SoftLean/Ledger/Impl.lean) | Implementation with balances in a hash map | no |
| [Proof.lean](SoftLean/Ledger/Proof.lean) | Proof that the implementation satisfies the specification | no |
| [Store.lean](SoftLean/Ledger/Store.lean) | Storage format, saving and loading, with their theorems | only the statements |
| [Book.lean](SoftLean/Ledger/Book.lean) | Interface for programs around the core: a ledger that carries its proof of validity | only the statements |
| [Gate.lean](SoftLean/Ledger/Gate.lean) | Axiom audit and executable examples | no |
| [Server.lean](Server.lean) | `ledgerd`: the core as a process with a JSON protocol and a journal file | not verified |
| [web/](web) | Web page for posting, reversing and viewing, served by a small Python program that talks to `ledgerd` | not verified |

The chart of accounts defines which accounts exist and which floor their balance has (no overdraft, overdraft up to a limit, or unlimited). The core accepts two kinds of requests:

- **Transaction:** admissible if it is balanced (debit = credit), only names accounts from the chart, and all floors hold afterwards.
- **Reversal of a journal entry:** admissible if the entry exists, is not itself a reversal, has not been reversed yet, and its reverse transaction is admissible.

The specification requires:

1. Every admissible request is accepted.
2. Every inadmissible request is rejected.
3. A rejection comes with a reason, and the reason reported truly applies.
4. The balance returned is always exactly the balance according to the journal.
5. The size returned is always the length of the journal.
6. Reading a journal entry returns exactly that entry.

From this it follows, proved for every correct implementation and every chart of accounts:

- **Conservation:** In every reachable state, the balances of all accounts sum to 0.
- **Floors hold:** In no reachable state is an account below its floor.
- **Accounts not involved:** A transaction changes no account that does not occur in it.
- **Reversal only once:** Every journal entry has at most one reversal entry.
- **Reversal bound to the original:** Every reversal entry refers to an earlier entry that is not itself a reversal, and contains exactly the reverse of its transaction.
- **Reversal cancels:** Afterwards all balances are as if neither entry had ever existed, no matter what was posted in between.
- **Reasons are sound and complete:** A request to which a reason applies is never admissible, and every inadmissible request has a reason that applies.

A ledger can be saved as the list of its requests and loaded by replaying them through the core. For this it is proved:

- **Recovery:** Loading what was saved leads to a state with the same journal, so every balance and every entry reads the same as before.
- **Whatever loads is valid:** If loading succeeds, the resulting state is reachable. A damaged or manipulated stored ledger cannot produce a state that breaks the rules.

The implementation checks floors only for the accounts a transaction touches, and remembers reversed entries in a hash set. The proof shows that both are equivalent to the specification, which checks all accounts and searches the whole journal.

## Building and checking

You need [elan](https://github.com/leanprover/elan); the matching Lean version is picked automatically from `lean-toolchain`. The web page and its test need Python 3, without any packages.

```bash
./scripts/gate.sh
```

The gate fails if

- the source contains a construct that bypasses the kernel (`sorry`, `native_decide`, `unsafe`, `implemented_by`, custom axioms and others),
- a proof does not go through or a warning occurs,
- a checked theorem depends on anything other than Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
- `ledgerd` or the web server does not answer a fixed sequence of requests as expected.

The demo program posts transactions against an example chart of accounts, rejects inadmissible ones with their reason, reverses one, refuses the second reversal attempt, lists the journal, and saves and reloads the ledger:

```bash
lake exe demo
```

## Running the core as a process

`ledgerd` reads one JSON request per line from standard input and answers with one JSON line each. Accepted requests are appended to a journal file, which is loaded again at the next start.

```bash
lake exe ledgerd examples/chart.json journal.txt
```

```text
{"op":"post","postings":[{"account":1,"amount":100000},{"account":2,"amount":-100000}]}
{"op":"reverse","entry":0}
{"op":"balances"}
{"op":"journal"}
```

The process itself is not verified. What the type checker enforces is that it holds the ledger only as a `Book`, which can only come from loading and posting through the verified core. The protocol is described in the [documentation](docs/DOCUMENTATION.md#as-a-process-ledgerd).

## The web page

A small web server starts `ledgerd` and serves one page for posting transactions, reversing entries and viewing balances and the journal. It needs Python 3 and nothing else.

```bash
lake build
```

```bash
python3 web/server.py --journal journal.txt
```

Then open http://localhost:8080. The server and the page are not verified and decide nothing: every request goes to `ledgerd`, and a rejection is shown with the reason the core gave. The server has no login and listens on this machine only. Details are in the [documentation](docs/DOCUMENTATION.md#in-the-browser-the-web-page).

## What the guarantee does not cover

- The proof is about the Lean definition, not the compiled binary. The compiler, the runtime and the C implementation of the hash map are part of the trusted base.
- A proof is only as good as the specification. If it is wrong or too weak, the proof does not help.
- The ledger core is deliberately small: one currency, no account types, no upper limits, no posting dates or periods, no concurrency.
- `ledgerd` is not verified: parsing JSON, formatting responses and file I/O can be wrong. It cannot bring the ledger into an invalid state, but it can, for example, display a correct balance wrongly.
- The web server and the page are not verified either. The page converts typed amounts into cents and cents back into text; an error there would send or show a different amount than intended, though still only one the core accepts.
- Persistence is proved down to lines of decimal tokens. Joining them into a file, writing it and reading it back is not covered, and neither is a crash in the middle of writing.
- The chart of accounts is fixed; accounts cannot be opened or closed at run time.
- A reversal can fail at a floor if the money has already been moved on.
- There is only the full reversal. A reversal entry cannot itself be reversed; to undo it, post a new transaction.
- If several reasons apply to a rejected request, the specification does not fix which one is reported.
- Submitting a reverse transaction by hand as an ordinary transaction bypasses the reversal rules. The core does not detect this, because such a transaction can be legitimate.

## Contributing

`main` is protected: changes go through a pull request, and the `gate` check must be green.

A pre-push hook runs the gate locally. Enable it once per clone:

```bash
git config core.hooksPath .githooks
```

## License

Apache License 2.0, see [LICENSE](LICENSE). Copyright 2026 Andreas Stöckl.
