# tactic

`by cronch`, a Lean tactic you write where you would write `sorry`. It turns the goal in front of
it into a [Cronch](https://github.com/cronch-ai/protocol) goal on your machine, and closes it with
a node's answer, or a proof `grind`, `simp`, `omega` or `decide` finds on your machine, checked by
Lean's own kernel.

```lean
import Cronch

def double (n : Nat) : Nat := n + n

theorem double_even_split (n : Nat) : double n % 2 = 0 := by
  have h : n + n = 2 * n := by cronch
  show (n + n) % 2 = 0
  rw [h]
  exact Nat.mul_mod_right 2 n
```

With no answer:

```
warning: cronch: open goal bafyreidyyef4jyrsz4z6vup7fgtoknyukcxeyvq2jiym7jz4e4my25bo6q
https://cronch.org/goals/bafyreidyyef4jyrsz4z6vup7fgtoknyukcxeyvq2jiym7jz4e4my25bo6q
```

That CID is the goal a Cronch fill of the same file, with `sorry` there, makes: the protocol
translates each `sorry` into a goal, its type closed over the variables it uses, and the tactic
does the same before the file is ever filled. So any node can be asked about it by CID.

From a node that holds `theorem two_mul_step : ∀ n : Nat, n + n = 2 * n`, whose goal this is:

```
cronch: goal bafyreidyyef4jyrsz4z6vup7fgtoknyukcxeyvq2jiym7jz4e4my25bo6q closed by bafyreihjjxno2tyz7kcgxmnrjfbsdqfxnlex6hestydq7eg4azfz3yy5l4, checked by Lean's kernel
```

```mermaid
flowchart LR
  G["goal at by cronch"] --> C["goal CID"]
  C --> A{".cronch/answers/CID?"}
  A -- "no, in the editor" --> N["ask the node: solve, fetch"] --> A
  A -- yes --> K["cronch-compose, then Lean's kernel, in this file"] --> D["goal closed"]
  A -- "no" --> Q{"grind, simp, omega, decide"}
  Q -- "a proof" --> S["keep it as the answer"] --> A
  Q -- "none" --> O["open goal + link, as sorry"]
```

- **Asking** happens in the editor only (or with `set_option cronch.pull true`): the `cronch`
  helper (`helper/`) sends the node `solve` of the goal, unsigned, which a node answers from its
  store alone, then answers the lemmas that answer cites the same way, and fetches every object
  your machine lacks. It writes them to `.cronch/answers/<goal>/`. `set_option cronch.ask false`
  keeps the goal from ever leaving your machine.
- **Quick tactics** run when there is still no answer: `grind`, then `simp`, `omega` and
  `decide`, each under `set_option cronch.heartbeats` (20000, in thousands like `maxHeartbeats`),
  on the goal itself, `∀` the variables it uses: they see no hypothesis the goal doesn't state, so
  their proof is an answer to the goal. It is kept in `.cronch/answers/<goal>/` like a node's
  answer, and checked the same way. `set_option cronch.quick false` turns them off.
- **Building** never asks: it reads `.cronch/answers/`, which you commit, like
  `lake-manifest.json`. So a build is offline and the same every time, and doesn't need the helper.
- **Checking** happens on every build: the protocol's `cronch-compose` turns each answer into Lean
  declarations, which are added to the file's environment, so Lean's kernel checks each. An
  answer that adds an axiom is refused, and one the kernel rejects (a changed byte, another goal's
  answer) fails the build. The node is never trusted.

A constant the answer uses is the file's own where the translation names it and its type is the
file's constant's type, renamed. The others go under `<declaration>.cronch.<CID>`: translation
keeps no names, so `HAdd` and `HMul`, which differ only by names, have one CID, and an answer
can't say which it means. So does `LT.lt`, whose type names `LT`, one CID with `LE`. The kernel
decides that the answer's statement is the goal, by unfolding both.

### Putting an open goal to others

An open goal offers two code actions, `cronch bounty 10` and `cronch task 1 600`. Either one
changes only the text; nothing is sent until the line ends in `post`, which the next code action
adds:

```lean
theorem by_bounty (n : Nat) : double n = 2 * n := by cronch bounty 10 post
theorem by_task (n : Nat) : n + n = 2 * n := by cronch task 1 600 post
```

```
cronch: posted a bounty of 10000000 budget/v1:iso4217_usd_e6 for bafyrei...: bounty <log> <entry> budget/v1:iso4217_usd_e6 10000000
cronch: started a private task limited to 1000000 budget/v1:iso4217_usd_e6 and 600 s for bafyrei...: task <job id> ...
```

- **A bounty** is public: a `solve` of the goal, signed with your key, carrying an `exchange/v1`
  offer of 10 dollars, posted on the bounty log the node's descriptor lists, with the node as
  holder. Its answers must pass every checker in `set_option cronch.checkers` (their programs'
  CIDs, separated by spaces); there is no default, since the checkers are yours to choose.
- **A private task** is a `solve` of the goal, signed with your key, which the node runs as a job
  (`jobs/v1`) offered to no one else, limited to 1 dollar (`budget/v1`, the unit required, so a
  node that doesn't count dollars refuses it) and 600 seconds (`deadline/v1`). Its goal isn't
  listed, but its answer, once stored, is a public record like any other. Each later run in the
  editor polls the job, and its answer lands in `.cronch/answers/<goal>/` and is checked as every
  answer is.
- **Once per goal**: what was sent is kept in `.cronch/requests/<goal>`. Commit it with
  `.cronch/answers/`, so no one sends it again. A build never sends anything.
- Amounts count `set_option cronch.unit`, `budget/v1:iso4217_usd_e6` by default: `10` is 10
  dollars, `2.5` two and a half. The key is `$HOME/.cronch/key` (or `cronch.key`); the helper makes
  one there, readable only by you, if there is none.

Quick tactics on a node follow the design in cronch-ai/platform `docs/2026-12-23-by-cronch.md`.

## Use

In your `lakefile.toml`:

```toml
[[require]]
name = "cronch"
git = "https://github.com/cronch-ai/tactic"
rev = "v0.4.0"
```

The tactic runs two release assets of cronch-ai/protocol, at the version `protocol-release` pins:
`cronch-lean4-translate` and `cronch-compose`. Put them on `PATH`, or name them with `set_option
cronch.translate` and `cronch.compose`. `scripts/protocol.sh` downloads and checks them. To ask a
node, the editor also needs the helper: `cargo install --path helper` (or `cronch.helper`).

## Test

```sh
lake build && cargo build --release --manifest-path helper/Cargo.toml && python3 scripts/test.py
```

For each file in `tests/`, the CIDs the tactic prints must equal the holes that leanexport plus
the protocol's translator make from the same file with `sorry` for `cronch`. Then the protocol's
reference node (`tests/node.mjs`, needs Node.js) holds `tests/store/TwoMulStep.lean`, and the
tactic must close `tests/Holes.lean`'s goal with its answer, asked and then offline, and fail on a
changed answer; it must post a bounty and start a task once each, from `tests/Request.lean`, and
close the task's goal with the node's answer on the next run; and `grind` must close `tests/Quick.lean`'s goal with no node, with the same
construction the protocol's translator makes from that proof written by hand (the checks are
listed at the top of `scripts/test.py`).
