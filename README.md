# tactic

`by cronch`, a Lean tactic you write where you would write `sorry`. It turns the goal in front of
it into a [Cronch](https://github.com/cronch-ai/protocol) goal on your machine, and closes it with
a node's answer, checked by Lean's own kernel, if there is one.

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
  A -- "no" --> O["open goal + link, as sorry"]
```

- **Asking** happens in the editor only (or with `set_option cronch.pull true`): the `cronch`
  helper (`helper/`) sends the node `solve` of the goal, unsigned, which a node answers from its
  store alone, then answers the lemmas that answer cites the same way, and fetches every object
  your machine lacks. It writes them to `.cronch/answers/<goal>/`. `set_option cronch.ask false`
  keeps the goal from ever leaving your machine.
- **Building** never asks: it reads `.cronch/answers/`, which you commit, like
  `lake-manifest.json`. So a build is offline and the same every time, and doesn't need the helper.
- **Checking** happens on every build: the protocol's `cronch-compose` turns each answer into Lean
  declarations, which are added to the file's environment, so Lean's kernel checks each. An
  answer that adds an axiom is refused, and one the kernel rejects (a changed byte, another goal's
  answer) fails the build. The node is never trusted.

Constants the answer uses go under `<declaration>.cronch.<CID>`: translation keeps no names, so
`HAdd` and `HMul`, which differ only by names, have one CID, and an answer can't say which it
means. The kernel decides that the answer's statement is the goal, by unfolding both.

Local quick tactics, bounties and private tasks follow the design in cronch-ai/platform
`docs/2026-12-23-by-cronch.md`.

## Use

In your `lakefile.toml`:

```toml
[[require]]
name = "cronch"
git = "https://github.com/cronch-ai/tactic"
rev = "v0.2.0"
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
changed answer (the checks are listed at the top of `scripts/test.py`).
