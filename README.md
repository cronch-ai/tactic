# tactic

`by cronch`, a Lean tactic you write where you would write `sorry`. It turns the goal in front of
it into a [Cronch](https://github.com/cronch-ai/protocol) goal on your machine and links its page.

```lean
import Cronch

def double (n : Nat) : Nat := n + n

theorem double_even_split (n : Nat) : double n % 2 = 0 := by
  have h : n + n = 2 * n := by cronch
  show (n + n) % 2 = 0
  rw [h]
  exact Nat.mul_mod_right 2 n
```

```
warning: cronch: open goal bafyreidyyef4jyrsz4z6vup7fgtoknyukcxeyvq2jiym7jz4e4my25bo6q
https://cronch.org/goals/bafyreidyyef4jyrsz4z6vup7fgtoknyukcxeyvq2jiym7jz4e4my25bo6q
```

That CID is the goal a Cronch fill of the same file, with `sorry` there, makes: the protocol
translates each `sorry` into a goal, its type closed over the variables it uses, and the tactic
does the same before the file is ever filled. So any node can be asked about it by CID.

```mermaid
flowchart LR
  G["goal at by cronch"] --> S["∀ used variables, type"]
  S --> E["lean4export lines"]
  E --> T["cronch-lean4-translate (protocol release)"]
  T --> C["goal CID + cronch.org/goals/CID"]
```

Today the tactic only names the goal and leaves it open, as `sorry` does; nothing leaves your
machine. Looking the goal up, local quick tactics, bounties and private tasks follow the design in
cronch-ai/platform `docs/2026-12-23-by-cronch.md`.

## Use

In your `lakefile.toml`:

```toml
[[require]]
name = "cronch"
git = "https://github.com/cronch-ai/tactic"
rev = "v0.1.0"
```

The tactic runs the protocol's `cronch-lean4-translate` (a release asset of cronch-ai/protocol, at
the version `protocol-release` pins): put it on `PATH`, or set `set_option cronch.translate
"/path/to/cronch-lean4-translate"`. `scripts/translator.sh` downloads and checks it.

## Test

```sh
lake build && python3 scripts/test.py
```

For each file in `tests/`, the CIDs the tactic prints must equal the holes that leanexport plus
the protocol's translator make from the same file with `sorry` for `cronch`.
