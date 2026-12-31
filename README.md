# tactic

`by cronch`, a Lean tactic you write where you would write `sorry`. It turns the goal in front of
it into a [Cronch](https://github.com/cronch-ai/protocol) goal on your machine, and closes it with
a node's answer, or a proof `grind`, `simp`, `omega`, `decide` or `rfl` finds on your machine, checked by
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
warning: cronch: open goal bafyreidepqrhfy4cm7jjxffgm7kwarni75z72uz3bkfu6xxpj5m3z2lj54
https://cronch.org/goals/bafyreidepqrhfy4cm7jjxffgm7kwarni75z72uz3bkfu6xxpj5m3z2lj54
```

That CID is the goal a Cronch fill of the same file, with `sorry` there, makes: the protocol
translates each `sorry` into a goal, its type closed over the variables it uses, and the tactic
does the same before the file is ever filled. So any node can be asked about it by CID.

From a node that holds `theorem two_mul_step : ∀ n : Nat, n + n = 2 * n`, whose goal this is:

```
cronch: goal bafyreidepqrhfy4cm7jjxffgm7kwarni75z72uz3bkfu6xxpj5m3z2lj54 closed by bafyreibufzggnzldh3gvmddb4dzlidj2qvdyfgeqz3uqqs2aqmnowb4xtq, checked by Lean's kernel
```

```mermaid
flowchart LR
  G["goal at by cronch"] --> C["goal CID"]
  C --> A{".cronch/answers/CID?"}
  A -- "no, in the editor" --> N["ask the node: solve, fetch"] --> A
  A -- yes --> K["cronch-compose, then Lean's kernel, in this file"] --> D["goal closed"]
  A -- "no" --> Q{"grind, simp, omega, decide, rfl"}
  Q -- "a proof" --> S["keep it as the answer"] --> A
  Q -- "none" --> O["open goal + link, as sorry"]
```

- **Asking** happens in the editor only (or with `set_option cronch.pull true`): the `cronch`
  helper (`helper/`) sends the node `solve` of the goal, signed with your login's key (below). The `solve` carries what the goal links that the node's languages don't reach,
  such as a definition of your file, so the node can read the goal and give it a page. If the
  node answers `missing`, it sends the `solve` once more with the objects listed and everything
  they reach. An answer comes with the objects it links, and any your machine still lacks are
  fetched one by one. A lemma the answer cites is your file's own if one of its theorems, imports
  included, has the same statement and doesn't rest on `sorry`; the node is asked only for the
  others. All of it is written to `.cronch/answers/<goal>/`. If the node has no answer, the open
  goal's warning gives its reason, and if the answer cites a lemma that neither your file nor the
  node proves, that lemma's statement. `set_option cronch.ask false` keeps the goal from
  ever leaving your machine.
- **Quick tactics** run when there is still no answer: `grind`, then `simp`, `omega`,
  `decide` and `rfl`, each under `set_option cronch.heartbeats` (20000, in thousands like `maxHeartbeats`),
  on the goal itself, `∀` every hypothesis in scope (as `revert` would leave it): they see no
  hypothesis the goal doesn't state, so their proof is an answer to the goal. It is kept in
  `.cronch/answers/<goal>/` like a node's answer, and checked the same way. `set_option
  cronch.quick false` turns them off.
- **Naming** a goal exports and translates everything it uses, which takes seconds on Mathlib.
  `set_option cronch.name false` names a goal only to look it up (in the editor, with
  `cronch.pull`, or when `.cronch/answers/` exists): otherwise an open goal is reported without
  its CID, and a quick tactic's proof closes the goal as found, not kept. For agents, whose
  builds run often and offline. With no `cronch-lean4-translate` installed, no goal is named.
- **Building** never asks: it reads `.cronch/answers/`, which you commit, like
  `lake-manifest.json`. So a build is offline and the same every time, and doesn't need the helper.
- **Checking** happens on every build: the protocol's `cronch-compose` turns each answer into Lean
  declarations, which are added to the file's environment, so Lean's kernel checks each. An
  answer that adds an axiom is refused, and one the kernel rejects (a changed byte, another goal's
  answer) fails the build. One a node has just sent is dropped instead, and the goal stays open
  with a warning. The node is never trusted.
- **Remembering**: naming a goal and composing its answer take seconds on Mathlib, so a build keeps
  the declarations of each proof it checked in `.lake/cronch/`. While the statement, the definitions
  it uses, the imports, the translator and the answer are the same, the next build only has the
  kernel check those again. Nothing there is trusted, and deleting it is safe. `set_option
  cronch.cache ""` turns it off.
- **Programs**: a goal can be a type of data, such as `{ f : Nat → Nat // ∀ n, f n * f n ≤ n ∧ n <
  (f n + 1) * (f n + 1) }`, written `def isqrt : ... := by cronch`. Its answer is a program with
  its proof, checked the same way, and compiled, so `#eval isqrt.val 99` runs it (`tests/data/`).
  A new recursive function arrives in kernel form, as `List.brecOn`, which Lean's compiler doesn't
  compile; the recursors it uses are given code first, as Mathlib's `compile_inductive%` does
  (`Cronch/Compile.lean`), so it runs too. The kernel never reads that code.

A constant the answer uses is the file's own where the translation names it and its type is the
file's constant's type, renamed. The others go under `<declaration>.cronch.<CID>`. Translation
keeps the names of structures, so `HAdd` and `HMul` are two objects, but not those of definitions:
Mathlib's `WithBot` and `WithTop` are both `Option`, and have one CID. Either name does for it, since
the kernel unfolds both. The kernel decides that the answer's statement is the goal, the same way.

Bounties, private tasks and quick tactics on a node follow the design in cronch-ai/platform
`docs/2026-12-23-by-cronch.md`.

## Use

In your `lakefile.toml`:

```toml
[[require]]
name = "cronch"
git = "https://github.com/cronch-ai/tactic"
rev = "v0.15.0"
```

If the project already has a `lake-manifest.json`, run `lake update cronch` too, now and whenever you
change `rev`. Without it, `lake build` stops because `cronch` isn't in the manifest, or keeps the
version it had.

That is all. The first `lake build` downloads, into the package's `.lake/`, the tools the tactic
runs: the protocol's `cronch-lean4-translate` and `cronch-compose`, each checked against the SHA-256
`protocol-release` pins, and this release's `cronch` helper, which asks the node from the editor.
They are built for x86-64 Linux only. Elsewhere, or offline, `cronch` can't name a goal, so it acts
as with `cronch.name` off, and `lake build` prints:

```
cronch: goal closed by `grind`, not named (`cronch-lean4-translate` is not installed)
```

A tool on `PATH` or named with `set_option cronch.translate`, `cronch.compose` or `cronch.helper`
is used where the download is missing; the option wins over both.

Answers in `.cronch/answers/` are a build input too: adding, changing or removing one rebuilds every
file that imports `Cronch` on the next `lake build`, and a build with no change replays. If you set
`cronch.answers` to another folder, Lake doesn't see it.

The tactic has its own version. Each release has a `release.json` asset that says which protocol
release it speaks, the one `protocol-release` pins, with each protocol asset's SHA-256:

```sh
curl -fsSL https://github.com/cronch-ai/tactic/releases/latest/download/release.json | jq -r .protocol.version
```

Its notes open with the same version, and its `cronch-<version>-x86_64-linux` asset is the
helper the lakefile downloads. `scripts/protocol.sh` downloads and checks the protocol's tools by
hand.

### Log in

cronch.org's node answers only signed-in users. Log in once per machine:

```sh
lake script run cronch/login
```

in your project: it runs the helper the lakefile downloaded (`cronch login`, with the helper on
`PATH`, does the same).

It asks for an API key: make one at https://cronch.org/app and paste it. The helper makes a
signing key on your machine, registers its public half to your account, and keeps the secret half
in `%APPDATA%\cronch\key` on Windows, or `~/.config/cronch/key` (mode 600) elsewhere, outside any
project so it can't be committed. `CRONCH_KEY` names another file. The API key is used once and
not kept. From then on the helper signs every call; your Lean files and lakefile don't change.
Search the node pays for is capped per account at $1 a day.

An agent signed in to cronch.org's MCP server (https://mcp.cronch.org/mcp) logs in without an API
key: `lake script run cronch/key` (or `cronch key`) makes the same signing key, unless there is
one, and prints its public half, which the agent registers to its account with the MCP tool
`register_key`.

## Test

```sh
lake build && cargo build --release --manifest-path helper/Cargo.toml && python3 scripts/test.py
```

For each file in `tests/`, the CIDs the tactic prints must equal the holes that leanexport plus
the protocol's translator make from the same file with `sorry` for `cronch`. Then the protocol's
reference node (`tests/node.mjs`, needs Node.js) holds `tests/store/TwoMulStep.lean`, and the
tactic must close `tests/Holes.lean`'s goal with its answer, asked and then offline, and fail on a
changed answer; and `grind` must close `tests/Quick.lean`'s goal with no node, with the same
construction the protocol's translator makes from that proof written by hand (the checks are
listed at the top of `scripts/test.py`).

Once a release is published, `python3 scripts/installed.py v<version>` installs it as a user does,
with only the `[[require]]` above at that tag, and checks that the build downloads the tools and
names the example's goal, and that `lake script run cronch/login` runs the downloaded helper. The
release workflow runs it on every new release.
