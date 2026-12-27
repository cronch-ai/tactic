# Contributing

The rules for every change to this repository, by people and agents alike.

## What this is

Ergonomics for Lean users of Cronch: a tactic and the little it needs around it. The protocol
(cronch-ai/protocol) is the source of truth. This package conforms to it and depends on it only
through what it publishes: its spec and its release assets, at the version `protocol-release`
pins. Nothing here is protocol: a rule this package needs and the spec doesn't state goes in a
protocol PR first. Anyone may fork it.

## Commit Messages

All commits must be a single line following [Conventional Commits](https://www.conventionalcommits.org/), as concise as possible. Examples:

- `feat: implement Foo`
- `fix(feature): undo mistake`

## Pull Requests: "convince me that this is correct"

Every PR has to convince its reader that it is correct, and prose doesn't. Show it instead.

- **Show the output.** A change to what the tactic does comes with a file in `tests/` and what the
  tactic prints for it. `scripts/test.py` checks it against the protocol's own translator.
- **Agree with the protocol by test, not by argument.** Where the tactic computes something the
  protocol also computes (a goal's CID), the test computes it both ways and compares.
- **Cut** jargon the reader has to look up, hedging ("should", "probably", "in most cases"),
  restating the diff, background the reader already has, and every paragraph an example could
  replace.

Before you open a PR, check:

1. Can the reader see the change in one test file and its output, in under a minute?
2. Does each claim in the body point at a test, a line, or the spec?
3. Is there a paragraph you could delete without losing anything the tests already show? Delete it.

Pull requests merge by rebase-merge, always: each commit lands on `main` as it is, with no merge
commit. So a branch holds no merge commits either. To catch up with `main`, rebase onto it
(`git rebase origin/main`, or `git rebase --onto origin/main <old base>` for a branch stacked on one
that merged) and push with `--force-with-lease`. Never merge `main` into a branch: GitHub then
refuses to rebase-merge it.

## Expand or contract

A fix restores what the protocol or the design already says. Every other change does one of two
things, and a PR does only one:

- **Expand**: the tactic does something it didn't. The design (cronch-ai/platform
  `docs/2026-12-23-by-cronch.md`, or a `docs/` PR here) settles it first.
- **Contract**: the same behaviour with less code. Every test keeps its output.

Each kind of PR has its own template in `.github/PULL_REQUEST_TEMPLATE/`.

| Kind | Title | It shows | It doesn't |
| --- | --- | --- | --- |
| Design doc | `docs: ...` | the example worked by hand, the decisions made, each open question with a recommendation | change code |
| Feature | `feat: ...` | the design step it builds, the test file and its output | redesign |
| Refactor | `refactor: ...` | what it moves onto, every test's output unchanged | change behaviour |
| Fix | `fix: ...` | the smallest file that fails on `main`, the root cause in one line, the same file passing | refactor |

## Releases

A release is a Git tag, `v` and `lakefile.toml`'s version, made by `.github/workflows/release.yml`
when a merge to `main` carries a version not yet tagged. Users pin it with `rev`. Bump the version
in the PR that changes the package; `scripts/check_release.py` fails a change to a released
version. Bumping `protocol-release` changes the translator, so it is a release of its own.

## Terms

Use the protocol's terms: node, goal, construction, hole, CID. Of two names, take the one that
says more plainly what the thing is or does.

## Comments

Code is obvious and declarative: its names, types and structure say what it does. A comment is
written only when the code cannot say it itself: a reason the reader could not guess, a fact from
outside the code with a durable link, or a limit of a tool. References point at stable names,
never at section numbers of the spec, which change as the spec does.
