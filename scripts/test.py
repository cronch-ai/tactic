"""Checks `by cronch`, in two parts.

Goals: for each tests/*.lean, the CIDs the tactic prints are the holes that translating the same
file, with `sorry` for each `cronch`, makes. A line `-- expect: <cid>` names a CID it must print.

Answers: the protocol's reference node (tests/node.mjs) holds tests/store/TwoMulStep.lean, and
tests/Holes.lean's goal is `two_mul_step`'s. Asked, the tactic closes the goal with
`two_mul_step`'s construction; then, with the node gone, it closes it again from the answer it
kept; asked about tests/Binders.lean's goals, it closes those the node holds (`k * 1 = k` is
`Nat.mul_one`'s goal, which `two_mul_step` uses) and leaves the others open; another goal's answer, or an
answer with one byte changed, fails the build; and the build of a file whose proof uses
the answer rests on no axiom the same proof with `sorry` filled in by hand doesn't.

Quick tactics: with no node and no answer, `grind` closes tests/Quick.lean's first goal; the
answer it keeps is the construction that translating the same proof, written by hand as a
theorem of the goal, makes; a build with quick tactics off closes the goal with that answer; and
the goal no tactic proves stays open.

Requests: the reference node answers `two_mul_step`'s goal only to a signed `solve`, as a task.
Asked in tests/Request.lean, the tactic posts the bounty once (the log gains one entry over two
runs), as an offer of 10 dollars in millionths; starts the task once, and closes its goal on the
next run with `two_mul_step`'s construction, then offline; makes the key, readable only by its
owner; and sends nothing for a request with no `post`, offering `... post` instead.

python3 scripts/test.py  (after `lake build` and `cargo build --release` in helper/; it takes
`leanexport` from the toolchain and the protocol's tools from scripts/protocol.sh)
"""

import json, os, pathlib, re, shutil, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(root / "scripts"))
from builtins_list import BUILTINS  # noqa: E402

prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True, cwd=root)
protocol = pathlib.Path(subprocess.run([root / "scripts/protocol.sh"], capture_output=True, text=True,
                                        check=True).stdout.strip())
os.environ["PATH"] = os.pathsep.join(
    [str(protocol), str(root / "helper/target/release"), str(pathlib.Path(prefix.stdout.strip()) / "bin"),
     os.environ["PATH"]])

OPEN = re.compile(r"cronch: open goal (bafy[a-z2-7]+)")


def run(cmd, **kw):
    out = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if out.returncode != 0:
        sys.exit(f"{cmd[0]} failed:\n{out.stdout}\n{out.stderr}")
    return out.stdout


CLOSED = re.compile(r"cronch: goal (bafy[a-z2-7]+) closed by (bafy[a-z2-7]+)")


def tactic(path, *options):
    """What `by cronch` prints for the file, with `-D` options, and whether it elaborated."""
    out = subprocess.run(["lake", "env", "lean", *(f"-Dweak.{o}" for o in options), str(path)],
                         capture_output=True, text=True, cwd=root)
    return out.stdout, out.returncode == 0


def tactic_cids(path):
    """The CIDs `by cronch` prints for the file, in order, with no answers and no quick tactics."""
    with tempfile.TemporaryDirectory() as t:
        return OPEN.findall(tactic(path, "cronch.quick=false", f"cronch.answers={t}")[0])


def is_goal(obj: bytes) -> bool:
    """A goal object: its CBOR map's first key is "spec" (`\\xa?dspec`); a construction's is
    "term"."""
    return obj[1:6] == b"dspec"


def translate(path, names, t):
    """The translator's summary of the file's theorems `names`, with `sorry` for `cronch`, and the
    objects, in `t/out`."""
    text = path.read_text().replace("import Cronch\n", "")
    text = re.sub(r"^set_option cronch\..*\n", "", text, flags=re.M)
    text = re.sub(r"\bcronch\b(?: (?:bounty|task)(?: [\d.]+)+(?: post)?)?", "sorry", text)
    (t / "Test.lean").write_text(text)
    run(["lean", "-o", "Test.olean", "Test.lean"], cwd=t)
    lib = pathlib.Path(run(["lean", "--print-libdir"]).strip())
    export = run(["leanexport", "Test", "--", *BUILTINS, *names], cwd=t,
                 env={"LEAN_PATH": f".:{lib}", "PATH": os.environ["PATH"]})
    (t / "test.ndjson").write_text(export)
    return json.loads(run(["cronch-lean4-translate", "test.ndjson", "out"], cwd=t))


def fill_holes(path):
    """The set of holes that translating the file, with `sorry` for `cronch`, makes: each goal a
    theorem's construction links that is not another declaration's goal."""
    names = re.findall(r"^theorem ([^\s{]+?)(?:\.\{[^}]*\})?\s", path.read_text(), re.M)
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        summary = translate(path, names, t)
        holes = set()
        for n in names:
            _, c, g = summary["refs"][n]
            # Goals of other declarations it cites aren't holes; its own goal is, when its value
            # is `sorry` alone.
            others = {r[2] for m, r in summary["refs"].items() if r[0] == "value" and r[2] != g}
            for link in summary["objects"][c]:
                if link not in others and is_goal((t / "out" / link).read_bytes()):
                    holes.add(link)
        return holes


def store(t):
    """The test node's store, tests/store/TwoMulStep.lean, translated into `t/store`; its summary."""
    (t / "store").mkdir()
    summary = translate(root / "tests/store/TwoMulStep.lean", ["two_mul_step"], t / "store")
    (t / "summary.json").write_text(json.dumps(summary))
    return summary


def start_node(t, *args):
    """The reference node, serving the store in `t`, and its URL."""
    node_dir = protocol / "node"
    if not (node_dir / "node_modules/cronch-protocol").exists():
        run(["npm", "install", "--silent", "--prefix", str(node_dir), str(protocol / "cronch-protocol.tgz")])
    shutil.copy(root / "tests/node.mjs", node_dir / "node.mjs")
    node = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "store/out"), str(t / "summary.json"),
                             *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    return node, node.stdout.readline().strip()


def answers():
    """The answers part; each check is a (name, passed, detail)."""
    holes = root / "tests/Holes.lean"
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        summary = store(t)
        _, construction, goal = summary["refs"]["two_mul_step"]
        node, url = start_node(t)
        kept = t / "answers"
        out, _ = tactic(holes, "cronch.pull=true", f"cronch.node={url}", f"cronch.answers={kept}")
        yield "asked", CLOSED.findall(out) == [(goal, construction)], out
        binders = root / "tests/Binders.lean"
        out, _ = tactic(binders, "cronch.pull=true", "cronch.quick=false", f"cronch.node={url}",
                        f"cronch.answers={t / 'binders'}")
        held = {r[2]: r[1] for r in summary["refs"].values() if r[0] == "value"}
        closed, opened = CLOSED.findall(out), OPEN.findall(out)
        yield "goals the node holds, and doesn't", (
            all(held.get(g) == c for g, c in closed) and not any(g in held for g in opened)
            and set(opened) | {g for g, _ in closed} == set(tactic_cids(binders))
        ), f"closed {closed}\n  open {opened}"
        node.stdin.close()
        node.wait()
        out, _ = tactic(holes, f"cronch.answers={kept}")
        yield "offline", CLOSED.findall(out) == [(goal, construction)], out
        proof = (t / "Proof.lean")
        proof.write_text(holes.read_text() + "\n#print axioms double_even_split\n")
        by_hand = (t / "ByHand.lean")
        by_hand.write_text(holes.read_text().replace("by cronch", "(Nat.two_mul n).symm") +
                           "\n#print axioms double_even_split\n")
        axioms = re.compile(r"depends on axioms: (.*)")
        got, want = axioms.findall(tactic(proof, f"cronch.answers={kept}")[0]), axioms.findall(tactic(by_hand)[0])
        yield "axioms", got == want and got != [], f"cronch: {got}, by hand: {want}"
        # Another goal's construction, given as this goal's answer.
        other = t / "other"
        shutil.copytree(kept, other)
        pairs = (other / goal / "pairs").read_text().splitlines()
        pairs[-1] = f"{pairs[-2].split()[0]} {goal}"
        (other / goal / "pairs").write_text("\n".join(pairs) + "\n")
        out, ok = tactic(holes, f"cronch.answers={other}")
        yield "another goal's answer", not ok and not CLOSED.findall(out), out
        changed = next(p for p in sorted((kept / goal).iterdir()) if p.name != "pairs")
        data = bytearray(changed.read_bytes())
        data[-1] ^= 1
        changed.write_bytes(bytes(data))
        out, ok = tactic(holes, f"cronch.answers={kept}")
        yield "changed", not ok and not CLOSED.findall(out), out


QUICK_BY_HAND = """theorem by_hand : ∀ (xs : List Nat), (xs ++ []).length = xs.length := by
  intros; grind
"""


def quick():
    """The quick tactics part; each check is a (name, passed, detail)."""
    path = root / "tests/Quick.lean"
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        kept = t / "answers"
        out, _ = tactic(path, f"cronch.answers={kept}")
        found = re.findall(r"cronch: goal (bafy[a-z2-7]+) closed by (bafy[a-z2-7]+), found by `grind`", out)
        opened = OPEN.findall(out)
        (t / "hand").mkdir()
        (t / "hand/ByHand.lean").write_text(QUICK_BY_HAND)
        summary = translate(t / "hand/ByHand.lean", ["by_hand"], t / "hand")
        _, construction, goal = summary["refs"]["by_hand"]
        yield "grind closes it, kept as the construction a fill makes", (
            found == [(goal, construction)] and (kept / goal / "pairs").read_text().splitlines()[-1]
            == f"{construction} {goal}"), f"{out}\n  by hand: {construction} {goal}"
        yield "no tactic proves it, open", len(opened) == 1, out
        out, _ = tactic(path, "cronch.quick=false", f"cronch.answers={kept}")
        yield "kept answer, quick tactics off", CLOSED.findall(out) == [(goal, construction)] and \
            "found by" not in out, out
        proof = t / "Proof.lean"
        proof.write_text(path.read_text() + "\n#print axioms append_nil_length\n")
        by_grind = t / "ByGrind.lean"
        by_grind.write_text(path.read_text().replace("by cronch", "by grind", 1) +
                            "\n#print axioms append_nil_length\n")
        axioms = re.compile(r"depends on axioms: (.*)")
        got = axioms.findall(tactic(proof, "cronch.quick=false", f"cronch.answers={kept}")[0])
        want = axioms.findall(tactic(by_grind, f"cronch.answers={t / 'none'}")[0])
        yield "axioms", got == want and got != [], f"cronch: {got}, grind by hand: {want}"


SENT = re.compile(r"cronch: (posted|started) .*: (bounty|task) (.*)")


def requests():
    """The requests part; each check is a (name, passed, detail)."""
    path = root / "tests/Request.lean"
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        summary = store(t)
        _, construction, goal = summary["refs"]["two_mul_step"]
        node, url = start_node(t, goal)
        options = ["cronch.quick=false", f"cronch.node={url}", f"cronch.answers={t / 'answers'}",
                   f"cronch.requests={t / 'requests'}", f"cronch.key={t / 'key'}", f"cronch.checkers={construction}"]
        first, _ = tactic(path, "cronch.pull=true", *options)
        second, _ = tactic(path, "cronch.pull=true", *options)
        node.stdin.close()
        tally = node.stdout.read().strip()
        node.wait()
        offline, _ = tactic(path, *options)
        sent = SENT.findall(first)
        bounty = [rest.split() for _, kind, rest in sent if kind == "bounty"]
        yield "bounty posted once, 10 dollars", (
            len(bounty) == 1 and bounty[0][2:] == ["budget/v1:iso4217_usd_e6", "10000000"]
            and tally == "log 2 jobs 1" and not SENT.findall(second)), f"{first}\n{second}\n{tally}"
        yield "task started once, answered on the next run", (
            [kind for _, kind, _ in sent] == ["bounty", "task"] and not CLOSED.findall(first)
            and CLOSED.findall(second) == [(goal, construction)]), f"{first}\n{second}"
        yield "task's answer, offline", CLOSED.findall(offline) == [(goal, construction)], offline
        yield "key made, owner only", (t / "key").stat().st_mode & 0o777 == 0o600, oct((t / "key").stat().st_mode)
        yield "no post, nothing sent", ("[apply] cronch bounty 2.5 post" in first
                                        and len(list((t / "requests").iterdir())) == 2), first


def main():
    failed = False
    for path in sorted((root / "tests").glob("*.lean")):
        got = tactic_cids(path)
        want = fill_holes(path)
        expect = re.findall(r"^-- expect: (\S+)", path.read_text(), re.M)
        ok = set(got) == want and all(e in got for e in expect)
        failed |= not ok
        print(f"{'ok  ' if ok else 'FAIL'} {path.name}: tactic {len(got)}, fill {len(want)}, expected {len(expect)}")
        if not ok:
            print(f"  tactic: {got}\n  fill:   {want}\n  expect: {expect}")
    for part, checks in [("answers", answers), ("quick", quick), ("requests", requests)]:
        for name, ok, detail in checks():
            failed |= not ok
            print(f"{'ok  ' if ok else 'FAIL'} {part}: {name}")
            if not ok:
                print(f"  {detail}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
