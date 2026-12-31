"""Checks `by cronch`, in two parts.

Goals: for each tests/*.lean, the CIDs the tactic prints are the holes that translating the same
file, with `sorry` for each `cronch`, makes: every hypothesis is kept in the goal. A
line `-- expect: <cid>` names a CID it must print.

Answers: the protocol's reference node (tests/node.mjs) holds tests/store/TwoMulStep.lean, and
tests/Holes.lean's goal is `two_mul_step`'s. Asked, the tactic closes the goal with
`two_mul_step`'s construction; then, with the node gone, it closes it again from the answer it
kept; asked about tests/Binders.lean's goals, it closes those the node holds (`k * 1 = k` is
`Nat.mul_one`'s goal, which `two_mul_step` uses) and leaves the others open; another goal's answer, or an
answer with one byte changed, fails the build; and the build of a file whose proof uses
the answer rests on no axiom the same proof with `sorry` filled in by hand doesn't. Asked of a
node that holds tests/store/TwoMulSelf.lean's proof and none of the library's, it closes
tests/Local.lean's goal, each library lemma the proof cites being the file's own; without the
proof of a lemma neither has, the goal stays open and the warning states that lemma. A `module`
file (tests/module/Answers.lean) does the same, and closes a goal whose proof cites a theorem the
library keeps private. A lemma that unfolds a definition of the file, such as `twice.eq_1`, is the
file's own too (tests/match/Unfolds.lean). Of two
theorems that differ only in which of two structures of one type they are about, or of two that
differ only by name, or in the order of their universes (tests/match/Alike.lean), each is found for
its own statement; and one is found for a statement that names a definition's twin. Asked about
tests/DoubleEven.lean's goal, which the node lacks, the tactic sends the goal and `double`, the
one object it links that the node's language doesn't reach. A node that holds only its language
answers that `solve` `missing`; the tactic sends it once more, with everything the goal reaches
but the language. A node that takes only small messages is sent the goal without what it links,
and answers it. A node that sends another goal's proof leaves the goal open, with a warning that
says so, and nothing is kept.

Quick tactics: with no node and no answer, `grind` closes tests/Quick.lean's first goal; the
answer it keeps is the construction that translating the same proof, written by hand as a
theorem of the goal, makes; a build with quick tactics off closes the goal with that answer; and
the goal no tactic proves stays open. With `cronch.name` off and no answers, `grind`'s proof
closes the goal as found, nothing is named or kept, and the other goal stays open; with the
answer kept, the goal is named to look it up and closed by it. `rfl` closes tests/Rfl.lean's goal,
true by definition through an instance of the file, and the answer it keeps closes it again.

Hypotheses: tests/Hypotheses.lean's goals, each true only with a hypothesis its conclusion
doesn't mention (one of them a `let`'s value), are closed by quick tactics.

Kept: tests/Kept.lean's goal, which `grind` proves through a theorem whose statement cites a goal
two of Lean's theorems prove, is closed on the next build by the answer it kept, in a plain file
and in a `module` file; the answer is one object, the proof (in the `module` file, with the proofs of
the private theorems it cites): what else it reaches the file has, so only its names are kept, and
the next build translates it from the file. The goal of tests/KeptUnfolds.lean, whose proof
unfolds a definition of the file, is closed on the next build too.

Login: a node that answers only keys registered with it leaves tests/Holes.lean's goal open until
`cronch login` registers this machine's key, then closes it; so does the key `cronch key` prints,
registered by hand as an MCP agent registers it (`register_key`). A key file that can't be read is
an error that names it, not a missing key.

Data: a goal whose type is data, `{ f : Nat → Nat // spec f }` (tests/data/), is named; a program
for it kept by hand closes it on the next build, checked by the kernel, which evaluates it, and
it runs with `#eval`. A node that holds three tools found elsewhere (tests/store/Dedup.lean), each a new recursive
function, closes tests/data/Wish.lean's goals, asked and then kept, and each runs with `#eval`.

Remembered: with `cronch.cache` set, a build closes a goal by the answer the last one checked, without
composing it, in a plain file and in a `module` file. It doesn't when a definition of the goal, or a
byte of the answer, changed or the answer is gone; and with another proof or a broken file in the
cache, the answer itself closes the goal. The other parts remember nothing.

Apart: the export that names a `module` file's goal is the same from a Lean process of its own.

Heartbeats: tests/Heartbeats.lean's two `cronch` goals elaborate under a `maxHeartbeats` that
naming either one exceeds, since `cronch`'s own work isn't the declaration's.

Fresh: the README's example, in an empty folder whose lakefile has only the README's one
`[[require]]` and with none of the protocol's tools on PATH, builds, the build downloading them and
`grind` closing the goal, named.

Rebuilt: with only that `[[require]]`, a plain `lake build` closes a goal it built open once its
answer is kept, replays when nothing changed, and opens it again when the answer goes.

python3 scripts/test.py  (after `lake build` and `cargo build --release` in helper/; it takes
`leanexport` from the toolchain and the protocol's tools from scripts/protocol.sh)
"""

import json, os, pathlib, re, shutil, subprocess, sys, tempfile, urllib.request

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


# The built-ins this Lean has: `leanexport` refuses a name it lacks.
HAS = run(["lean", "--stdin"], input="import Lean\nrun_meta for n in [" + ", ".join(f"`{b}" for b in BUILTINS)
          + "] do if (← Lean.getEnv).contains n then IO.println n").split()

CLOSED = re.compile(r"cronch: goal (bafy[a-z2-7]+) closed by (bafy[a-z2-7]+)")


def tactic(path, *options, env={}):
    """What `by cronch` prints for the file, with `-D` options, and whether it elaborated. It remembers
    nothing of another run, unless `options` says where."""
    options = ("cronch.cache=", *options)
    # Compiled, as Lake runs it in a project: interpreted, some of its failures don't show.
    libs = [f"--load-dynlib={so}" for so in sorted((root / ".lake/build/lib").glob("libcronch_*Tactic.so"))]
    assert libs, "no compiled tactic: run `lake build` first"
    out = subprocess.run(["lake", "env", "lean", *libs, *(f"-Dweak.{o}" for o in options), str(path)],
                         capture_output=True, text=True, cwd=root, env={**os.environ, **env})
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
    text = path.read_text()
    text = text.replace("public import Cronch\n", "").replace("import Cronch\n", "")
    text = re.sub(r"\bcronch\b( \[[^\]]*\])?", "sorry", text)
    (t / "Test.lean").write_text(text)
    run(["lean", "-o", "Test.olean", "Test.lean"], cwd=t)
    lib = pathlib.Path(run(["lean", "--print-libdir"]).strip())
    export = run(["leanexport", "--export-mdata", "Test", "--", *HAS, *names], cwd=t,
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


def stop(node):
    """Closes a tests/node.mjs node's stdin and returns what it printed last."""
    node.stdin.close()
    last = json.loads(node.stdout.read().strip().splitlines()[-1])
    node.wait()
    return last


def languages(out):
    """The CIDs of the language objects in `out`: their CBOR map's first entry is type: language."""
    return {p.name for p in out.iterdir() if p.read_bytes()[1:15] == b"dtypehlanguage"}


def reach(links, start, skip):
    """`start` and every object it reaches through `links` (CID -> its links), not entering `skip`."""
    todo, seen = [start], set()
    while todo:
        h = todo.pop()
        if h not in skip and h not in seen:
            seen.add(h)
            todo.extend(links.get(h, []))
    return seen


def reference_node():
    """The folder tests/node.mjs runs in, beside the protocol's npm package."""
    node_dir = protocol / "node"
    if not (node_dir / "node_modules/cronch-protocol").exists():
        run(["npm", "install", "--silent", "--prefix", str(node_dir), str(protocol / "cronch-protocol.tgz")])
    shutil.copy(root / "tests/node.mjs", node_dir / "node.mjs")
    return node_dir


def answers():
    """The answers part; each check is a (name, passed, detail)."""
    holes = root / "tests/Holes.lean"
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        (t / "store").mkdir()
        summary = translate(root / "tests/store/TwoMulStep.lean", ["two_mul_step"], t / "store")
        _, construction, goal = summary["refs"]["two_mul_step"]
        node_dir = reference_node()
        (t / "summary.json").write_text(json.dumps(summary))
        node = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "store/out"), str(t / "summary.json")],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        url = node.stdout.readline().strip()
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
        # A goal the node lacks, which links a definition of the file.
        double = root / "tests/DoubleEven.lean"
        (t / "double").mkdir()
        double_summary = translate(double, ["double", "double_even"], t / "double")
        refs = double_summary["refs"]
        out, _ = tactic(double, "cronch.pull=true", "cronch.quick=false", f"cronch.node={url}",
                        f"cronch.answers={t / 'double-answers'}")
        carried = stop(node)["carried"]
        yield "a goal and the definition it links, carried", (
            OPEN.findall(out) == [refs["double_even"][2]] and carried == sorted([refs["double_even"][2], refs["double"][1]])
        ), f"{out}\n  carried {carried}\n  double {refs['double']}, double_even {refs['double_even']}"
        # The same goal, asked of a node that holds its language and nothing else.
        bare = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "store/out"), str(t / "summary.json"),
                                 "--languages-only"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        bare_url = bare.stdout.readline().strip()
        out, _ = tactic(double, "cronch.pull=true", "cronch.quick=false", f"cronch.node={bare_url}",
                        f"cronch.answers={t / 'bare-answers'}")
        got = stop(bare)
        goal_reach = reach(double_summary["objects"], refs["double_even"][2], skip=languages(t / "double/out"))
        yield "missing, sent once more", (
            OPEN.findall(out) == [refs["double_even"][2]] and got["solves"] == 2 and got["carried"] == sorted(goal_reach)
        ), f"{out}\n  {got['solves']} solves, carried {len(got['carried'])}, goal reaches {len(goal_reach)} but its language"
        # A node that wants the call signed: the open goal says so, and not that it was unsolved.
        signed = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "store/out"), str(t / "summary.json"),
                                   "--signed-only"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        signed_url = signed.stdout.readline().strip()
        out, _ = tactic(holes, "cronch.pull=true", "cronch.quick=false", f"cronch.node={signed_url}",
                        f"cronch.answers={t / 'signed-answers'}")
        stop(signed)
        yield "why a goal is open", (
            OPEN.findall(out) == [goal] and f"{signed_url} answered `signed/v1:required`: it answers only calls from a signed-in user" in out
        ), out
        # A node whose descriptor takes less than the goal's definitions: asked without them.
        small = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "store/out"), str(t / "summary.json"),
                                  "--small"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        small_url = small.stdout.readline().strip()
        out, _ = tactic(holes, "cronch.pull=true", "cronch.quick=false", f"cronch.node={small_url}",
                        f"cronch.answers={t / 'small-answers'}")
        got = stop(small)
        yield "a node that takes only small messages", (
            CLOSED.findall(out) == [(goal, construction)] and got["carried"] == []
        ), f"{out}\n  carried {len(got['carried'])}"
        # A node that answers with another goal's proof: not used, not kept, and no error.
        (t / "wrong.json").write_text(json.dumps(
            {"refs": {"two_mul_step": ["value", summary["refs"]["Nat.mul_one"][1], goal]}}))
        wrong = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "store/out"), str(t / "wrong.json")],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        wrong_url = wrong.stdout.readline().strip()
        out, ok = tactic(holes, "cronch.pull=true", "cronch.quick=false", f"cronch.node={wrong_url}",
                         f"cronch.answers={t / 'wrong-answers'}")
        got = stop(wrong)
        yield "a node's answer that can't be used", (
            ok and got["solves"] == 1 and OPEN.findall(out) == [goal] and not CLOSED.findall(out)
            and "the node's answer can't be used here" in out and not (t / "wrong-answers" / goal).exists()
        ), out
        # A node that holds `omega`'s proof and none of the library's: the lemmas it cites are the
        # file's own, found by their statements, so two `solve`s do where every lemma's proof is 600.
        (t / "self").mkdir()
        own = translate(root / "tests/store/TwoMulSelf.lean", ["two_mul_self"], t / "self")
        own_refs = {n: r for n, r in own["refs"].items() if n.startswith("two_mul_self") and r[0] == "value"}
        (t / "self.json").write_text(json.dumps({"refs": own_refs}))
        alone = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "self/out"), str(t / "self.json")],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        alone_url = alone.stdout.readline().strip()
        local = root / "tests/Local.lean"
        out, _ = tactic(local, "cronch.pull=true", "cronch.quick=false", f"cronch.node={alone_url}",
                        f"cronch.answers={t / 'local-answers'}")
        got = stop(alone)
        solves, fetches = got["solves"], got["fetches"]
        closed = [(own_refs["two_mul_self"][2], own_refs["two_mul_self"][1])]
        yield "library lemmas are the file's own", (
            CLOSED.findall(out) == closed and "sorryAx" not in out and solves == len(own_refs) == 2
            and fetches == 0
        ), f"{out}\n  {solves} solves, {fetches} fetches"
        out, _ = tactic(local, "cronch.quick=false", f"cronch.answers={t / 'local-answers'}")
        yield "library lemmas, offline", CLOSED.findall(out) == closed and "sorryAx" not in out, out
        # The same from a `module` file, which sees its imports' theorems as axioms, and not at all
        # the private one that tests/store/Hidden.lean's proof cites.
        (t / "hidden").mkdir()
        hidden = translate(root / "tests/store/Hidden.lean", ["cites_hidden"], t / "hidden")
        shutil.copytree(t / "self/out", t / "hidden/out", dirs_exist_ok=True)
        (t / "both.json").write_text(json.dumps(
            {"refs": {**own_refs, "cites_hidden": hidden["refs"]["cites_hidden"]}}))
        both = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "hidden/out"), str(t / "both.json")],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        both_url = both.stdout.readline().strip()
        module = root / "tests/module/Answers.lean"
        closed_both = closed + [(hidden["refs"]["cites_hidden"][2], hidden["refs"]["cites_hidden"][1])]
        out, _ = tactic(module, "cronch.pull=true", "cronch.quick=false", f"cronch.node={both_url}",
                        f"cronch.answers={t / 'module-answers'}")
        solves = stop(both)["solves"]
        yield "a module file's library lemmas, private ones too", (
            CLOSED.findall(out) == closed_both and "sorryAx" not in out and solves == 3
        ), f"{out}\n  {solves} solves"
        kept_lemmas = (t / "module-answers" / closed_both[1][0] / "local")
        yield "the private lemma is named in the kept answer", (
            kept_lemmas.exists() and "add_assoc" in kept_lemmas.read_text()
        ), kept_lemmas.read_text() if kept_lemmas.exists() else "no local"
        out, _ = tactic(module, "cronch.quick=false", f"cronch.answers={t / 'module-answers'}")
        yield "a module file's answers, offline", CLOSED.findall(out) == closed_both and "sorryAx" not in out, out
        # A node that holds only a proof by `rw [twice]`: it cites `twice.eq_1`, which the file has once
        # Lean is asked for it.
        (t / "unfolds").mkdir()
        unfolds = translate(root / "tests/store/Unfolds.lean", ["twice_add_zero"], t / "unfolds")["refs"]
        (t / "unfolds.json").write_text(json.dumps({"refs": {"twice_add_zero": unfolds["twice_add_zero"]}}))
        rw = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "unfolds/out"), str(t / "unfolds.json")],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        rw_url = rw.stdout.readline().strip()
        asked = root / "tests/match/Unfolds.lean"
        closed_rw = [(unfolds["twice_add_zero"][2], unfolds["twice_add_zero"][1])]
        out, _ = tactic(asked, "cronch.pull=true", "cronch.quick=false", f"cronch.node={rw_url}",
                        f"cronch.answers={t / 'unfolds-answers'}")
        solves = stop(rw)["solves"]
        yield "a definition's unfolding lemma is the file's own", (
            "twice.eq_1" in unfolds and CLOSED.findall(out) == closed_rw and "sorryAx" not in out and solves == 1
        ), f"{out}\n  {solves} solves"
        out, _ = tactic(asked, "cronch.quick=false", f"cronch.answers={t / 'unfolds-answers'}")
        yield "a definition's unfolding lemma, offline", CLOSED.findall(out) == closed_rw and "sorryAx" not in out, out
        out, ok = tactic(root / "tests/match/Alike.lean")
        yield "lemmas that look alike", (
            ok and all(f"{n}: some ({t})" in out for n, t in [
                ("small", "small_one"), ("big", "big_one"),
                ("flip", "flip_twice"), ("turn", "turn_twice"),
                ("uv", "pair_uv"), ("vu", "pair_vu"), ("mixed", "low_ne")])
            and "names read back: true, Nat.add_comm" in out
        ), out
        # The same node without the proof of `omega`'s own helper, which no library has: the goal stays
        # open, and the warning says what is still to prove (a goal keeps no variable names).
        (t / "part.json").write_text(json.dumps({"refs": {"two_mul_self": own_refs["two_mul_self"]}}))
        part = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(t / "self/out"), str(t / "part.json")],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        part_url = part.stdout.readline().strip()
        out, _ = tactic(local, "cronch.pull=true", "cronch.quick=false", f"cronch.node={part_url}",
                        f"cronch.answers={t / 'part-answers'}")
        stop(part)
        [helper] = [r[2] for n, r in own_refs.items() if n != "two_mul_self"]
        yield "the lemma an answer lacks", (
            OPEN.findall(out) == [closed[0][0]] and not (t / "part-answers" / closed[0][0]).exists()
            and "a lemma this file doesn't prove: ∀ (x : Nat), ¬x + x = 2 * x → False" in out
            and f"https://cronch.org/goals/{helper}" in out
        ), out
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
        shutil.copytree(t / "store/out", other / goal, dirs_exist_ok=True)
        (other / goal / "pairs").write_text(f"{summary['refs']['Nat.mul_one'][1]} {goal}\n")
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
        unnamed = t / "unnamed"
        out, _ = tactic(path, "cronch.name=false", f"cronch.answers={unnamed}")
        yield "naming off: grind closes it as found, the other open, neither named", (
            out.count("cronch: goal closed by `grind`") == 1 and
            out.count("cronch: open goal, not named") == 1 and "bafy" not in out and
            not unnamed.exists()), out
        out, _ = tactic(path, "cronch.name=false", f"cronch.answers={kept}")
        yield "naming off, answers kept: named to look it up", \
            CLOSED.findall(out) == [(goal, construction)] and len(OPEN.findall(out)) == 1, out
        path, kept = root / "tests/Rfl.lean", t / "rfl"
        out, _ = tactic(path, f"cronch.answers={kept}")
        yield "rfl closes a goal true by definition", (
            len(CLOSED.findall(out)) == 1 and "found by `rfl`" in out), out
        closed = CLOSED.findall(out)
        out, _ = tactic(path, "cronch.quick=false", f"cronch.answers={kept}")
        yield "rfl's kept answer, quick tactics off", closed and CLOSED.findall(out) == closed, out


def hypotheses():
    """Goals that are true only with hypotheses their conclusion doesn't mention: each kept, and
    closed by a quick tactic."""
    with tempfile.TemporaryDirectory() as t:
        out, ok = tactic(root / "tests/Hypotheses.lean", f"cronch.answers={pathlib.Path(t) / 'answers'}")
        yield "hypotheses kept: all three closed", ok and len(CLOSED.findall(out)) == 3 and \
            not OPEN.findall(out), out


def unfold():
    """Quick tactics unfold the file's own definitions and the constants `cronch [...]` names, and
    the tactic each reports, pasted in place of `cronch`, proves the goal."""
    path = root / "tests/Unfold.lean"
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        out, _ = tactic(path, "cronch.name=false", f"cronch.answers={t / 'none'}")
        found = re.findall(r"cronch: goal closed by `([^`]*)`", out)
        yield "unfolded: three closed, the goal without the name open", (
            found == ["grind [coeff]", "grind [step]", "grind [mul_self_mod]"] and
            out.count("cronch: open goal, not named") == 1), out
        text = path.read_text()
        for tac in found:
            text = re.sub(r"\bcronch\b( \[[^\]]*\])?(?=\n)", tac, text, count=1)
        pasted = t / "Pasted.lean"
        pasted.write_text(text)
        out, ok = tactic(pasted, f"cronch.answers={t / 'none'}")
        yield "pasted in place of cronch, each tactic proves its goal", (
            ok and "error" not in out and out.count("cronch: open goal") == 1), f"{text}\n{out}"


def kept():
    """A kept `grind` answer closes its goal again on the next build, in a plain file and in a
    `module` file, and holds the proof alone."""
    source = (root / "tests/Kept.lean").read_text()
    module = "module\n\npublic import Cronch\n\npublic section\n" + source.replace("import Cronch\n", "", 1)
    with tempfile.TemporaryDirectory() as t:
        for label, text in [("", source), ("module: ", module)]:
            path = pathlib.Path(t) / ("KeptModule.lean" if label else "Kept.lean")
            path.write_text(text)
            kept_dir = pathlib.Path(t) / f"answers{len(label)}"
            first, _ = tactic(path, f"cronch.answers={kept_dir}")
            found = re.findall(r"cronch: goal (bafy[a-z2-7]+) closed by (bafy[a-z2-7]+), found by `grind`", first)
            yield f"{label}grind closes it and keeps the answer", len(found) == 1, first
            # Untrimmed, with the proofs of Lean's theorems it cites and theirs in turn: 3,409 files.
            # With those proofs left out, 688. With what the file has left to the file, the proof alone.
            files = [f for d in kept_dir.iterdir() if d.is_dir() for f in d.iterdir()] if kept_dir.exists() else []
            objects = [f for f in files if f.name.startswith("bafy")]
            # A `module` file can't use an import's private theorems, so their proofs are kept too.
            yield f"{label}the answer is the proof, and the names of what the file has", \
                (label or len(objects) == 1) and sum(f.stat().st_size for f in files) < 50_000, \
                ", ".join(f"{f.name} {f.stat().st_size}" for f in files)
            out, ok = tactic(path, "cronch.quick=false", f"cronch.answers={kept_dir}")
            yield f"{label}the next build closes it with the kept answer", ok and CLOSED.findall(out) == found, out
        # A proof by `twice.eq_1`, which the next build doesn't have.
        unfolds, kept_dir = root / "tests/KeptUnfolds.lean", pathlib.Path(t) / "answers-unfolds"
        first, _ = tactic(unfolds, f"cronch.answers={kept_dir}")
        found = re.findall(r"cronch: goal (bafy[a-z2-7]+) closed by (bafy[a-z2-7]+), found by", first)
        yield "a proof that unfolds a definition of the file is kept", len(found) == 1, first
        out, ok = tactic(unfolds, "cronch.quick=false", f"cronch.answers={kept_dir}")
        yield "the next build closes it too", ok and CLOSED.findall(out) == found, out


def apart():
    """A `module` file's goal is named in a Lean process of its own. Naming it falls back to this
    one if that fails, so whether it works shows only by asking it."""
    with tempfile.TemporaryDirectory() as t:
        path = pathlib.Path(t) / "Apart.lean"
        path.write_text("""module
public import Cronch
public meta import Lean
public meta import Cronch.Goal
public def twice (n : Nat) : Nat := n + n
public theorem left (n : Nat) : twice n = 2 * n := sorry
public meta section
open Lean Cronch in
#eval show Elab.Command.CommandElabM Unit from do
  let some lines ← dumpGoalApart (← getEnv) `left | throwError "it failed"
  let whole := (← IO.FS.withIsolatedStreams (dumpGoal (← fillEnv (← getEnv)) `left)).1
  let own : Bool := (lines.splitOn "twice").length > 1
  logInfo m!"apart: {lines == whole}, {own}"
""")
        out, ok = tactic(path)
        yield "a module file's goal exports the same in a process of its own", ok and "apart: true, true" in out, out


def remembered():
    """A build that remembers an answer it checked closes the goal again without composing it, and
    only while the goal, the definitions it uses and the answer are the same."""
    source = (root / "tests/KeptUnfolds.lean").read_text()
    module = "module\n\npublic import Cronch\n\npublic section\n" + (root / "tests/Kept.lean").read_text().replace(
        "import Cronch\n", "", 1)
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for label, text in [("", source), ("module: ", module)]:
            path, answers, cache = t / f"Remembered{len(label)}.lean", t / f"answers{len(label)}", t / f"cache{len(label)}"
            path.write_text(text)
            options = [f"cronch.answers={answers}", f"cronch.cache={cache}"]
            first, _ = tactic(path, *options)
            found = CLOSED.findall(first)
            yield f"{label}an answer is found and remembered", len(found) == 1 and len(list(cache.iterdir())) == 2, first
            # With no composer, only what is remembered can close it.
            again = [*options, "cronch.quick=false"]
            out, ok = tactic(path, *again, "cronch.compose=/nonexistent")
            yield f"{label}the next build closes it without composing", ok and CLOSED.findall(out) == found, out
            axioms = re.compile(r"depends on axioms: \[[^\]]*\]")
            yield f"{label}on the same axioms", axioms.findall(out) == axioms.findall(first), out
        path, answers, cache = t / "Remembered0.lean", t / "answers0", t / "cache0"
        again = [f"cronch.answers={answers}", f"cronch.cache={cache}", "cronch.quick=false"]
        found = CLOSED.findall(tactic(path, *again)[0])

        # The statement reads the same, but it is another goal.
        changed = source.replace("n + n", "n + n + 0", 1)
        path.write_text(changed)
        out, _ = tactic(path, *again)
        yield "a changed definition is another goal, left open", (
            changed != source and not CLOSED.findall(out) and OPEN.findall(out) not in ([], [found[0][0]])), out
        path.write_text(source)

        # Another goal's proof, and a file that is none, in place of this one's.
        entry, other = next(cache.glob("*.olean")), next((t / "cache8").glob("*.olean"))
        for what, data in [("another goal's proof", other.read_bytes()), ("a broken file", b"not an olean")]:
            entry.unlink()
            entry.write_bytes(data)
            out, ok = tactic(path, *again)
            yield f"{what} in the cache: the answer itself closes the goal", ok and CLOSED.findall(out) == found, out
            out, ok = tactic(path, *again, "cronch.compose=/nonexistent")
            yield f"{what} in the cache: replaced by the right one", ok and CLOSED.findall(out) == found, out
            entry = next(cache.glob("*.olean"))

        answer = answers / found[0][0]
        aside = answer.rename(t / "aside")
        out, _ = tactic(path, *again)
        yield "with its answer gone, the goal is open", OPEN.findall(out) == [found[0][0]], out
        aside.rename(answer)
        proof = answer / found[0][1]
        data = bytearray(proof.read_bytes())
        data[-1] ^= 1
        proof.write_bytes(data)
        out, ok = tactic(path, *again)
        yield "with a byte of its answer changed, the build fails", not ok and not CLOSED.findall(out), out


def fresh():
    """The README's one `[[require]]` (by path, for this checkout) and example, in an empty folder
    with none of the protocol's tools on PATH: the build downloads them, and names the goal
    `grind` closes."""
    readme = (root / "README.md").read_text()
    example = re.search(r"```lean\n(.*?)```", readme, re.S).group(1)
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        (t / "lakefile.toml").write_text(
            f'name = "fresh"\ndefaultTargets = ["Fresh"]\n\n[[lean_lib]]\nname = "Fresh"\n\n{require(readme)}')
        shutil.copy(root / "lean-toolchain", t)
        (t / "Fresh.lean").write_text(example)
        path = os.pathsep.join(d for d in os.environ["PATH"].split(os.pathsep) if d != str(protocol))
        out = subprocess.run(["lake", "build"], capture_output=True, text=True, cwd=t,
                             env={**os.environ, "PATH": path})
        yield "README example builds with only the require, and names its goal", (
            out.returncode == 0 and re.search(r"cronch: goal bafy[a-z2-7]+ closed by bafy[a-z2-7]+, found by `grind`",
                                              out.stdout)), out.stdout + out.stderr


def require(readme):
    """The README's `[[require]]`, by path for this checkout."""
    found = re.search(r"```toml\n(\[\[require\]\].*?)```", readme, re.S).group(1)
    return re.sub(r'git = .*\nrev = .*\n', f'path = "{root}"\n', found)


REBUILT = "import Cronch\n\ntheorem comm (n m : Nat) : n + m = m + n := by cronch\n"


def rebuilt():
    """With only the README's `[[require]]`, a plain `lake build` sees a new answer: the file built
    with its goal open is rebuilt and closed by the answer, a build with no change replays, and
    removing the answer opens the goal again."""
    readme = (root / "README.md").read_text()
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        (t / "lakefile.toml").write_text(
            f'name = "rebuilt"\ndefaultTargets = ["MyLib"]\n\n[[lean_lib]]\nname = "MyLib"\n\n{require(readme)}')
        shutil.copy(root / "lean-toolchain", t)
        (t / "MyLib.lean").write_text(
            REBUILT.replace("import Cronch\n", "import Cronch\nset_option cronch.quick false\n"))
        (t / "Keep.lean").write_text(REBUILT)

        def build():
            out = subprocess.run(["lake", "build"], capture_output=True, text=True, cwd=t)
            return out.stdout + out.stderr

        out = build()
        opened = OPEN.findall(out)
        yield "with no answer the goal is open", len(opened) == 1, out
        kept = subprocess.run(["lake", "env", "lean", "Keep.lean"], capture_output=True, text=True, cwd=t).stdout
        yield "grind's answer is kept", [g for g, _ in CLOSED.findall(kept)] == opened, kept
        out = build()
        yield "the next lake build closes the goal with it", [g for g, _ in CLOSED.findall(out)] == opened, out
        out = build()
        yield "a build with no change replays", "Replayed MyLib" in out and CLOSED.findall(out), out
        shutil.rmtree(t / ".cronch/answers" / opened[0])
        out = build()
        yield "removing the answer opens the goal again", OPEN.findall(out) == opened, out


def login():
    """A node that answers only registered keys closes a goal once `cronch login` has registered
    this machine's, and not before."""
    holes = root / "tests/Holes.lean"
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        (t / "store").mkdir()
        summary = translate(root / "tests/store/TwoMulStep.lean", ["two_mul_step"], t / "store")
        _, construction, goal = summary["refs"]["two_mul_step"]
        (t / "summary.json").write_text(json.dumps(summary))
        node = subprocess.Popen(["node", str(reference_node() / "node.mjs"), str(t / "store/out"),
                                 str(t / "summary.json"), "--accounts"],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        url = node.stdout.readline().strip()
        key = t / "config/key"

        def ask(key=key):
            return tactic(holes, "cronch.pull=true", "cronch.quick=false", f"cronch.node={url}",
                          f"cronch.answers={t / 'answers'}", env={"CRONCH_KEY": str(key)})[0]

        def log_in(api_key, key=key):
            return subprocess.run(["cronch", "login", url], capture_output=True, text=True, input=f"{api_key}\n",
                                  env={k: v for k, v in os.environ.items() if k != "CRONCH_API_KEY"} | {"CRONCH_KEY": str(key)})

        out = ask()
        yield "logged out, the goal is open", OPEN.findall(out) == [goal] and "signed/v1:required" in out, out
        got = log_in("another-api-key")
        yield "a refused API key", got.returncode == 1 and "that API key wasn't accepted" in got.stderr, got
        out = ask()
        yield "a key no account holds", OPEN.findall(out) == [goal] and "signed/v1:required" in out, out
        secret = key.read_text()
        got = log_in("test-api-key")
        yield "logged in, with the key already made", got.returncode == 0 and key.read_text() == secret, got
        yield "the key is its owner's to read, and the API key isn't kept", (
            key.stat().st_mode & 0o777 == 0o600 and "test-api-key" not in secret), oct(key.stat().st_mode)
        unreadable = t / "unreadable"
        unreadable.write_bytes(b"\xff")
        got = log_in("test-api-key", unreadable)
        yield "a key file that isn't text: login says so and leaves it", (
            got.returncode == 1 and f"{unreadable}: " in got.stderr and "File exists" not in got.stderr
            and unreadable.read_bytes() == b"\xff"), got
        out = ask(unreadable)
        yield "a key file that isn't text: the goal is open, and says why", (
            OPEN.findall(out) == [goal] and str(unreadable) in out and "signed/v1:required" not in out), out
        out = ask()
        yield "logged in, the node's answer closes the goal", CLOSED.findall(out) == [(goal, construction)], out
        # An agent's login: `cronch key` prints the public key it registers itself (MCP `register_key`).
        agent = t / "agent/key"
        printed = subprocess.run(["cronch", "key"], capture_output=True, text=True, env=os.environ | {"CRONCH_KEY": str(agent)})
        again = subprocess.run(["cronch", "key"], capture_output=True, text=True, env=os.environ | {"CRONCH_KEY": str(agent)})
        yield "cronch key makes one key and prints its public half", (
            printed.returncode == 0 and printed.stdout == again.stdout and agent.stat().st_mode & 0o777 == 0o600
            and printed.stdout.strip() not in agent.read_text()), printed
        registered = urllib.request.urlopen(urllib.request.Request(
            f"{url.rstrip('/')}/keys", data=json.dumps({"key": printed.stdout.strip()}).encode(), method="POST",
            headers={"authorization": "Bearer test-api-key", "content-type": "application/json"}))
        out = ask(agent)
        stop(node)
        yield "the printed key, registered, closes the goal", (
            registered.status in (200, 201) and CLOSED.findall(out) == [(goal, construction)]), out


def heartbeats():
    """`cronch`'s own work isn't counted against the declaration's `maxHeartbeats`."""
    with tempfile.TemporaryDirectory() as t:
        out, ok = tactic(root / "tests/Heartbeats.lean", "cronch.quick=false",
                         f"cronch.answers={pathlib.Path(t) / 'answers'}")
        yield "two goals under maxHeartbeats 400", ok and "maximum number of heartbeats" not in out, out


def data():
    """A goal whose type is data: named, its program kept, and on the next build closed by it,
    checked by the kernel, and run."""
    with tempfile.TemporaryDirectory() as t:
        kept_dir = pathlib.Path(t) / "answers"
        out, ok = tactic(root / "tests/data/Keep.lean", f"cronch.answers={kept_dir}")
        kept = re.findall(r"keep_answer: kept (bafy[a-z2-7]+) for (bafy[a-z2-7]+)", out)
        yield "a program is kept as a data goal's answer", ok and len(kept) == 1, out
        out, ok = tactic(root / "tests/data/Tool.lean", "cronch.quick=false", f"cronch.answers={kept_dir}")
        yield "the next build closes the goal with it, the kernel evaluates it, and it runs", \
            ok and bool(kept) and CLOSED.findall(out) == [kept[0][::-1]] and "error" not in out \
            and out.endswith("\n9\n"), out
        # Tools a node holds, new recursive functions found elsewhere (tests/store/Dedup.lean), asked
        # for by type alone: they arrive in kernel form, and run.
        store = pathlib.Path(t) / "store"
        store.mkdir()
        tools = ["myDedup", "mySum", "myTri"]
        summary = translate(root / "tests/store/Dedup.lean", tools, store)
        held = sorted((summary["refs"][n][2], summary["refs"][n][1]) for n in tools)
        (pathlib.Path(t) / "dedup.json").write_text(json.dumps(summary))
        node_dir = protocol / "node"
        if not (node_dir / "node_modules/cronch-protocol").exists():
            run(["npm", "install", "--silent", "--prefix", str(node_dir), str(protocol / "cronch-protocol.tgz")])
        shutil.copy(root / "tests/node.mjs", node_dir / "node.mjs")
        node = subprocess.Popen(["node", str(node_dir / "node.mjs"), str(store / "out"), str(pathlib.Path(t) / "dedup.json")],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        url = node.stdout.readline().strip()
        wish = root / "tests/data/Wish.lean"
        ran = "[3, 2, 1]\n10\n100\n4999950000\n500500\n"
        for how, options in [("asked", ["cronch.pull=true", f"cronch.node={url}"]), ("kept", [])]:
            out, ok = tactic(wish, "cronch.quick=false", f"cronch.answers={pathlib.Path(t) / 'wished'}", *options)
            closed = sorted(CLOSED.findall(out))
            yield f"recursive programs a node found, {how}, close their goals and run", \
                ok and closed == held and out.endswith(ran) and "not compiled" not in out, out
        stop(node)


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
    for part, checks in [("answers", answers), ("login", login), ("quick", quick), ("hypotheses", hypotheses), ("unfold", unfold),
                         ("kept", kept), ("apart", apart), ("remembered", remembered), ("data", data), ("heartbeats", heartbeats), ("fresh", fresh), ("rebuilt", rebuilt)]:
        for name, ok, detail in checks():
            failed |= not ok
            print(f"{'ok  ' if ok else 'FAIL'} {part}: {name}")
            if not ok:
                print(f"  {detail}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
