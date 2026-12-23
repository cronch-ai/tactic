"""Checks that `by cronch` names the goal a fill would make: for each tests/*.lean, the CIDs the
tactic prints are the holes that translating the same file, with `sorry` for each `cronch`, makes.
And a line `-- expect: <cid>` names a CID the tactic must print.

python3 scripts/test.py  (after `lake build`; it takes `leanexport` from the toolchain and the
translator from scripts/translator.sh)
"""

import json, os, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(root / "scripts"))
from builtins_list import BUILTINS  # noqa: E402

prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True, cwd=root)
translator = subprocess.run([root / "scripts/translator.sh"], capture_output=True, text=True, check=True)
os.environ["PATH"] = os.pathsep.join(
    [translator.stdout.strip(), str(pathlib.Path(prefix.stdout.strip()) / "bin"), os.environ["PATH"]])

OPEN = re.compile(r"cronch: open goal (bafy[a-z2-7]+)")


def run(cmd, **kw):
    out = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if out.returncode != 0:
        sys.exit(f"{cmd[0]} failed:\n{out.stdout}\n{out.stderr}")
    return out.stdout


def tactic_cids(path):
    """The CIDs `by cronch` prints for the file, in order."""
    out = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True, cwd=root)
    return OPEN.findall(out.stdout)


def is_goal(obj: bytes) -> bool:
    """A goal object: its CBOR map's first key is "spec" (`\\xa?dspec`); a construction's is
    "term"."""
    return obj[1:6] == b"dspec"


def fill_holes(path):
    """The set of holes that translating the file, with `sorry` for `cronch`, makes: each goal a
    theorem's construction links that is not another declaration's goal."""
    text = path.read_text().replace("import Cronch\n", "")
    text = re.sub(r"\bcronch\b", "sorry", text)
    names = re.findall(r"^theorem ([^\s{]+?)(?:\.\{[^}]*\})?\s", text, re.M)
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        (t / "Test.lean").write_text(text)
        run(["lean", "-o", "Test.olean", "Test.lean"], cwd=t)
        lib = pathlib.Path(run(["lean", "--print-libdir"]).strip())
        export = run(["leanexport", "Test", "--", *BUILTINS, *names], cwd=t,
                     env={"LEAN_PATH": f".:{lib}", "PATH": os.environ["PATH"]})
        (t / "test.ndjson").write_text(export)
        summary = json.loads(run(["cronch-lean4-translate", "test.ndjson", "out"], cwd=t))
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
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
