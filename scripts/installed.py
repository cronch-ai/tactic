"""Checks a published release the way a user installs it: an empty folder whose lakefile is only the
README's `[[require]]`, at the release's tag, and none of the tactic's tools on PATH.

- `lake build` of the README's example downloads the protocol's tools and the helper, and names
  the goal `grind` closes.
- `lake script run cronch/login` runs the downloaded helper: asked to log in at a node that isn't
  there, it is the helper that says it can't connect.

python3 scripts/installed.py v0.11.0  (needs `lake` on PATH; run after the release is published)
"""

import os, pathlib, re, shutil, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent


def main(tag):
    readme = (root / "README.md").read_text()
    example = re.search(r"```lean\n(.*?)```", readme, re.S).group(1)
    require = re.search(r"```toml\n(\[\[require\]\].*?)```", readme, re.S).group(1)
    require = re.sub(r'rev = ".*"', f'rev = "{tag}"', require)
    # PATH with nothing of this checkout's: no protocol tools, no helper build.
    path = os.pathsep.join(d for d in os.environ["PATH"].split(os.pathsep)
                           if not d.startswith(str(root)) and not (pathlib.Path(d) / "cronch").exists())
    env = {**os.environ, "PATH": path}
    failed = False
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        (t / "lakefile.toml").write_text(
            f'name = "installed"\ndefaultTargets = ["Installed"]\n\n[[lean_lib]]\nname = "Installed"\n\n{require}')
        shutil.copy(root / "lean-toolchain", t)
        (t / "Installed.lean").write_text(example)
        out = subprocess.run(["lake", "build"], capture_output=True, text=True, cwd=t, env=env)
        built = out.stdout + out.stderr
        helpers = list((t / ".lake/packages/cronch/.lake").glob("protocol-*/cronch"))
        login = subprocess.run(["lake", "script", "run", "cronch/login", "http://127.0.0.1:9"],
                               capture_output=True, text=True, cwd=t, stdin=subprocess.DEVNULL,
                               env={**env, "CRONCH_API_KEY": "none", "CRONCH_KEY": str(t / "key")})
        checks = [
            ("the build passes, naming the goal grind closes", out.returncode == 0 and re.search(
                r"cronch: goal bafy[a-z2-7]+ closed by bafy[a-z2-7]+, found by `grind`", built), built),
            ("the build downloaded the helper", len(helpers) == 1, built),
            ("cronch/login runs the downloaded helper", "cronch: http://127.0.0.1:9/" in login.stderr,
             login.stdout + login.stderr),
        ]
        for name, ok, detail in checks:
            failed |= not ok
            print(f"{'ok  ' if ok else 'FAIL'} {tag}: {name}")
            if not ok:
                print(f"  {detail}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main(sys.argv[1])
