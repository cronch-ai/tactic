"""The release rules: lakefile.toml's version is a semantic version, and a version that is
already tagged is never changed (a change after a release bumps the version).

python3 scripts/check_release.py            checks
python3 scripts/check_release.py --version  prints the version
"""

import pathlib, re, subprocess, sys, tomllib

root = pathlib.Path(__file__).resolve().parent.parent


def version() -> str:
    v = tomllib.loads((root / "lakefile.toml").read_text())["version"]
    if not re.fullmatch(r"\d+\.\d+\.\d+", v):
        sys.exit(f"lakefile.toml: version {v!r} is not MAJOR.MINOR.PATCH")
    return v


def main():
    v = version()
    if sys.argv[1:] == ["--version"]:
        print(v)
        return
    tags = subprocess.run(["git", "tag", "--list", "v*"], capture_output=True, text=True, cwd=root).stdout.split()
    if f"v{v}" in tags:
        changed = subprocess.run(["git", "diff", "--quiet", f"v{v}", "HEAD", "--", "Cronch", "Cronch.lean",
                                  "lakefile.toml", "lean-toolchain", "protocol-release", "helper"], cwd=root).returncode
        if changed:
            sys.exit(f"v{v} is released and the package changed since: bump the version in lakefile.toml")
    print(f"ok: {v}")


if __name__ == "__main__":
    main()
