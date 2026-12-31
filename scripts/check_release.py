"""The release rules: lakefile.lean's version is a semantic version, and a version that is
already tagged is never changed (a change after a release bumps the version).

python3 scripts/check_release.py            checks
python3 scripts/check_release.py --version  prints the version
python3 scripts/check_release.py --protocol prints the protocol version protocol-release pins
python3 scripts/check_release.py --manifest prints release.json, the release asset that says which
                                            protocol release this version speaks
"""

import json, pathlib, re, subprocess, sys

root = pathlib.Path(__file__).resolve().parent.parent


def version() -> str:
    found = re.search(r'^  version := v!"([^"]*)"$', (root / "lakefile.lean").read_text(), re.M)
    v = found.group(1) if found else ""
    if not re.fullmatch(r"\d+\.\d+\.\d+", v):
        sys.exit(f"lakefile.lean: version {v!r} is not MAJOR.MINOR.PATCH")
    return v


def protocol_release() -> dict:
    """protocol-release: the version on the first line, then one `<asset> <sha256>` per line."""
    version, *lines = (root / "protocol-release").read_text().splitlines()
    if not re.fullmatch(r"\d+\.\d+\.\d+", version):
        sys.exit(f"protocol-release: version {version!r} is not MAJOR.MINOR.PATCH")
    assets = {}
    for line in lines:
        asset, sha256 = line.split()
        if not re.fullmatch(r"[0-9a-f]{64}", sha256):
            sys.exit(f"protocol-release: {asset}'s SHA-256 {sha256!r} is not 64 hex digits")
        assets[asset] = sha256
    return {"version": version, "assets": assets}


def manifest() -> dict:
    return {"version": version(), "protocol": protocol_release()}


def main():
    if sys.argv[1:] == ["--protocol"]:
        print(protocol_release()["version"])
        return
    if sys.argv[1:] == ["--manifest"]:
        print(json.dumps(manifest(), indent=2))
        return
    v = version()
    protocol_release()
    if sys.argv[1:] == ["--version"]:
        print(v)
        return
    tags = subprocess.run(["git", "tag", "--list", "v*"], capture_output=True, text=True, cwd=root).stdout.split()
    if f"v{v}" in tags:
        changed = subprocess.run(["git", "diff", "--quiet", f"v{v}", "HEAD", "--", "Cronch", "Cronch.lean",
                                  "lakefile.lean", "lean-toolchain", "protocol-release", "helper",
                                  "scripts/protocol.sh"], cwd=root).returncode
        if changed:
            sys.exit(f"v{v} is released and the package changed since: bump the version in lakefile.lean")
    print(f"ok: {v}")


if __name__ == "__main__":
    main()
