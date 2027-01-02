#!/usr/bin/env python3
"""Unpacks the wheels of tools/oft/requirements.txt into one folder for an image's Python (PYDEPS).

usage: pydeps.py --requirements FILE --python X.Y --out DIR WHEEL...

Each WHEEL's SHA-256 must be one that its own requirement lists, each requirement must have exactly one wheel, each
wheel's tags must be for CPython X.Y on x86-64 Linux (a Python tag cpXY, pyX or pyXY; an ABI tag cpXY, abi3 or none;
each platform tag manylinux*_x86_64 or any), and no member may be absolute, hold `..` or be a link. The image has no
pip, so the wheels are unpacked with zipfile; then yaml's C loader and idna must import from DIR, since a wheel built
for another CPython fails that import.
"""

import argparse
import hashlib
import os
import re
import sys
import zipfile

LINK = 0o120000


def normal(name):
    return re.sub(r"[-_.]+", "_", name).lower()


def requirements(path):
    """{normalized name: {sha256}} of a requirements file of `name==version` lines and their --hash lines."""
    pins, name = {}, None
    with open(path) as f:
        for line in f:
            m = re.match(r"^([A-Za-z0-9_.-]+)==", line)
            if m:
                name = normal(m.group(1))
                pins[name] = set()
            hashes = re.findall(r"sha256:([0-9a-f]{64})", line)
            if hashes and name is None:
                sys.exit("pydeps.py: %s holds a hash before any requirement" % path)
            if hashes:
                pins[name].update(hashes)
    return pins


def tags_fit(filename, python):
    """Whether the wheel's tags (PEP 427 file name) are for CPython python on x86-64 Linux. A wheel of the stable ABI
    (abi3) built for CPython X.Y runs on each CPython X.Z with Z at least Y (PEP 384)."""
    parts = filename[:-len(".whl")].split("-")
    if len(parts) not in (5, 6):
        return False
    py, abi, plat = parts[-3:]
    major, minor = python.split(".")
    cp = "cp%s%s" % (major, minor)
    fits = {cp, "py" + major, "py%s%s" % (major, minor)}
    if abi == "abi3":
        fits |= {"cp%s%d" % (major, n) for n in range(int(minor))}
    return (any(t in fits for t in py.split("."))
            and all(t in (cp, "abi3", "none") for t in abi.split("."))
            and all(t == "any" or re.fullmatch(r"manylinux[0-9a-z_]*_x86_64", t) for t in plat.split(".")))


def main():
    p = argparse.ArgumentParser(prog="pydeps.py")
    p.add_argument("--requirements", required=True)
    p.add_argument("--python", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("wheels", nargs="+")
    a = p.parse_args()
    pins = requirements(a.requirements)
    seen = {}
    for wheel in a.wheels:
        filename = os.path.basename(wheel)
        if not filename.endswith(".whl") or not tags_fit(filename, a.python):
            sys.exit("pydeps.py: %s is no wheel for CPython %s on x86-64 Linux" % (filename, a.python))
        with open(wheel, "rb") as f:
            sha = hashlib.sha256(f.read()).hexdigest()
        owner = normal(filename.split("-")[0])
        if sha not in pins.get(owner, ()):
            sys.exit("pydeps.py: %s (sha256 %s) is not a wheel that its requirement %s pins" % (filename, sha, owner))
        if owner in seen:
            sys.exit("pydeps.py: %s has two wheels, %s and %s" % (owner, seen[owner], filename))
        seen[owner] = filename
        with zipfile.ZipFile(wheel) as z:
            for info in z.infolist():
                name = info.filename
                if name.startswith("/") or ".." in name.split("/") or (info.external_attr >> 16) & 0o170000 == LINK:
                    sys.exit("pydeps.py: %s holds the member %r" % (filename, name))
    lacking = sorted(set(pins) - set(seen))
    if lacking:
        sys.exit("pydeps.py: no wheel for %s" % ", ".join(lacking))
    os.makedirs(a.out, exist_ok=True)
    for wheel in a.wheels:
        with zipfile.ZipFile(wheel) as z:
            z.extractall(a.out)
    sys.path.insert(0, a.out)
    import idna
    import yaml
    yaml.CSafeLoader
    print("yaml from %s, idna from %s, Python %s" % (os.path.dirname(yaml.__file__), os.path.dirname(idna.__file__),
                                                    sys.version.split()[0]))


if __name__ == "__main__":
    main()
