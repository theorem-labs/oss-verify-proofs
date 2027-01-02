#!/usr/bin/env python3
"""Makes the environment of a tool test action: a venv written by hand, since the checker image has no pip
(toolchain/checker.Dockerfile:74), with no venv module either.

usage: make_env.py --python PATH --out OUT WHEEL...

OUT/bin/python3 is a copy of the interpreter at PATH, and OUT/pyvenv.cfg names that interpreter's own folder as its
home, with include-system-site-packages = false, so that no package of the image's Python is found. Each WHEEL is
unpacked with zipfile into OUT/lib/pythonX.Y/site-packages, its .data/purelib and .data/platlib there too and its
.data/scripts into OUT/bin. Each wheel's tags must be for CPython X.Y on x86-64 Linux, no member may be absolute, hold
`..` or be a link, and no package may have two wheels: these are the checks of buck2/rules/rocq/pydeps.py, repeated
here since a checker file must not depend on buck2/python/. Nothing is written before every wheel passes them. OUT
holds no timestamp, no compiled file and no path of the worker, and each file's mode is fixed, so two runs give equal
bytes.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import zipfile

LINK = 0o120000


def normal(name):
    return re.sub(r"[-_.]+", "_", name).lower()


def tags_fit(filename, python):
    """Whether the wheel's tags (PEP 427 file name) are for CPython python on x86-64 Linux."""
    parts = filename[:-len(".whl")].split("-")
    if len(parts) not in (5, 6):
        return False
    py, abi, plat = parts[-3:]
    major, minor = python.split(".")
    cp = "cp%s%s" % (major, minor)
    abis = abi.split(".")

    def python_fits(tag):
        if tag in (cp, "py" + major, "py%s%s" % (major, minor)):
            return True
        older = re.fullmatch(r"cp%s(\d+)" % major, tag)
        return bool(older) and "abi3" in abis and int(older.group(1)) <= int(minor)

    return (any(python_fits(t) for t in py.split("."))
            and all(t in (cp, "abi3", "none") for t in abis)
            and all(t == "any" or re.fullmatch(r"manylinux[0-9a-z_]*_x86_64", t) for t in plat.split(".")))


def placed(name, site):
    """The path under OUT and the mode of the wheel member name, or None for a member that no environment holds."""
    parts = name.split("/")
    if not parts[0].endswith(".data"):
        return os.path.join(site, *parts), 0o644
    if len(parts) > 2 and parts[1] in ("purelib", "platlib"):
        return os.path.join(site, *parts[2:]), 0o644
    if len(parts) > 2 and parts[1] == "scripts":
        return os.path.join("bin", *parts[2:]), 0o755
    return None


def main():
    p = argparse.ArgumentParser(prog="make_env.py")
    p.add_argument("--python", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("wheels", nargs="*")
    a = p.parse_args()
    version = subprocess.run([a.python, "-I", "-S", "-c", "import sys; print('%d.%d.%d' % sys.version_info[:3])"],
                             capture_output=True, text=True, check=True).stdout.strip()
    python = ".".join(version.split(".")[:2])
    site = os.path.join("lib", "python" + python, "site-packages")
    unpacked, seen = [], {}
    for wheel in a.wheels:
        filename = os.path.basename(wheel)
        if not filename.endswith(".whl") or not tags_fit(filename, python):
            sys.exit("make_env.py: %s is no wheel for CPython %s on x86-64 Linux" % (filename, python))
        owner = normal(filename.split("-")[0])
        if owner in seen:
            sys.exit("make_env.py: %s has two wheels, %s and %s" % (owner, seen[owner], filename))
        seen[owner] = filename
        with zipfile.ZipFile(wheel) as z:
            members = []
            for info in z.infolist():
                name = info.filename
                if name.startswith("/") or ".." in name.split("/") or (info.external_attr >> 16) & 0o170000 == LINK:
                    sys.exit("make_env.py: %s holds the member %r" % (filename, name))
                if info.is_dir():
                    continue
                target = placed(name, site)
                if target is None:
                    sys.exit("make_env.py: %s holds the member %r, which no environment holds" % (filename, name))
                members.append((info, *target))
        unpacked.append((wheel, members))
    real = os.path.realpath(a.python)
    os.makedirs(os.path.join(a.out, "bin"))
    os.makedirs(os.path.join(a.out, site))
    shutil.copyfile(real, os.path.join(a.out, "bin", "python3"))
    os.chmod(os.path.join(a.out, "bin", "python3"), 0o755)
    with open(os.path.join(a.out, "pyvenv.cfg"), "w") as f:
        f.write("home = %s\ninclude-system-site-packages = false\nversion = %s\n" % (os.path.dirname(real), version))
    os.chmod(os.path.join(a.out, "pyvenv.cfg"), 0o644)
    for wheel, members in unpacked:
        with zipfile.ZipFile(wheel) as z:
            for info, rel, mode in members:
                path = os.path.join(a.out, rel)
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with z.open(info) as src, open(path, "wb") as dst:
                    shutil.copyfileobj(src, dst)
                os.chmod(path, mode)


if __name__ == "__main__":
    main()
