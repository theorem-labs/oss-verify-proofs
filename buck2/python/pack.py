#!/usr/bin/env python3
"""The command of a pack action (buck2/python/defs.bzl's ossv_py_pack), run by the image's python3: one tar archive of
a set of files that test actions lay, written by the archive function of the module at ARCHIVER, run_inputs.py, the
writer of a run's base and head archives, so that the archive's bytes depend only on its files' paths, bytes and modes.
A set can hold more bytes than an action's memory should, so the files go through that function one at a time.

usage: pack.py --archiver ARCHIVER --root DIR --list FILE --out OUT

FILE lists the set's paths, one a line, each a regular file under DIR at that path. A file that its owner may run is a
member of mode 755 and any other of mode 644, as git holds a file's mode. run_test.py's --pack unpacks the archive
into a test's tree with the image's tar."""

import argparse
import importlib.util
import io
import os
import stat
import sys
import tarfile


def file_of(root, path):
    """(git mode, bytes) of the file path under root."""
    full = os.path.join(root, path)
    mode = os.stat(full).st_mode
    if not stat.S_ISREG(mode):
        raise ValueError("%s: no regular file" % path)
    with open(full, "rb") as f:
        return "100755" if mode & stat.S_IXUSR else "100644", f.read()


def write_pack(out, root, paths, archiver):
    """Write to out the bytes of archiver.archive over the files of paths under root, with one file in memory at a time.
    A tar archive is its members in turn, each its headers and its data in whole blocks, then two blocks of zeros and
    zeros up to a whole record, so each member's part is the same in the archive of its file alone."""
    size = 0
    for path in sorted(paths):
        alone = archiver.archive({path: file_of(root, path)})
        with tarfile.open(fileobj=io.BytesIO(alone), mode="r:") as t:
            member = t.next()
        end = member.offset_data + -(-member.size // tarfile.BLOCKSIZE) * tarfile.BLOCKSIZE
        out.write(alone[:end])
        size += end
    size += out.write(bytes(2 * tarfile.BLOCKSIZE))
    out.write(bytes(-size % tarfile.RECORDSIZE))


def main(argv):
    p = argparse.ArgumentParser(prog="pack.py", allow_abbrev=False)
    p.add_argument("--archiver", required=True)
    p.add_argument("--root", required=True)
    p.add_argument("--list", required=True)
    p.add_argument("--out", required=True)
    args = p.parse_args(argv)
    spec = importlib.util.spec_from_file_location("run_inputs", args.archiver)
    archiver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(archiver)
    with open(args.list, encoding="utf-8") as f:
        paths = f.read().splitlines()
    try:
        with open(args.out, "wb") as f:
            write_pack(f, args.root, paths, archiver)
    except (OSError, ValueError) as e:
        print("pack.py: %s" % e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
