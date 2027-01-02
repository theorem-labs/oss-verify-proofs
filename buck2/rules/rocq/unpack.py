#!/usr/bin/env python3
"""Unpacks a pinned binary archive (a .tar.zst) into a folder, as `oft fetch` unpacks it.

usage: unpack.py --archive FILE --out DIR -- ZSTD...

ZSTD is the image's zstd as the action starts it: it decompresses the archive to a pipe, which tarfile reads with its
`data` filter, so that no member is absolute, leaves DIR or links outside it. The image's Python has no zstd module.
"""

import argparse
import os
import subprocess
import sys
import tarfile


def main():
    argv = sys.argv[1:]
    if "--" not in argv:
        sys.exit("unpack.py: no zstd command after --")
    split = argv.index("--")
    p = argparse.ArgumentParser(prog="unpack.py")
    p.add_argument("--archive", required=True)
    p.add_argument("--out", required=True)
    a = p.parse_args(argv[:split])
    os.makedirs(a.out, exist_ok=True)
    dec = subprocess.Popen(argv[split + 1:] + ["-dc", "--", a.archive], stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=dec.stdout, mode="r|") as tf:
            count = 0
            for member in tf:
                tf.extract(member, a.out, filter="data")
                count += 1
    finally:
        dec.stdout.close()
        status = dec.wait()
    if status != 0:
        sys.exit("unpack.py: zstd exited %d" % status)
    print("unpacked %d members" % count)


if __name__ == "__main__":
    main()
