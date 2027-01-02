#!/usr/bin/env python3
"""The normal form of Rocq files: what a unit's key reads of a Statements.v, without its comments and layout.

usage: statement_code.py --tools DIR --pydeps DIR SRC OUT
       statement_code.py --tools DIR --pydeps DIR --map FILE --out DIR

Each file comes out as keys.statement_ids reads it: a file of a byte-read shape (keys.byte_read_shape) as its bytes,
and any other as the UTF-8 of rocq.code of its text, so that a comment or layout edit gives the same bytes and the
output's SHA-256 is the suffix of the file's code id. --tools is the folder that holds the tree's `oft` package and
--pydeps the folder of its wheels, since keys.py imports yaml. The second form writes each file of the JSON object FILE,
{path in --out: the file's path from FILE's own folder, or a list of that one path}, at its path in --out.
"""

import argparse
import json
import os
import sys


def normal_form(data):
    from oft import keys, rocq
    if keys.byte_read_shape(data) is not None:
        return data
    return rocq.code(data.decode("utf-8")).encode("utf-8")


def write(src, out):
    with open(src, "rb") as f:
        data = normal_form(f.read())
    os.makedirs(os.path.dirname(out) or ".", exist_ok=True)
    with open(out, "wb") as f:
        f.write(data)


def main():
    p = argparse.ArgumentParser(prog="statement_code.py")
    p.add_argument("--tools", required=True)
    p.add_argument("--pydeps", required=True)
    p.add_argument("--map")
    p.add_argument("--out")
    p.add_argument("files", nargs="*")
    a = p.parse_args()
    if (a.map is None) != (a.out is None) or len(a.files) != (0 if a.map else 2):
        p.error("give SRC OUT, or --map FILE --out DIR")
    sys.path[:0] = [a.tools, a.pydeps]
    if a.map is None:
        write(*a.files)
        return
    with open(a.map) as f:
        listed = json.load(f)
    base = os.path.dirname(a.map)
    for rel, src in sorted(listed.items()):
        if isinstance(src, list):
            [src] = src
        if os.path.isabs(rel) or ".." in rel.split("/"):
            sys.exit("statement_code.py: %s is not a path inside --out" % rel)
        write(os.path.join(base, src), os.path.join(a.out, rel))


if __name__ == "__main__":
    main()
