# SPDX-License-Identifier: MIT
"""Write OUT, a fixed marker, where HARNESS, a fuzz target's harness.yaml, pins IMAGE as its checker (its line
`  checker: <image>` under the top-level key `images`); else exit 1, naming both. The toolchain image's Python holds no
YAML library, so the line is read as harness.yaml writes it.

usage: checker_pin.py HARNESS IMAGE OUT
"""
import re
import sys

MARKER = b"pinned\n"
TOP = re.compile(r"([A-Za-z_][A-Za-z0-9_-]*):")
CHECKER = re.compile(r"[ \t]+checker:[ \t]*(\S+)[ \t]*$")


def pinned(text):
    """The image of the checker line in text's top-level block `images`, or None."""
    block = None
    for line in text.splitlines():
        top = TOP.match(line)
        if top:
            block = top.group(1)
        elif block == "images":
            m = CHECKER.match(line)
            if m:
                return m.group(1)
    return None


def main(argv):
    if len(argv) != 3:
        sys.exit("usage: checker_pin.py HARNESS IMAGE OUT")
    harness, image, out = argv
    with open(harness, encoding="utf-8") as f:
        pin = pinned(f.read())
    if pin != image:
        sys.exit("checker_pin.py: %s pins %s as images.checker, and the toolchain is the image %s"
                 % (harness, pin or "no image", image))
    with open(out, "wb") as f:
        f.write(MARKER)


if __name__ == "__main__":
    main(sys.argv[1:])
