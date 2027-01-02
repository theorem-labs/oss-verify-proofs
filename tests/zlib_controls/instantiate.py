# SPDX-License-Identifier: MIT
"""Write TEMPLATE, a template of tests/zlib, to OUT with each @LIBRARY@ replaced by NAMESPACE: the bytes that
tests/zlib/check.sh's `sed "s/@LIBRARY@/$namespace/g"` writes for a namespace of letters, digits, `_` and `.`, the
only characters that its sed reads from the library's dune file.

usage: instantiate.py NAMESPACE TEMPLATE OUT
"""
import sys

PLACEHOLDER = b"@LIBRARY@"


def main(argv):
    if len(argv) != 3:
        sys.exit("usage: instantiate.py NAMESPACE TEMPLATE OUT")
    namespace, template, out = argv
    with open(template, "rb") as f:
        text = f.read()
    with open(out, "wb") as f:
        f.write(text.replace(PLACEHOLDER, namespace.encode()))


if __name__ == "__main__":
    main(sys.argv[1:])
