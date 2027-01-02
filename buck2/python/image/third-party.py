"""third-party.py list|check: the third-party Python that python3 finds in the image, each entry of a folder of its path
for third-party packages (one named dist-packages or site-packages) that is a module, a package or a .pth file, which
can put a folder on the path or run code at each start of python3.  A __pycache__ folder holds bytecode and is no
package, though its name is an identifier, and dpkg -S names no package that holds it.

`list` prints each one's path, one a line, for the Dockerfile's apt step to remove the packages that hold them.
`check` exits 1 naming each, for the image's check, which runs it as an action runs python3, and says so where it finds
none.  The Dockerfile binds this file into both steps, so they hold one rule."""
import inspect
import os
import sys


def found():
    out = []
    for folder in sys.path:
        if os.path.basename(folder) not in ("dist-packages", "site-packages") or not os.path.isdir(folder):
            continue
        for entry in sorted(os.listdir(folder)):
            path = os.path.join(folder, entry)
            if (os.path.isdir(path) and entry.isidentifier() and entry != "__pycache__" or
                    os.path.isfile(path) and (inspect.getmodulename(entry) or entry.endswith(".pth"))):
                out.append(path)
    return out


def main(argv):
    if argv == ["list"]:
        for path in found():
            print(path)
        return 0
    if argv == ["check"]:
        left = found()
        if left:
            print("python3 finds third-party Python: " + ", ".join(left), file=sys.stderr)
            return 1
        print("python3 finds no third-party module, package or .pth file")
        return 0
    print("usage: third-party.py list|check", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
