"""Runs a registered generator (buck2/gen/generators.bzl) under Python's audit hooks, so that it loads and runs only its
code: the comparison of the generated files in CI (buck2/internal/ci/compare.py) and the check actions of
generators_audit (golden.bzl) run each generator through it, and the second build's render
(buck2/internal/ci/second_render.py) the projects' generator.

    python3 -I -B buck2/gen/audit.py --root ROOT --generator PATH --code FILE --data DATA [--writes]
        [--input FILE]... [--wheels DIR]... [--record FILE] -- ARG...

ROOT is the generator's own checkout and PATH the generator's path from it. --code FILE names its code, a path from ROOT
a line, the files that its registration's entries of buck2/checker_files.bzl give (checker_files.code). DATA is the
tree that it renders, and each --input FILE a file that the caller gives it as data, such as the tree's tracked paths.
It runs the generator as __main__ with ARG..., each DIR first on sys.path, and with the hook (install) fails at the
first event that loads or runs anything but the generator's code, the interpreter's own library or a file of a DIR, the
wheels that the base pins by hash:
- `open` of any other file, but for reading a file under DATA or an input, the data that the generator parses, and, with
  --writes, for writing a file under DATA;
- `compile` of a file that is not one of those, or of a string: only the import system and runpy compile a file by its
  own path, so a compile from anywhere else is of a string, which passes only where `ast` makes it (ast.parse and
  ast.literal_eval, which run nothing) or `collections` or `dataclasses` builds it from its own text;
- `exec` of code from a file that is not one of those, or of a string, but where `collections` or `dataclasses` runs
  its own;
- `marshal.loads` but from the import system, and `code.__new__`, which make code of any bytes under any file's name;
- every start of a program (subprocess.Popen, os.system, os.exec*, os.posix_spawn, os.spawn*, os.fork) and every
  `pickle.find_class` and `ctypes.dlopen`.
At such an event it writes `audit: <event>: <file or program>` to stderr and exits 3 at once, so that no handler of the
generator can catch it; else it exits as the generator does. With --record it fails at nothing and writes to FILE, as
JSON, each file of ROOT that the run loaded or opened, so that a test holds the code to what a render loads.
"""

import argparse
import json
import os
import runpy
import site
import sys
import sysconfig

VIOLATION = 3
# The modules of the interpreter's own library whose compile or exec of a string runs their own fixed text.
OWN_TEXT = frozenset({"collections", "dataclasses"})
# The modules whose compile of a file reads the code from that file's own path, and whose marshal.loads reads a module's
# compiled file: the import system and runpy, each frozen, so named by the module of the frame that raises the event.
LOADERS = frozenset({"importlib._bootstrap", "importlib._bootstrap_external", "runpy"})
PROGRAMS = frozenset({"subprocess.Popen", "os.system", "os.exec", "os.posix_spawn", "os.spawn", "os.fork",
                      "pickle.find_class", "ctypes.dlopen"})
CODE_MAKERS = frozenset({"marshal.loads", "marshal.load", "code.__new__"})
_WRITE_FLAGS = os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND


def _real(path):
    return os.path.realpath(os.fsdecode(path))


def _source(path):
    """The source file of a compiled module's path under a __pycache__ folder, else path itself."""
    folder, name = os.path.split(path)
    if os.path.basename(folder) != "__pycache__" or not name.endswith(".pyc"):
        return path
    return os.path.join(os.path.dirname(folder), name.split(".", 1)[0] + ".py")


def _under(path, folders):
    return any(path == f or path.startswith(f + os.sep) for f in folders)


def _raiser():
    """The module of the frame that raised the event."""
    return sys._getframe(2).f_globals.get("__name__", "")


def _caller():
    """The module of the innermost frame below the hook that runs no frozen import machinery."""
    frame = sys._getframe(2)
    while frame is not None and frame.f_code.co_filename.startswith("<frozen"):
        frame = frame.f_back
    return frame.f_globals.get("__name__", "") if frame is not None else ""


def read_code(path):
    with open(path, encoding="utf-8") as f:
        return [line for line in f.read().splitlines() if line]


class Audit:
    """The hook of one generator's run: code, the real paths of its code from root; library, the interpreter's own
    library, excluding installed packages unless wheels admits them; data, the tree that it renders. With record, it
    fails at nothing and keeps each file of root that the run opened or ran."""

    def __init__(self, root, code, data, wheels=(), inputs=(), writes=False, record=False, paths=None):
        self.root = _real(root)
        self.code = {_real(os.path.join(root, p)) for p in code}
        paths = sysconfig.get_paths() if paths is None else paths
        self.library = sorted({_real(paths[k]) for k in ("stdlib", "platstdlib")}
                              | {_real(os.path.dirname(os.__file__))})
        self.packages = sorted({_real(paths[k]) for k in ("purelib", "platlib")}
                               | {_real(p) for p in site.getsitepackages()}
                               | {_real(site.getusersitepackages())}
                               | {_real(os.path.join(lib, name)) for lib in self.library
                                  for name in ("site-packages", "dist-packages")}
                               | {_real(os.path.join(os.path.dirname(lib), "python3", "dist-packages"))
                                  for lib in self.library})
        self.wheels = [_real(w) for w in wheels]
        self.data = _real(data)
        # The audit's own file, which a traceback of the generator reads for its frames.
        self.inputs = {_real(p) for p in inputs} | {_real(__file__)}
        self.writes = writes
        self.record = record
        self.loaded = set()

    def allowed(self, path):
        path = _real(_source(_real(path)))
        # An installed package is not stdlib even when its root lies inside a library directory.
        if _under(path, self.packages):
            return _under(path, self.wheels)
        if path in self.code:
            self.loaded.add(path)
            return True
        if _under(path, [self.root]):
            if os.path.isfile(path):
                self.loaded.add(path)
            return False
        return _under(path, self.library + self.wheels)

    def fail(self, event, what):
        if self.record:
            return
        os.write(2, ("audit: %s: %s\n" % (event, what)).encode("utf-8", "backslashreplace"))
        os._exit(VIOLATION)

    def __call__(self, event, args):
        if event == "open":
            self._open(*args[:3])
        elif event == "import":
            filename = args[1]
            if self._file(filename) and not self.allowed(filename):
                self.fail(event, os.fsdecode(filename))
        elif event == "compile":
            filename = args[1] if len(args) > 1 else None
            caller = _caller()
            if caller == "ast" or caller in OWN_TEXT and not self._file(filename):
                return
            if not (self._file(filename) and _raiser() in LOADERS and self.allowed(filename)):
                self.fail(event, os.fsdecode(filename) if self._file(filename) else "a string")
        elif event == "exec":
            filename = getattr(args[0], "co_filename", "")
            if filename.startswith("<frozen") or not self._file(filename) and _caller() in OWN_TEXT:
                return
            if not (self._file(filename) and self.allowed(filename)):
                self.fail(event, filename)
        elif event in CODE_MAKERS:
            if not (event.startswith("marshal.") and _raiser() in LOADERS):
                self.fail(event, _caller())
        elif event in PROGRAMS:
            words = [x for a in args[:2] for x in (a if isinstance(a, (list, tuple)) else [a])
                     if isinstance(x, (str, bytes, os.PathLike))]
            self.fail(event, " ".join(os.fsdecode(x) for x in words) or event)

    @staticmethod
    def _file(name):
        """Whether name is a file's path, not a string's name such as <string>."""
        return isinstance(name, (str, bytes, os.PathLike)) and not os.fsdecode(name).startswith("<")

    def _open(self, path, mode=None, flags=0):
        if not isinstance(path, (str, bytes, os.PathLike)):
            return
        writes = (isinstance(mode, str) and any(c in mode for c in "wax+")) or bool((flags or 0) & _WRITE_FLAGS)
        # A read of no file reads nothing and a read of a folder names its files alone; os.open names a file below a
        # folder's descriptor by its name alone, as shutil.rmtree does, which the hook cannot resolve, and a compile or
        # an exec shows any load of what such a read gives.
        if not writes and (not os.path.lexists(path) or os.path.isdir(path)):
            return
        if self.allowed(path):
            if writes:
                self.fail("open for writing", os.fsdecode(path))
            return
        real = _real(path)
        if _under(real, [self.data]) and (not writes or self.writes) or real in self.inputs and not writes:
            return
        self.fail("open for writing" if writes else "open", os.fsdecode(path))


def install(root, code, data, wheels=(), inputs=(), writes=False, record=False):
    """Installs the audit of a generator in the checkout at root whose code is code (paths from root) over the tree
    data, with the inputs that the caller gives and, with writes, writes under data; gives the hook."""
    hook = Audit(root, code, data, wheels, inputs, writes, record)
    sys.addaudithook(hook)
    return hook


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    split = argv.index("--") if "--" in argv else len(argv)
    a = argparse.ArgumentParser(prog="audit.py", description=__doc__.split("\n\n")[0])
    a.add_argument("--root", required=True, help="the generator's own checkout")
    a.add_argument("--generator", required=True, help="the generator's path from ROOT")
    a.add_argument("--code", required=True, help="the generator's code, a path from ROOT a line")
    a.add_argument("--data", required=True, help="the tree that the generator renders")
    a.add_argument("--writes", action="store_true", help="let the generator write files under DATA")
    a.add_argument("--wheels", action="append", default=[], help="a folder of the wheels that the base pins by hash")
    a.add_argument("--input", action="append", default=[], help="a file that the generator may read as data")
    a.add_argument("--record", help="write each file of ROOT that the run loaded or opened, as JSON, and fail nothing")
    args = a.parse_args(argv[:split])
    script = os.path.join(args.root, args.generator)
    code = read_code(args.code)
    if args.generator not in code:
        a.error("%s is not in its own code, %s" % (args.generator, args.code))
    hook = install(args.root, code, args.data, args.wheels, args.input, args.writes, bool(args.record))
    sys.path[:0] = args.wheels
    sys.argv = [script] + argv[split + 1:]
    status = 0
    try:
        runpy.run_path(script, run_name="__main__")
    except SystemExit as e:
        status = e.code
    if args.record:
        root = hook.root + os.sep
        with open(args.record, "w", encoding="utf-8") as f:
            json.dump(sorted(p[len(root):] for p in hook.loaded), f)
    return status


if __name__ == "__main__":
    sys.exit(main())
