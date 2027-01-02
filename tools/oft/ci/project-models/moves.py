"""moves.py OLD_DIR NEW_DIR pins|archives FILES: which pins the step from an older commit to a newer one moves.

OLD_DIR and NEW_DIR hold the files of the two commits that FILES names, a JSON list of git pathspecs, each at its path
and with its git mode. The answer is one line of canonical JSON, which holds FILES as `files`, the list of what a check
that takes the answer may read (listed.py):

  pins      checker_moved: images.checker of release.yaml, the record of its build or rocq.version differs;
            runner_moved: images.runner differs; tests_moved: tests_image of Buck2's local configuration differs;
            projects_moved: each project and each <project>/<fuzz target> whose own checker, or its record, differs;
            objects: the git object id in the newer commit of each input of an image build, null where it has none
  archives  pins: the pin of each available project's binary archive in the newer commit; kept: whether the older
            commit pins the same one

A pin of a file that either commit lacks, or that cannot be read, counts as moved: the check that takes the answer then
holds the pin to every rule, and names a file of the newer commit that it cannot read.
"""
import hashlib
import importlib.util
import json
import os
import stat
import sys

import yaml

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path[:0] = [TOOLS, os.path.join(TOOLS, "publish")]
import release_pins  # noqa: E402
from oft import model, unitmodel  # noqa: E402

BUILT_FROM = ("buck2/python/image", "tests/toy", "toolchain/runner.Dockerfile")


def program(path):
    """The module of a program whose file name no import statement can hold."""
    spec = importlib.util.spec_from_file_location(os.path.basename(path)[:-3].replace("-", "_"), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


projects = program(os.path.join(TOOLS, "oft/ci/model-projects.py"))
tests_image = program(os.path.join(HERE, "tests-image.py"))


def object_id(path):
    """The git object id of the file, link or folder at path, or None where there is none."""
    if not os.path.lexists(path):
        return None
    return _entry(path)[1].hex()


def _entry(path):
    mode = os.lstat(path).st_mode
    if stat.S_ISDIR(mode):
        kind, git_mode, rows = b"tree", b"40000", []
        for name in os.listdir(os.fsencode(path)):
            child_mode, oid = _entry(os.path.join(os.fsencode(path), name))
            # git orders a tree's entries as if each folder's name ended with a slash
            rows.append((name + b"/" if child_mode == b"40000" else name, b"%s %s\0%s" % (child_mode, name, oid)))
        data = b"".join(row for _, row in sorted(rows))
    else:
        kind = b"blob"
        if stat.S_ISLNK(mode):
            git_mode, data = b"120000", os.fsencode(os.readlink(path))
        else:
            git_mode = b"100755" if mode & stat.S_IXUSR else b"100644"
            with open(path, "rb") as f:
                data = f.read()
    return git_mode, hashlib.sha1(b"%s %d\0" % (kind, len(data)) + data).digest()


def _moved(old, new, read):
    """Whether read gives two answers for the folders old and new, or none for one of them."""
    try:
        return read(old) != read(new)
    except (AttributeError, KeyError, TypeError, ValueError, yaml.YAMLError, tests_image.Refused):
        return True


def _text(root, rel):
    text = model.read_text(root, rel)
    if text is None:
        raise ValueError("%s is absent or unreadable" % rel)
    return text


def _release(root):
    return yaml.safe_load(_text(root, "release.yaml"))


def _checker(root):
    data = _release(root)
    return str(data["images"]["checker"]), data["images"].get("checker_build"), (data.get("rocq") or {}).get("version")


def _own_checker(rel):
    harness = projects.owner(rel)[1]
    return lambda root: projects.checker(unitmodel.blocks(model.read_text(root, rel), rel, harness=harness).get("images"))


def pins(old, new):
    return {"checker_moved": _moved(old, new, _checker),
            "runner_moved": _moved(old, new, lambda root: str(_release(root)["images"]["runner"])),
            "tests_moved": _moved(old, new, lambda root: tests_image.value_of(_text(root, tests_image.LOCAL))),
            "projects_moved": sorted(projects.owner(rel)[0] for rel in projects.every_file(new)
                                     if _moved(old, new, _own_checker(rel))),
            "objects": {path: object_id(os.path.join(new, path)) for path in BUILT_FROM}}


def bin_pins(root):
    """{project: the pin of its binary archive} of each available project of the tree at root, None for a project.yaml
    that cannot be read or whose assets pin none."""
    found, folder = {}, os.path.join(root, "projects")
    for project in sorted(os.listdir(folder)) if os.path.isdir(folder) else []:
        try:
            data = yaml.load(_text(root, "projects/%s/project.yaml" % project), Loader=yaml.CSafeLoader)
            if data.get("status") == "available" and "assets" in data:
                found[project] = {key: data["assets"]["bin"][key] for key in release_pins.ASSET_PIN_FIELDS}
        except (AttributeError, KeyError, TypeError, ValueError, yaml.YAMLError):
            found[project] = None
    return found


def archives(old, new):
    before, now = bin_pins(old), bin_pins(new)
    return {"pins": {project: pin for project, pin in now.items() if pin},
            "kept": {project: pin is not None and pin == before.get(project) for project, pin in now.items()}}


def read_moves(old, new, which, files):
    return {**{"pins": pins, "archives": archives}[which](old, new), "files": files}


if __name__ == "__main__":
    if len(sys.argv) != 5 or sys.argv[3] not in ("pins", "archives"):
        sys.exit("usage: moves.py OLD_DIR NEW_DIR pins|archives FILES")
    print(json.dumps(read_moves(*sys.argv[1:4], json.loads(sys.argv[4])), sort_keys=True, separators=(",", ":")))
