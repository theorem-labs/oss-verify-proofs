"""The launcher's compile command (launch/command.bzl): the launcher action's arguments are those that the file gives,
and so is its environment, the shared pool's epoch aside; the rule takes them from that file and from no other; BUCK
builds the launcher from launch/launch.c; and each value reads from its line alone as a shell script reads it.

The rule's implementation and the build file run here in Python, as test_rule_inputs.py runs the rules."""
import ast
import json
import pathlib
import re
import sys
import types
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from rule_graph import NAME, ROCQ_DEFS, _Module  # noqa: E402
from test_rule_inputs import ISO, ROOT, Actions, Bzl, Label, source  # noqa: E402

PACKAGE = "buck2/rules/rocq"
BUILD = PACKAGE + "/BUCK"
COMMAND = PACKAGE + "/launch/command.bzl"
SOURCE = "launch/launch.c"
OUT = "buck-out/%s/art/root/%s/__launch__/" % (ISO, PACKAGE)
IMPL = "_rocq_static_program_impl"
# A value for each constant that the rule loads, which the file does not hold: the action must follow each. The rule
# loads no LAUNCH_OUTPUT, so the comparison of the arguments alone holds that one.
MOVED = {"LAUNCH_CC": "/planted/cc", "LAUNCH_FLAGS": ["-planted"], "LAUNCH_PATH": "/planted"}


def command(root):
    """{name: value} of COMMAND as a shell script reads it: the JSON after `NAME = ` on the name's line."""
    return {name: json.loads(value)
            for name, value in re.findall(r"^(\w+) = (.*)$", (root / COMMAND).read_text(), re.MULTILINE)}


def action(root, moved=None):
    """(arguments, environment) of the launcher's action, where COMMAND gives moved's values in place of its own."""
    bzl = Bzl(root)
    bzl.module(root / COMMAND).update(moved or {})
    analysis, label = types.SimpleNamespace(runs=[], writes=[], copies={}), Label("root", PACKAGE, "launch")
    bzl.module(root / ROCQ_DEFS)[IMPL](types.SimpleNamespace(
        label=label, actions=Actions(analysis, label), attrs=types.SimpleNamespace(src=source(PACKAGE, SOURCE))))
    (run,) = analysis.runs
    return run.cmd.strings(ISO), run.env


def launcher_src(bzl):
    """The src that BUILD gives the target `launch` in bzl's tree, None where it declares none."""
    root, declared = bzl.cells["root"], {}
    with mock.patch.dict(bzl.module(root / ROCQ_DEFS),
                         _rocq_static_program=lambda name, src, **kw: declared.update({name: src})):
        bzl.module(root / BUILD)
    return declared.get("launch")


def constant_files(root):
    """Each file but COMMAND whose constants the rule's implementation loads, else the rule's own file."""
    rule = Bzl(root).module(root / ROCQ_DEFS)
    loads = _Module(ROCQ_DEFS, ast.parse((root / ROCQ_DEFS).read_text())).loads
    return sorted({loads[n][0] for n in rule[IMPL].__code__.co_names if n in loads and not callable(rule[n])}
                  - {COMMAND}) or [ROCQ_DEFS]


def differs(what, found, given):
    return "the launcher's %s: %s, and %s gives %s" % (what, found, COMMAND, given)


def findings(root):
    """Each way in which the launcher of the tree at root is not the one that COMMAND and SOURCE give."""
    held = command(root)
    argv, env = action(root)
    given = [held["LAUNCH_CC"], *held["LAUNCH_FLAGS"], "-o", OUT + held["LAUNCH_OUTPUT"], PACKAGE + "/" + SOURCE]
    own, given_env = {k: env[k] for k in sorted(env) if k != NAME}, {"PATH": held["LAUNCH_PATH"]}
    out = []
    if argv != given:
        out.append(differs("arguments", argv, given))
    if own != given_env:
        out.append(differs("environment", own, given_env))
    out += ["the rule takes %s from %s, not from %s" % (name, ", ".join(constant_files(root)), COMMAND)
            for name, value in MOVED.items() if action(root, {name: value}) == (argv, env)]
    src = launcher_src(Bzl(root))
    if src != SOURCE:
        out.append("%s builds the launcher from %s, not from %s" % (BUILD, src, SOURCE))
    return out


class LaunchCommand(unittest.TestCase):
    def test_the_tree_s_launcher_is_the_one_that_the_file_gives(self):
        self.assertEqual(findings(ROOT), [])


if __name__ == "__main__":
    unittest.main()
