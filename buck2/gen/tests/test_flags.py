"""Tests of projects.py, the generator of each project's build file, against the option of Theorem's fork of Rocq that
skips the kernel's check of a proof at Qed, in a dune file's flags, over test_projects' copy of oft's fixture tree.
"""

import json
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from test_projects import ROOT, TOOLS, cli, copy, projects, texts, units_of  # noqa: E402


def unit_check():
    """buck2/rules/rocq/unit_check.py, the unit check's driver, whose guard_flags is its flag guard."""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "unit_check", os.path.join(ROOT, "buck2", "rules", "rocq", "unit_check.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Flags(unittest.TestCase):
    """The option in a dune file's flags: a template that gives it stops the generator, and the unit check refuses it
    where it reaches a compile; a committed dune file's flags reach no build file."""

    def test_a_planted_block_comment_in_a_template_s_flags_fails_naming_the_file(self):
        with copy() as t, tempfile.TemporaryDirectory() as tmp:
            tools = os.path.join(tmp, "tools")
            shutil.copytree(os.path.join(TOOLS, "oft"), os.path.join(tools, "oft"),
                            ignore=shutil.ignore_patterns("tests", "__pycache__"))
            tmpl = os.path.join(tools, "oft", "templates", "harness-dune.tmpl")
            with open(tmpl) as f:
                text = f.read()
            with open(tmpl, "w") as f:
                f.write(text.replace("(theories $theories)",
                                     "(theories $theories)\n (flags #| -skip-qed-typecheck |#)"))
            r = cli("--root", t.root, "--tools", tools)
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("projects/json/fuzzer-parse_bjdata/dune: #|: dune reads no block comment", r.stderr)
            self.assertFalse(os.path.lexists(t.path("projects", "json", "BUCK")))

    def test_each_form_of_skip_qed_in_a_template_s_flags_stops_the_generator_and_the_unit_check_refuses_it(self):
        """A template whose stanza gives flags stops the generator, naming the file and the field, since dune.py
        allowlists no flag; and were a form to reach a compile, as defs.bzl lays its arguments (the stanza's flags, the
        toolchain's declared ones of flags.bzl, DUNE_NATIVE_FLAGS), the unit check's flag guard refuses it there."""
        import dune
        from oft import check
        guard = unit_check()
        native = projects._assigned(os.path.join(ROOT, "buck2", "rules", "rocq", "defs.bzl"), "DUNE_NATIVE_FLAGS")
        declared_by = projects._assigned(os.path.join(ROOT, "buck2", "toolchains", "rocq", "flags.bzl"),
                                         "DECLARED_FLAGS")
        with copy() as t, tempfile.TemporaryDirectory() as tmp:
            image = units_of(texts(t.root)["projects/json/BUCK"])["fuzzer-parse_bjdata"]["image"]
            declared = declared_by.get("toolchains//rocq:checker-" + image.split("@sha256:")[1][:8], [])
            tools = os.path.join(tmp, "tools")
            shutil.copytree(os.path.join(TOOLS, "oft"), os.path.join(tools, "oft"),
                            ignore=shutil.ignore_patterns("tests", "__pycache__"))
            tmpl = os.path.join(tools, "oft", "templates", "harness-dune.tmpl")
            with open(tmpl) as f:
                text = f.read()
            for form, words in (("-skip-qed-typecheck", ["-skip-qed-typecheck"]),
                                ('-set "Skip Qed Typecheck"', ["-set", "Skip Qed Typecheck"]),
                                ('-set "Skip Qed Typecheck=yes"', ["-set", "Skip Qed Typecheck=yes"]),
                                ('-set " Skip  Qed Typecheck=yes"', ["-set", " Skip  Qed Typecheck=yes"])):
                with self.subTest(form):
                    with open(tmpl, "w") as f:
                        f.write(text.replace("(theories $theories)",
                                             "(theories $theories)\n (flags :standard %s)" % form))
                    r = cli("--root", t.root, "--tools", tools)
                    self.assertNotEqual(r.returncode, 0)
                    self.assertIn("projects/json/fuzzer-parse_bjdata/dune: rocq.theory: the field (flags ...) holds "
                                  ":standard", r.stderr)
                    self.assertFalse(os.path.lexists(t.path("projects", "json", "BUCK")))
                    out = os.path.join(tmp, "Statements.v.flags")
                    with open(out, "w") as f:
                        json.dump(dune.STANDARD_FLAGS + words + declared + native
                                  + ["-R", "src/L", "L", "src/L/Statements.v"], f)
                    _, refused = guard.guard_flags(check, {"L/Statements.vo": "Statements.vo"},
                                                   {"L/Statements.v": out}, declared)
                    self.assertEqual(refused, ["FAIL L/Statements.v: Buck2 compiled it with " + " ".join(words)])

    def test_a_hand_edit_of_a_committed_unit_dune_file_s_flags_changes_no_build_file(self):
        """Each theory's flags come from the dune texts that oft generate renders from the templates and
        dependencies.py, never from the committed dune files, so an edit of one changes no compile's arguments."""
        with copy() as t:
            before = texts(t.root)
            forms = ["#| -skip-qed-typecheck |#", ":standard -skip-qed-typecheck",
                     ':standard -set "Skip Qed Typecheck"']
            edited = []
            for top, _, names in os.walk(t.path("projects")):
                if "dune" in names:
                    path = os.path.join(top, "dune")
                    with open(path) as f:
                        text = f.read()
                    if "\n (theories" in text:
                        form = forms[len(edited) % len(forms)]
                        with open(path, "w") as f:
                            f.write(text.replace("\n (theories", "\n (flags %s)\n (theories" % form, 1))
                        edited.append(os.path.relpath(path, t.root))
            self.assertIn("projects/json/fuzzer-parse_bjdata/dune", edited)
            self.assertEqual(texts(t.root), before)


if __name__ == "__main__":
    unittest.main()
