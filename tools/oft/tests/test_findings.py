"""findings/: the record of a library bug found while proving, the unpatched binaries it runs on, and its rules; and
the patches entries that ship a public finding's patch."""
import os
import subprocess
import sys
import tempfile
import unittest

from oft import facts, paths, rules, schema
from oft.tests.helpers import (FINDING as DIR, KEY, add_findings, recipe_built_zlib, edit, errors, port_built,
                               public_patch, tree)

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/__main__.py",
    "/tools/oft/approvals.py",
    "/tools/oft/change_ledger.py",
    "/tools/oft/check.py",
    "/tools/oft/check_run.py",
    "/tools/oft/classify.py",
    "/tools/oft/fetch.py",
    "/tools/oft/ledger.py",
    "/tools/oft/lps_impact.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/plan.py",
    "/tools/oft/prove.py",
    "/tools/oft/revisions.py",
)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/findings",
    "fixtures/tree",
)
TEST_NAMED = (
    "/oft",
    "/release.yaml",
    ".",
)


INTERNAL = "theorem-labs/oss-verify-proofs" + "-internal"

YAML = DIR + "/finding.yaml"
UNPATCHED = "findings/zlib/unpatched.yaml"
# the copied port records of zlib/checksum_fuzzer and json/fuzzer-parse_bjdata, once port_built makes them port builds
ZLIB_RECORD = "proofs/zlib/checksum_fuzzer/provenance/port/projects/zlib/"
JSON_RECORD = "proofs/json/fuzzer-parse_bjdata/provenance/port/projects/json/"


class Record(unittest.TestCase):
    def test_a_finding_loads_with_its_unit_slug_and_unpatched_binaries(self):
        with tree(render=False) as t:
            add_findings(t)
            loaded = facts.load(t.root)
            self.assertEqual(loaded.errors, [])
            self.assertEqual(sorted(loaded.findings), [KEY])
            f = loaded.findings[KEY]
            self.assertEqual((f.path, f.unit, f.slug), (DIR, "zlib/checksum_fuzzer", "stand-in-abort"))
            self.assertEqual(f.data["state"], "patched")
            self.assertEqual(loaded.unpatched["zlib"]["asset"]["file"], "zlib-unpatched-bin.tar.zst")
            h = loaded.projects["zlib"].harnesses["checksum_fuzzer"]
            self.assertEqual(h.unpatched_elf_path("asan"),
                             "projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.asan")

    def test_a_tree_with_a_finding_lints_clean(self):
        with tree() as t:
            add_findings(t)
            self.assertEqual([str(f) for f in t.lint()], [])

    def test_a_statement_the_harness_lacks(self):
        with tree(render=False) as t:
            add_findings(t)
            edit(t, YAML, lambda y: y["statements"].append("nosuch_agrees"))
            self.assertIn(YAML + ": names statement nosuch_agrees, which zlib/checksum_fuzzer does not have",
                          errors(t))

    def test_a_build_missing_from_input_or_control(self):
        for which in ("input", "control"):
            with self.subTest(which=which), tree(render=False) as t:
                add_findings(t)
                edit(t, YAML, lambda y: y[which].pop("asan"))
                self.assertIn(YAML + ": %s has no run of build asan, which asan_agrees names" % which, errors(t))

    def test_a_reported_finding_without_upstream(self):
        for state in ("reported", "public"):
            with self.subTest(state=state), tree(render=False) as t:
                add_findings(t)
                edit(t, YAML, lambda y: y.update(state=state))
                self.assertIn(YAML + ": a %s finding names its report (upstream)" % state, errors(t))

    def test_input_or_control_missing(self):
        for f in ("input.bin", "control.bin"):
            with self.subTest(f=f), tree(render=False) as t:
                add_findings(t)
                os.remove(t.path(DIR, f))
                self.assertIn(DIR + ": missing " + f, errors(t))

    def test_the_fetched_binaries_are_never_tracked(self):
        self.assertTrue(paths.ignored("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.plain"))
        self.assertFalse(paths.ignored(UNPATCHED))
        with tree(render=False) as t:
            add_findings(t)
            t.write("projects/zlib/unpatched-bin/checksum_fuzzer/checksum_fuzzer.plain", "\x7fELF stand-in")
            # and what `oft fetch --findings` unpacked before the per-project layout, in a checkout that kept it
            t.write("findings/zlib/bin/checksum_fuzzer/checksum_fuzzer.plain", "\x7fELF stand-in")
            loaded = facts.load(t.root)
            self.assertEqual(loaded.errors, [])
            self.assertEqual(sorted(loaded.findings), [KEY])

    def grow(self, t, rel, size):
        """rel, padded with x to size bytes."""
        with open(t.path(rel), "ab") as f:
            f.write(b"x" * (size - os.path.getsize(t.path(rel))))

    def test_a_finding_file_over_its_cap(self):
        """input.bin and control.bin: 1 MiB; every other file of a finding: 64 KiB.  lint's paths rule reports it, by
        its own cap (facts.CAPS), apart from the loader's schema error for the same file."""
        for rel, cap in ((DIR + "/input.bin", 1 << 20), (DIR + "/control.bin", 1 << 20),
                         (DIR + "/0001-stand-in.patch", 64 << 10), ("findings/zlib/checksum_fuzzer/series", 64 << 10)):
            with self.subTest(rel=rel), tree() as t:
                add_findings(t)
                self.grow(t, rel, cap + 1)
                self.assertIn("paths %s: %d bytes, over the %d-byte cap" % (rel, cap + 1, cap),
                              [str(f) for f in t.lint()])

    def test_the_loader_never_opens_a_symlinked_finding_file(self):
        with tree(render=False) as t:
            add_findings(t)
            path = t.path(DIR, "input.bin")
            os.remove(path)
            os.symlink("/dev/zero", path)
            tools = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
            try:
                r = subprocess.run([sys.executable, "-B", "-c",
                                    "from oft import facts; import sys; print(*facts.load(sys.argv[1]).errors, sep='\\n')",
                                    t.root], env=dict(os.environ, PYTHONPATH=os.path.dirname(tools)), capture_output=True,
                                   text=True, timeout=2)
            except subprocess.TimeoutExpired:
                self.fail("facts.load followed the /dev/zero symlink")
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn(DIR + "/input.bin: a symbolic link", r.stdout)

    def test_a_finding_yaml_with_an_alias_is_a_finding_on_that_file(self):
        """Aliases of aliases expand a finding.yaml within its cap into a document far larger than the file; the
        loader refuses any alias before it builds anything."""
        with tree() as t:
            add_findings(t)
            t.write(YAML, "a: &a [x, x]\nb: *a\n")
            self.assertIn("%s: an alias (*a) at line 2: the facts give every value once" % t.path(YAML),
                          [f.msg for f in t.lint()])


# The SHA-256 of "ran\n", of "differs\nran\n" and of nothing: what the fixture's runs print.

RAN = "f4472a14b6160e58b35bfeb710d23d240ab59402cc84bc7b5a579c7373849295"
DIFFERS = "c0595f8938f4c1b33f96d71df39e76f1dc58784e820217db6dbc0797eeecde70"
EMPTY = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
NORMAL = {"exit": 0, "stdout_sha256": RAN, "stderr_sha256": EMPTY}
ABORT = {"exit": 134, "signal": "SIGABRT", "stdout_sha256": EMPTY, "stderr_sha256": EMPTY}


def finding_errors(t, record=False):
    """The tree errors that name a finding, its series or the facts a finding constrains."""
    return [e for e in errors(t, record) if e.startswith(("findings/", "projects/zlib/project.yaml",
                                                          "projects/json/project.yaml", "release.yaml"))]


def runs(**builds):
    return {b.replace("_", "-"): dict(r) for b, r in builds.items()}


class Rules(unittest.TestCase):
    def test_the_fixture_finding_meets_every_rule(self):
        with tree(render=False) as t:
            add_findings(t)
            self.assertEqual(errors(t), [])

    def test_an_input_that_does_not_show_its_statements_false(self):
        with tree(render=False) as t:
            add_findings(t)
            edit(t, YAML, lambda y: y.update(input=runs(plain=NORMAL, asan=NORMAL, asan_ubsan=NORMAL)))
            self.assertEqual(finding_errors(t), [YAML + ": the input does not show asan_agrees false",
                                                 YAML + ": the input does not show asan_ubsan_agrees false"])

    def test_a_control_that_does_not_behave_normally(self):
        for asan in (ABORT, dict(NORMAL, stdout_sha256=DIFFERS)):
            with self.subTest(asan=asan), tree(render=False) as t:
                add_findings(t)
                edit(t, YAML, lambda y: y["control"].update(asan=asan))
                self.assertEqual(finding_errors(t), [
                    YAML + ": the control does not behave normally: it shows asan_agrees false"])

    def test_a_halts_statement(self):
        def halts(input_, control):
            return lambda y: y.update(statements=["asan_halts"], input={"asan": input_}, control={"asan": control})
        cases = [
            (ABORT, NORMAL, []),
            (dict(NORMAL, exit=77), dict(NORMAL, exit=2), []),          # asan_halts allows exits 0 and 2
            (dict(NORMAL, exit=2), NORMAL, [YAML + ": the input does not show asan_halts false"]),
            (ABORT, dict(NORMAL, exit=77), [YAML + ": the control does not behave normally: it shows asan_halts false"]),
            (ABORT, ABORT, [YAML + ": the control does not behave normally: it shows asan_halts false"]),
        ]
        for input_, control, want in cases:
            with self.subTest(input=input_, control=control), tree(render=False) as t:
                add_findings(t)
                edit(t, YAML, halts(input_, control))
                self.assertEqual(finding_errors(t), want)

    def test_a_pruned_finding_shows_no_statement_false(self):
        with tree(render=False) as t:
            add_findings(t)
            t.write("findings/zlib/checksum_fuzzer/series", "")
            edit(t, YAML, lambda y: y.update(state="pruned"))
            self.assertEqual(finding_errors(t), [YAML + ": pruned, but its record shows asan_agrees false",
                                                 YAML + ": pruned, but its record shows asan_ubsan_agrees false"])
            edit(t, YAML, lambda y: y.update(input=runs(plain=NORMAL, asan=NORMAL, asan_ubsan=NORMAL)))
            self.assertEqual(finding_errors(t), [])

    def test_the_series_lists_the_patch_of_each_patched_reported_or_public_finding(self):
        series = "findings/zlib/checksum_fuzzer/series"
        with tree(render=False) as t:
            add_findings(t)
            t.write(series, "")
            self.assertEqual(finding_errors(t), [
                YAML + ": a patched finding's patch 0001-stand-in.patch is not listed in " + series])
            t.write(series, "0001-stand-in.patch\n0002-gone.patch\n0001-stand-in.patch\nnot a patch\n")
            self.assertEqual(finding_errors(t), [
                series + ": lists 0002-gone.patch, which is the patch of 0 findings that are patched, reported or "
                "public, not exactly one",
                series + ": lists 0001-stand-in.patch twice",
                series + ": line 4 is not a patch file name"])
        with tree(render=False) as t:
            add_findings(t)
            edit(t, YAML, lambda y: y.update(state="pruned", input=runs(plain=NORMAL, asan=NORMAL, asan_ubsan=NORMAL)))
            self.assertEqual(finding_errors(t), [
                series + ": lists 0001-stand-in.patch, which is the patch of 0 findings that are patched, reported or "
                "public, not exactly one"])

    def test_only_a_held_project_builds_from_the_internal_port_or_attaches_to_its_findings_release(self):
        zlib, json = "projects/zlib/project.yaml", "projects/json/project.yaml"

        def attach(rel, release):
            return "%s: assets.bin is attached to %s: only a project a finding holds back whole attaches to " \
                   "findings-<project>, its own" % (rel, release)

        def port(y):
            y["build"]["oss_verify"] = {"repository": INTERNAL, "commit": "d" * 40,
                                        "path": "projects/zlib"}
            y["assets"]["port"] = {"release": "v2026.11.0", "file": "zlib-port.tar.zst", "bytes": 1000,
                                   "sha256": "9" * 64}
            y["assets"]["bin"]["release"] = "findings-zlib"
            del y["assets"]["bin"]["recipe"]   # a port-built archive names no recipe
        with tree(render=False) as t:
            add_findings(t)
            recipe_built_zlib(t)
            edit(t, zlib, port)
            self.assertEqual(t.generate(), 0, t.last_output)
            self.assertNotIn(INTERNAL, t.read("projects/zlib/README.md"))
            self.assertEqual(finding_errors(t), [], "zlib is held: both are allowed")
            edit(t, json, lambda y: y["assets"]["bin"].update(release="findings-json"))
            self.assertEqual(finding_errors(t), [attach(json, "findings-json")])
            edit(t, json, lambda y: y["assets"]["bin"].update(release="findings-zlib"))
            self.assertEqual(finding_errors(t), [attach(json, "findings-zlib")])
            edit(t, json, lambda y: y["assets"]["bin"].update(release="v2026.11.0"))
            public_patch(t)
            # the rules refuse zlib's internal port: the error names the file and the field, whatever its wording
            errors = finding_errors(t)
            internal = [e for e in errors if e.startswith(zlib + ": build.oss_verify.repository is ")]
            self.assertEqual((len(internal), [e for e in errors if e not in internal]),
                             (1, [attach(zlib, "findings-zlib")]), errors)
            # a private project, a library whose repository is private among them (OSSV-618), builds from the
            # internal port with no finding; it still attaches to no findings release, which is a held one's
            edit(t, zlib, lambda y: y.update(release="private"))
            self.assertEqual(finding_errors(t), [attach(zlib, "findings-zlib")])


class SeriesNames(unittest.TestCase):
    def test_a_series_is_read_as_the_build_reads_it(self):
        """oss-verify's lay-out-sources: blank lines and lines that start with `#` are skipped, other lines stripped.
        A `#` after leading white space starts no comment, so that line is a name."""
        raw = "0001-a.patch\n\n# a comment\n  0002-b.patch  \nnot a patch\n  # indented\n"
        self.assertEqual(rules.series_names(raw), [(1, "0001-a.patch"), (4, "0002-b.patch"), (5, "not a patch"),
                                                   (6, "# indented")])

    def test_an_empty_series_lists_nothing(self):
        self.assertEqual(rules.series_names(""), [])


class PatchEntries(unittest.TestCase):
    """A project's patches entries, and the copied port record of a port build, against its findings (docs/facts.md,
    "Public patches")."""

    def test_a_patch_entry_requires_a_safe_file_name(self):
        with tree(render=False) as t:
            project = t.yaml("projects/zlib/project.yaml")
        for value, message in ((None, "project.patches[0]: missing key 'file'"),
                               ("not-a-patch.txt", "project.patches[0].file: 'not-a-patch.txt' does not match"),
                               ("patches/zlib/example-patch.patch", "project.patches[0].file: "
                                "'patches/zlib/example-patch.patch' does not match"),
                               ("../example-patch.patch", "project.patches[0].file: "
                                "'../example-patch.patch' does not match")):
            with self.subTest(file=value):
                entry = dict(project["patches"][0])
                if value is None:
                    del entry["file"]
                else:
                    entry["file"] = value
                data = dict(project, patches=[entry])
                self.assertTrue(any(message in e for e in schema.validate("project", data)))

    def test_a_public_finding_has_a_patch_entry_and_no_other_finding_does(self):
        with tree(render=False) as t:
            add_findings(t)
            edit(t, YAML, lambda y: y.update(state="public", upstream="https://bugs.example.org/stand-in-abort"))
            self.assertIn("projects/zlib/project.yaml: public finding stand-in-abort has no patches entry",
                          finding_errors(t))
        with tree(render=False) as t:
            add_findings(t)
            public_patch(t)
            edit(t, YAML, lambda y: y.update(state="reported"))
            self.assertIn("projects/zlib/project.yaml: patches[1] is stand-in-abort, but its finding is reported, "
                          "not public", finding_errors(t))

    def test_a_public_finding_patch_entry_has_its_patch_bytes(self):
        with tree(render=False) as t:
            add_findings(t)
            public_patch(t)
            t.write("patches/zlib/0001-stand-in.patch", b"not the finding patch\n", "wb")
            self.assertIn("projects/zlib/project.yaml: patches[1].file differs from public finding stand-in-abort",
                          finding_errors(t))

    def test_every_patch_of_a_shipping_port_record_is_listed(self):
        """The final review's reproduction: json is kept and port-built, and its port record holds the reported zlib
        finding's patch under a name its empty series does not list.  The rules refuse the unlisted patch; that it
        is a holding finding's patch is the release's search to find (test_hold), in this file as in every other."""
        record = JSON_RECORD
        with tree(render=False) as t:
            add_findings(t)
            edit(t, YAML, lambda y: y.update(state="reported", upstream="https://bugs.example.org/stand-in-abort"))
            port_built(t, "json")
            t.write(record + "build.sh", "make\n")
            t.write(record + "series", "")
            self.assertEqual([e for e in errors(t) if e.startswith("proofs/")], [])
            with open(t.path(DIR, "0001-stand-in.patch"), "rb") as f:
                t.write(record + "0001-unlisted.patch", f.read(), "wb")
            self.assertEqual([e for e in errors(t) if e.startswith("proofs/")], [
                record + "0001-unlisted.patch: a patch of the port record that its series does not list"])

    def test_a_build_record_behind_a_symbolic_link_is_refused_and_not_read(self):
        """The deep review's finding 3: os.walk follows a link at its top, and a no-follow open guards only the last
        part of a path, so a link at the build record, or at a directory between it and the copied port directory,
        would have the rules read files outside the checkout.  The link is refused, once, and nothing behind it is
        read."""
        record = "proofs/json/fuzzer-parse_bjdata/provenance"
        for link in (record, record + "/port", JSON_RECORD.rstrip("/")):
            with self.subTest(link=link), tree(render=False) as t, \
                    tempfile.TemporaryDirectory(prefix="oft-outside-") as outside:
                inside = os.path.relpath(JSON_RECORD, link)
                os.makedirs(os.path.join(outside, inside), exist_ok=True)
                with open(os.path.join(outside, inside, "0001-outside.patch"), "wb") as f:
                    f.write(b"--- a/x.c\n+++ b/x.c\n@@ -1 +1 @@\n-x\n+y\n")
                with open(os.path.join(outside, inside, "series"), "wb") as f:
                    f.write(b"0002-missing.patch\n")
                port_built(t, "json")
                os.makedirs(os.path.dirname(t.path(link)), exist_ok=True)
                os.symlink(outside, t.path(link))
                self.assertEqual([e for e in errors(t) if e.startswith("proofs/")],
                                 [link + ": a symbolic link, which the rules do not follow out of the checkout"])

    def test_a_private_project_need_not_publish_its_port_patches(self):
        record = ZLIB_RECORD
        private_patch = b"--- a/zutil.c\n+++ b/zutil.c\n@@ -1 +1 @@\n-a stand-in line\n+a private line\n"
        with tree(render=False) as t:
            port_built(t, "zlib")
            edit(t, "projects/zlib/project.yaml", lambda y: y.update(release="private"))
            t.write(record + "0001-private.patch", private_patch, "wb")
            t.write(record + "series", "0001-private.patch\n")
            self.assertEqual(errors(t), [])


if __name__ == "__main__":
    unittest.main()
