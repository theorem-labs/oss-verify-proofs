"""lint rule `records`.  On every lint, with or without --release or --changed-only (check_records_every_lint): each
build record names the port and the archives its project.yaml pins, a port-built project with a binary archive has a
port archive, and each port patch of a project that ships has the bytes of a patches entry that names its source (a
fix disclosed upstream, or build glue) and follows the record's copy of the port's series.  With --release
(check_records, check_static_asan): every fuzz target with a proof has a complete build record, and the record says
what the facts say of the binaries it describes and what built them."""
import contextlib
import hashlib
import io
import os
import shutil
import tempfile
import unittest
from unittest import mock

from oft import facts, layout, lint, port
from oft.tests.helpers import Public, Tree, add_build_record, edit, entry_patch, git_repo, port_built, recipe_built_zlib
from oft.tests.test_oss_verify import PORT, PORT_ASSET, add_standin

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = ("/tools/oft/phrasebook.yaml",)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/record",
    "fixtures/tree",
)
TEST_NAMED = (
    "/projects",
    "/release.yaml",
    "/toolchain",
    "/tools/oft",
    ".",
)

UNIT = "zlib/checksum_fuzzer"
RECORD = "proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml"
JSON_RECORD = "proofs/json/fuzzer-parse_bjdata/provenance/PROVENANCE.yaml"


def add_proof(t, sid):
    st = next(s for s in facts.load(t.root).statements() if s.id == sid)
    t.put_yaml("proofs/%s/proof.yaml" % sid, {
        "schema": "oss-fuzz-theorems/proof/1", "proves": sid, "fingerprint": st.fingerprint})
    t.write("proofs/%s/Proof.v" % sid, "Theorem holds : True. Proof. exact I. Qed.\n")


# the copy of the port's project directory that RECORD keeps: <its provenance folder>/port/<port.path>/
COPY = os.path.dirname(RECORD) + "/port/projects/zlib/"


def port_record(t, unit=UNIT):
    """Give unit, a fuzz target of zlib after helpers.port_built, a complete port record: add_build_record's, with
    zlib's port in place of any recipe, as its project.yaml pins it (build.oss_verify, and assets.port by file, bytes
    and sha256: Contract C1), and no patch in port.patches.  The record's path."""
    rel = add_build_record(t, unit)
    y = t.yaml("projects/zlib/project.yaml")
    r = t.yaml(rel)
    r.pop("recipe", None)   # the fixture's zlib is port-built, so add_build_record cites no recipe
    r["port"] = dict(y["build"]["oss_verify"], asset={k: y["assets"]["port"][k] for k in lint.PIN}, patches=[])
    t.put_yaml(rel, r)
    return rel


class Records(unittest.TestCase):
    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        add_proof(self.t, UNIT + "/plain_halts")
        recipe_built_zlib(self.t)   # Records reads a recipe-built zlib
        add_build_record(self.t)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)

    def edit(self, rel=RECORD, **change):
        """Apply change to the record at rel: each key is a dotted path, each value its new value (None removes it)."""
        r = self.t.yaml(rel)
        for path, value in change.items():
            *parents, last = path.split(".")
            at = r
            for p in parents:
                at = at[int(p)] if isinstance(at, list) else at[p]
            if value is None:
                del at[int(last) if isinstance(at, list) else last]
            elif isinstance(at, list):
                at[int(last)] = value
            else:
                at[last] = value
        self.t.put_yaml(rel, r)

    def records(self, **kw):
        return [str(f) for f in self.t.lint(release=True, **kw) if f.rule == "records"]

    def assertFound(self, text, where=RECORD):
        found = self.records()
        self.assertTrue(any(f.startswith("records %s: " % where) and text in f for f in found), found)

    def test_a_complete_record_passes_every_rule(self):
        self.assertEqual([str(f) for f in self.t.lint(release=True)], [])

    def test_a_proof_with_no_build_record_fails_only_a_release(self):
        """The parts of records that do not compare a record with its pins (check_records_every_lint, on every lint)
        are release rules: with no record at all, only a release names the fuzz target."""
        os.remove(self.t.path(RECORD))
        self.assertEqual([str(f) for f in self.t.lint()], [])
        self.assertEqual(self.records(), [
            "records %s: no build record: every fuzz target with a proof has one, which says what built its "
            "binaries" % RECORD])

    def test_binaries_that_are_not_the_published_builds(self):
        self.edit(**{"binaries.1.sha256": "0" * 64})
        self.assertFound("binaries differ from the published builds of projects/zlib/checksum_fuzzer/harness.yaml "
                         "(each build's sha256 and bytes): ubsan")
        self.edit(**{"binaries.1": None})
        self.assertFound("binaries differ from the published builds of projects/zlib/checksum_fuzzer/harness.yaml "
                         "(each build's sha256 and bytes): ubsan")
        self.edit(**{"binaries.0.build": "asan-ubsan"})
        self.assertFound("binaries names the build asan-ubsan more than once")

    # the tail, as a finding names it, of a builder image that release.yaml does not list
    UNLISTED_TAIL = "4" * 20
    UNLISTED = "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:" + "4" * 64

    def assertOnly(self, text):
        """The record's one records finding is TEXT."""
        self.assertEqual(self.records(), ["records %s: %s" % (RECORD, text)])

    def test_a_builder_image_that_release_yaml_does_not_list(self):
        self.edit(**{"toolchain.builder_image": self.UNLISTED})
        self.assertOnly("toolchain.builder_image %s is not one of release.yaml's images.builder" % self.UNLISTED_TAIL)

    def test_a_binary_archive_that_is_not_the_projects(self):
        self.edit(**{"binary_asset.sha256": "0" * 64})
        self.assertFound("binary_asset is not projects/zlib/project.yaml's assets.bin")
        self.edit(**{"binary_asset.bytes": "18000000"})
        self.assertFound("binary_asset.bytes: expected an integer")

    def test_source_archives_that_are_not_the_projects(self):
        self.edit(**{"source_asset.src_manifest": None})
        self.assertFound("source_asset is not projects/zlib/project.yaml's assets.src and assets.src_manifest: "
                         "the record has no source_asset.src_manifest, and project.yaml has assets.src_manifest")

    def test_licence_texts_are_exactly_the_components(self):
        lic = "proofs/zlib/checksum_fuzzer/provenance/LICENSES/"
        self.t.write(lic + "extra-LICENSE", "another text\n")
        self.assertFound("LICENSES/ is not the texts licence.components names: not named LICENSES/extra-LICENSE")
        os.remove(self.t.path(lic + "extra-LICENSE"))
        os.remove(self.t.path(lic + "musl-COPYRIGHT"))
        self.assertFound("LICENSES/ is not the texts licence.components names: missing LICENSES/musl-COPYRIGHT")
        self.edit(**{"licence.components": []})
        self.assertFound("LICENSES/ is not the texts licence.components names")
    MANIFEST = {"file": "zlib-src.MANIFEST.tsv", "sha256": "5c" * 32}

    def test_a_patch_that_is_not_build_glue(self):
        """c-gate-plants W4 (verification v126): the plant, a patch that is not build glue.  The same record with its
        patch's class as add_build_record writes it gives no records finding; with the planted class, the rule records
        names the record, the patch and its class."""
        self.assertEqual(self.records(), [])
        self.edit(**{"recipe.patches.0.class": "Security fix."})
        self.assertEqual(self.records(), ["records %s: recipe.patches are not all build glue: 0001-build.patch "
                                          "(Security fix.)" % RECORD])

    FALLBACK = {"reason": "the rc.2 port of this proof did not pass the release check",
                "recipe_commit": "e" * 40,
                "builder_image": "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:" + "5" * 64,
                "static_asan": {"internal_commit": "f" * 40, "public_commit": "d0" * 20},
                "rebuild": {"by": "a maintainer", "verdict": "identical x4", "evidence": "four sha256s matched"}}

    def test_a_fallback_record(self):
        self.edit(**{"fallback": dict(self.FALLBACK)})
        self.assertEqual(self.records(), [])
        self.edit(**{"fallback.recipe_commit": "e" * 12, "fallback.rebuild.verdict": "identical x3",
                     "fallback.static_asan.public_commit": None})
        found = self.records()
        for text in ("fallback: a reason, the recipe commit, and the builder image (and toolchain image, if given) "
                     "by digest", "fallback.static_asan.public_commit is None, not a full commit id",
                     "fallback: the rebuild gave identical x4, with its evidence"):
            self.assertTrue(any(text in f for f in found), (text, found))


class PerProjectRecords(unittest.TestCase):
    """A tree in the per-project layout is held to the same records: each record is read in its fuzz target's proofs
    folder, projects/<p>/<h>/proofs/provenance/ (layout.py), and each finding names it there."""
    NEW = layout.record_path("zlib", "checksum_fuzzer", layout.NEW)

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        add_proof(self.t, UNIT + "/plain_halts")
        add_build_record(self.t)
        self.assertEqual(port.port_worktree(self.t.root, out=io.StringIO()), 0)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.assertTrue(os.path.isfile(self.t.path(self.NEW)))

    def records(self):
        return [str(f) for f in self.t.lint(release=True) if f.rule == "records"]

    def test_a_complete_record_passes_and_an_incomplete_one_is_named_where_it_is(self):
        self.assertEqual([str(f) for f in self.t.lint(release=True)], [])
        r = self.t.yaml(self.NEW)
        r["upstream"]["licence"] = None
        self.t.put_yaml(self.NEW, r)
        self.assertEqual(self.records(), ["records %s: upstream.licence is None: the record names the upstream "
                                          "licence" % self.NEW])

    def test_its_licence_texts_are_read_beside_it(self):
        self.t.write(os.path.dirname(self.NEW) + "/LICENSES/extra-LICENSE", "another text\n")
        self.assertEqual(self.records(), ["records %s: LICENSES/ is not the texts licence.components names: not named "
                                          "LICENSES/extra-LICENSE" % self.NEW])

    def test_a_fuzz_target_with_a_proof_and_no_record(self):
        os.remove(self.t.path(self.NEW))
        self.assertEqual(self.records(), ["records %s: no build record: every fuzz target with a proof has one, which "
                                          "says what built its binaries" % self.NEW])



class PortRecords(unittest.TestCase):
    """A port-built project's record names the port and its archive that the project's facts name."""
    UNIT = "standin/standin_eval_fuzzer"
    REL = "proofs/standin/standin_eval_fuzzer/provenance/PROVENANCE.yaml"

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        add_standin(self.t)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        add_proof(self.t, self.UNIT + "/plain_halts")
        add_build_record(self.t, self.UNIT)
        r = self.t.yaml(self.REL)
        r.pop("recipe", None)
        r["port"] = dict(PORT, asset={k: PORT_ASSET[k] for k in ("file", "bytes", "sha256")})   # Contract C1
        self.t.put_yaml(self.REL, r)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)

    def port_findings(self):
        return [str(f) for f in self.t.lint(release=True, public=Public())
                if f.rule == "records" and "port" in f.msg]

    def test_the_port_and_its_archive_are_the_projects(self):
        self.assertEqual(self.port_findings(), [])
        r = self.t.yaml(self.REL)
        r["port"]["commit"] = "c" * 40
        r["port"]["asset"]["sha256"] = "8" * 64
        self.t.put_yaml(self.REL, r)
        self.assertEqual(self.port_findings(), [
            "records %s: port is not projects/standin/project.yaml's build.oss_verify" % self.REL,
            "records %s: port.asset is not projects/standin/project.yaml's assets.port" % self.REL])

    def test_a_record_of_an_earlier_port_build_is_refused(self):
        """A later build of some of the project's fuzz targets moves build.oss_verify and replaces the project's
        archives: a record of the earlier build (libdiginet's fuzz_codec, fuzz_decode and fuzz_frame on 2026-11-03)
        names a port commit, archives and a source bundle the facts no longer pin, and each is a finding."""
        y = self.t.yaml("projects/standin/project.yaml")
        a = y["assets"]
        r = self.t.yaml(self.REL)
        r["licence"]["components"][0]["licence"] = "GPL-3.0-or-later"
        r["licence"]["source_bundle"] = [{"file": a[k]["file"], "sha256": a[k]["sha256"]}
                                         for k in ("src", "src_manifest", "port")]
        self.t.put_yaml(self.REL, r)
        # the stand-in publishes one build of four: those findings are the same before and after
        before = [str(f) for f in self.t.lint(release=True, public=Public()) if f.rule == "records"]
        self.assertEqual([f for f in before if "asset" in f or "port" in f or "source_bundle" in f], [])
        y["build"]["oss_verify"]["commit"] = "e" * 40
        a["bin"]["sha256"], a["port"]["sha256"] = "6" * 64, "7" * 64
        self.t.put_yaml("projects/standin/project.yaml", y)
        new = [str(f) for f in self.t.lint(release=True, public=Public())
               if f.rule == "records" and str(f) not in before]
        self.assertEqual(new, ["records %s: %s" % (self.REL, text) for text in (
            "port is not projects/standin/project.yaml's build.oss_verify",
            "port.asset is not projects/standin/project.yaml's assets.port",
            "binary_asset is not projects/standin/project.yaml's assets.bin",
            "licence.source_bundle cites standin-port.tar.zst (sha256 %s), which neither "
            "projects/standin/project.yaml's assets nor release.yaml's recipes and sources pin with that sha256"
            % ("9" * 64))])

    def test_a_record_names_a_port_or_a_recipe_not_both(self):
        r = self.t.yaml(self.REL)
        r["recipe"] = {"asset": {"release": "v2026.11.0", "file": "recipe.tar.zst", "bytes": 2000000,
                                 "sha256": "5d" * 32}}
        self.t.put_yaml(self.REL, r)
        self.assertIn("records %s: the record names a port and a recipe: a port built the binaries, or a recipe did"
                      % self.REL, self.port_findings())

    def test_a_port_built_binary_archive_names_its_port_archive(self):
        y = self.t.yaml("projects/standin/project.yaml")
        for k in ("src", "src_manifest", "port"):
            del y["assets"][k]
        y["library"]["licence"] = "MIT"
        self.t.put_yaml("projects/standin/project.yaml", y)
        found = [str(f) for f in self.t.lint(release=True) if f.rule == "records"]
        self.assertIn("records projects/standin/project.yaml: a port-built project's binary archive goes with its "
                      "port archive, and assets.port is missing", found)


class PortPatchSources(unittest.TestCase):
    """Each port patch of a project that ships names its source, on every lint (lint.check_records_every_lint): an
    entry of a port record's port.patches is accepted only when a patches entry of its project.yaml has the entry's
    bytes (the sha256 of that entry's file in the project's patches folder is the one port.patches names) and is a fix
    disclosed upstream (reported or fixed-upstream, with a url) or build glue (not-a-defect); and port.patches names,
    in order, the patches that the record's own copy of the port's series lists.  The match reads no finding, so a
    public finding's patch passes through its own patches entry, with the findings or without them (the cut holds
    none).  A project held back whole (facts.hold) is not judged.  Each refusal is a records finding on the record.

    zlib is port-built, and its checksum_fuzzer has a complete port record with a copy of the port's directory."""
    URL = "https://bugs.example.org/zlib/port-fix"
    FIX = b"--- a/zutil.c\n+++ b/zutil.c\n@@ -1 +1 @@\n-a stand-in line\n+a stand-in fix of it\n"
    # the name the port gives it, in the form of zlib's port
    FIX_NAME = "zlib-checksum_fuzzer.0001-port-fix.patch"

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        port_built(self.t, "zlib")
        add_proof(self.t, UNIT + "/plain_halts")   # in the fixture's layout, as findings/ is: the record is RECORD
        self.assertEqual(port_record(self.t), RECORD)
        self.t.write(COPY + "build.sh", "make\n")

    def carry(self, *patches):
        """The record's port copy carries patches, (name, bytes) in build order: each file beside the series, which
        lists them, and port.patches names each by file, sha256 and fuzz target, as tools/enroll writes it."""
        for name, data in patches:
            self.t.write(COPY + name, data, "wb")
        self.t.write(COPY + "series", "".join(name + "\n" for name, _ in patches))
        self.set_port(patches=[{"file": name, "sha256": hashlib.sha256(data).hexdigest(), "harness": "checksum_fuzzer"}
                               for name, data in patches])

    def set_port(self, **values):
        """Give the record's port these values."""
        edit(self.t, RECORD, lambda r: r["port"].update(values))

    def set_entry(self, **values):
        """Give zlib's last patches entry these values."""
        edit(self.t, "projects/zlib/project.yaml", lambda y: y["patches"][-1].update(values))

    def found(self, **kw):
        """Each records finding of a lint, with no release unless kw gives one, as text."""
        return [str(f) for f in self.t.lint(**kw) if f.rule == "records"]

    def assertRefused(self, *phrases, **kw):
        """The lint's one records finding names the record and holds each of phrases.  It is returned."""
        found = self.found(**kw)
        self.assertEqual(len(found), 1, found)
        self.assertTrue(found[0].startswith("records %s: " % RECORD), found)
        for phrase in phrases:
            self.assertIn(phrase, found[0])
        return found[0]

    def test_a_reported_entry_with_a_url_and_the_bytes_is_accepted(self):
        """And so is a fixed-upstream one, the other state of a fix disclosed upstream."""
        entry_patch(self.t, "zlib", "port-fix", self.FIX_NAME, self.FIX, upstream="reported", url=self.URL)
        self.carry((self.FIX_NAME, self.FIX))
        self.assertEqual(self.found(), [])
        self.set_entry(upstream="fixed-upstream")
        self.assertEqual(self.found(), [])

    def test_bytes_that_no_entry_has_are_refused_under_changed_only(self):
        """As pr.yml's lint runs: on a committed tree, with --changed-only, after a change of the record alone."""
        base = git_repo(self.t.root)
        self.carry((self.FIX_NAME, self.FIX))
        self.assertEqual({p for p in lint.changed_since(self.t.root, base)
                          if not p.startswith(os.path.dirname(RECORD) + "/")}, set())
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertRefused("port.patches[0] %s" % self.FIX_NAME,
                               "no patches entry of projects/zlib/project.yaml has its bytes", changed_only=base)

    def test_a_project_held_only_by_private_harnesses_is_judged(self):
        """As zlib is on main: it holds a fuzz target, and ships the others."""
        y = self.t.yaml("projects/zlib/project.yaml")
        self.t.put_yaml("projects/zlib/project.yaml", dict(y, private_harnesses=["api-driver"]))
        held = facts.hold(facts.load(self.t.root))
        self.assertEqual((held.whole, held.harnesses), (set(), {"zlib": ("api-driver",)}))
        self.carry((self.FIX_NAME, self.FIX))
        self.assertRefused("port.patches[0] %s" % self.FIX_NAME,
                           "no patches entry of projects/zlib/project.yaml has its bytes")

    def test_a_port_path_that_leaves_the_record_is_refused_and_not_read(self):
        """Each series here lies outside the tree, and lists a patch that port.patches does not name: no lint reads
        it.  A port.path that is not a string is refused too.  Neither is read behind a symbolic link on the way to the
        series, which a no-follow open of the series alone would not see."""
        port_dir = os.path.dirname(RECORD) + "/port"
        for case in ("not a string", "absolute", "a .. part", "a symbolic link"):   # the link last: it stays
            with self.subTest(port_path=case), tempfile.TemporaryDirectory(prefix="oft-outside-") as outside:
                series = os.path.join(outside, "projects", "zlib", "series")
                os.makedirs(os.path.dirname(series))
                with open(series, "w") as f:
                    f.write("0009-outside.patch\n")
                where = {"not a string": 7, "absolute": os.path.join(outside, "projects", "zlib"),
                         "a .. part": os.path.relpath(os.path.join(outside, "projects", "zlib"),
                                                      self.t.path(port_dir)),
                         "a symbolic link": "projects/zlib"}[case]
                self.set_port(path=where)
                if case == "a symbolic link":
                    shutil.rmtree(self.t.path(port_dir, "projects"))
                    os.symlink(os.path.join(outside, "projects"), self.t.path(port_dir, "projects"))
                    refusal = "records %s: %s/projects is a symbolic link" % (RECORD, port_dir)
                else:
                    refusal = "records %s: port.path %s " % (RECORD, "is 7," if case == "not a string" else where)
                read = []
                read_bounded = facts.read_bounded

                def spy(path, *a, **kw):
                    read.append(path)
                    return read_bounded(path, *a, **kw)
                with mock.patch.object(facts, "read_bounded", spy):
                    found = self.found()
                self.assertEqual(len([f for f in found if f.startswith(refusal)]), 1, found)
                self.assertEqual([f for f in found if "0009-outside" in f], [])
                self.assertNotIn(os.path.realpath(series), [os.path.realpath(p) for p in read])


class RecordPinsEveryLint(unittest.TestCase):
    """Every lint, with or without --release or --changed-only, compares each build record with its project's pins
    (lint.check_records_every_lint): a record with a port and no fallback block names its project.yaml's
    build.oss_verify and assets.port, every record names its assets.bin, assets.src and assets.src_manifest, and a
    port-built project with assets.bin has assets.port.  A lint with no release gives each such finding with the text
    a release gives, and a release gives it once.  The rest of records stays a release rule (check_records).

    zlib is port-built, and each of its two fuzz targets has a complete port record."""
    UNITS = ("zlib/checksum_fuzzer", "zlib/api-driver")
    PROJECT = "projects/zlib/project.yaml"

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        port_built(self.t, "zlib")
        self.records = [port_record(self.t, unit) for unit in self.UNITS]

    def found(self, **kw):
        return [str(f) for f in self.t.lint(**kw) if f.rule == "records"]

    def assertFailsEveryLint(self, *wheres, **kw):
        """A lint with no release (and kw) gives the records findings that a release gives on this tree, text and
        all, and they name wheres, each one time.  They are returned."""
        release = self.found(release=True)
        found = self.found(**kw)
        self.assertEqual(found, release)
        self.assertEqual(sorted(f.split(": ", 1)[0] for f in found), sorted("records " + w for w in wheres))
        return found

    def test_a_record_port_commit_that_is_not_the_projects_fails(self):
        edit(self.t, self.records[0], lambda r: r["port"].update(commit="e" * 40))
        self.assertFailsEveryLint(self.records[0])
        with self.subTest("the record and the project's pin both change, to two commits"):
            edit(self.t, self.PROJECT, lambda y: y["build"]["oss_verify"].update(commit="c" * 40))
            edit(self.t, self.records[1], lambda r: r["port"].update(commit="c" * 40))
            self.assertFailsEveryLint(self.records[0])

    def assertPortIsNotTheProjects(self, found):
        """FOUND is the records finding of each record, which says that its port is not PROJECT's build.oss_verify."""
        self.assertEqual(sorted(found), sorted("records %s: port is not %s's build.oss_verify" % (r, self.PROJECT)
                                               for r in self.records))

    def test_a_project_oss_verify_commit_that_moves_alone_fails_its_records(self):
        """c-gate-plants G4 (verification v126): the plant, a project.yaml pin moved with its build records left as they
        are.  Without it the same tree gives no records finding, on a lint and on a release; with it every lint fails
        each record by the rule records, whose finding says that its port is not project.yaml's build.oss_verify."""
        self.assertEqual((self.found(), self.found(release=True)), ([], []))
        edit(self.t, self.PROJECT, lambda y: y["build"]["oss_verify"].update(commit="e" * 40))
        self.assertPortIsNotTheProjects(self.assertFailsEveryLint(*self.records))

    def test_an_archive_that_disagrees_fails(self):
        rel = self.records[0]
        for archive, change in (("port.asset", lambda r: r["port"]["asset"].update(sha256="8" * 64)),
                                ("binary_asset", lambda r: r["binary_asset"].update(sha256="0" * 64)),
                                ("source_asset", lambda r: r["source_asset"].pop("src_manifest"))):
            with self.subTest(archive=archive):
                before = self.t.yaml(rel)
                edit(self.t, rel, change)
                found = self.assertFailsEveryLint(rel)
                self.assertIn(archive, found[0])
                self.t.put_yaml(rel, before)

    def test_a_port_built_project_with_assets_bin_and_no_assets_port_fails(self):
        """Each record's port.asset then names no archive of the project, too."""
        edit(self.t, self.PROJECT, lambda y: y["assets"].pop("port"))
        self.assertFailsEveryLint(self.PROJECT, *self.records)

    def test_a_fallback_record_gets_no_port_finding(self):
        """A fallback record's binaries are those of the internal recipe that built them first, so the port it names
        is not compared, as with --release."""
        edit(self.t, self.records[0], lambda r: r.update(fallback=dict(Records.FALLBACK)))
        edit(self.t, self.records[0], lambda r: r["port"].update(commit="e" * 40))
        self.assertEqual(self.found(), [])
        self.assertEqual(self.found(release=True), [])

    def test_a_change_of_project_yaml_alone_fails_the_record_it_did_not_touch(self):
        """As pr.yml's lint runs on a release pull request: a committed tree, --changed-only from the commit before,
        and the change, which moves the port commit of project.yaml and touches no record (c-gate-plants G4,
        verification v126).  The same change of project.yaml without the plant (a comment line, the pin as it is)
        gives no records finding."""
        base = git_repo(self.t.root)
        with open(self.t.path(self.PROJECT), "a", encoding="utf-8") as f:
            f.write("# the release pull request's change\n")
        self.assertEqual(lint.changed_since(self.t.root, base), {self.PROJECT})
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(self.found(changed=[self.PROJECT], pr_kind="release", changed_only=base), [])
        edit(self.t, self.PROJECT, lambda y: y["build"]["oss_verify"].update(commit="e" * 40))
        self.assertEqual(lint.changed_since(self.t.root, base), {self.PROJECT})
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertPortIsNotTheProjects(self.assertFailsEveryLint(
                *self.records, changed=[self.PROJECT], pr_kind="release", changed_only=base))

    def test_records_that_agree_give_no_records_finding(self):
        """Port records, and json's recipe record."""
        add_build_record(self.t, "json/fuzzer-parse_bjdata")
        self.assertEqual(self.found(), [])
        self.assertEqual(self.found(release=True), [])

    def test_the_rest_of_records_stays_a_release_rule(self):
        """A record whose binaries are not the published builds, and a fuzz target with a proof and no build record."""
        edit(self.t, self.records[0], lambda r: r["binaries"][1].update(sha256="1" * 64))
        add_proof(self.t, "json/fuzzer-parse_bjdata/plain_halts")
        self.assertEqual(self.found(), [])
        self.assertEqual(sorted(f.split(": ", 1)[0] for f in self.found(release=True)),
                         sorted("records " + w for w in (self.records[0], JSON_RECORD)))


class Enrolled(unittest.TestCase):
    """`enrolled` says what the maintainers' own project.yaml says (lint.check_enrolled).  It is the enrollment's to
    write, from the copy of the port that each build record keeps, and nothing else may set it: the field weakens a
    hold, so a hand-written one would publish statements a release must not carry.  The rule runs on every lint, not
    only on a release: `facts.hold` reads the field long before a cut.

    zlib has two included fuzz targets, so its records can be made to disagree.  `found` keeps the findings about
    this field alone: port-building the fixture leaves others on the same file (its record still pins the archives
    of a recipe build), and they are no part of this rule."""
    UNITS = ("zlib/api-driver", "zlib/checksum_fuzzer")
    WHERE = "projects/zlib/project.yaml"
    CONTACT = "a-maintainer" + "@" + "example.invalid"

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        port_built(self.t, "zlib")
        self.records = {}
        for unit in self.UNITS:
            rel = self.records[unit] = add_build_record(self.t, unit)
            r = self.t.yaml(rel)
            r.pop("recipe", None)
            r["port"] = {"repository": "theorem-labs/oss-verify", "commit": "d" * 40, "path": "projects/zlib",
                         "asset": {"file": "zlib-port.tar.zst", "bytes": 1000, "sha256": "9" * 64}}
            self.t.put_yaml(rel, r)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)

    def copy(self, unit):
        """The maintainers' project.yaml in that fuzz target's build record."""
        return os.path.join(os.path.dirname(self.records[unit]), "port", "projects", "zlib", "project.yaml")

    def copied(self, contact, unit="zlib/checksum_fuzzer"):
        """Write that copy, naming contact as primary_contact (None: the file names none)."""
        y = {"repo": "https://github.com/madler/zlib#" + "5" * 40, "language": "c"}
        if contact is not None:
            y["primary_contact"] = contact
        self.t.put_yaml(self.copy(unit), y)

    def enrolled(self, value):
        y = {k: v for k, v in self.t.yaml(self.WHERE).items() if k != "enrolled"}
        self.t.put_yaml(self.WHERE, y if value is None else dict(y, enrolled=value))

    def found(self):
        return [f.msg for f in self.t.lint()
                if f.rule == "schema" and f.where == self.WHERE
                and ("enrolled" in f.msg or "primary_contact" in f.msg)]

    def test_a_maintainers_contact_requires_the_field(self):
        for unit in self.UNITS:
            self.copied(self.CONTACT, unit)
        self.assertEqual(self.found(), ["%s names a person as primary_contact, so add `enrolled: true` after status"
                                        % self.copy(self.UNITS[0])])
        self.enrolled(True)
        self.assertEqual(self.found(), [])

    def test_a_seeded_contact_refuses_the_field(self):
        """`n/a` in any case, an empty contact and no contact at all are one answer: nobody enrolled this project."""
        for contact in ("n/a", "N/A", " n/a ", "", None):
            with self.subTest(contact=contact):
                for unit in self.UNITS:
                    self.copied(contact, unit)
                self.enrolled(None)
                self.assertEqual(self.found(), [])
                self.enrolled(True)
                self.assertEqual(self.found(), ["%s names no primary_contact, so remove `enrolled`, which no seeded "
                                                "project has" % self.copy(self.UNITS[0])])


if __name__ == "__main__":
    unittest.main()
