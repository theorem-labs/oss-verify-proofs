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
from oft.tests.helpers import (FINDING, Public, Tree, add_build_record, add_findings, align_unpatched_pins, edit,
                               entry_patch, git_repo, port_built, public_patch, recipe_built_zlib)
from oft.tests.test_oss_verify import PORT, PORT_ASSET, add_standin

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

    def test_an_unfinished_value(self):
        r = self.t.yaml(RECORD)
        r["upstream"]["licence_evidence"] = "TODO: read LICENSE"
        r["toolchain"]["static_asan"]["checked"] = {"pending": True}
        r["upstream"]["licence_in_release_records"] = "pending"
        self.t.put_yaml(RECORD, r)
        self.assertEqual(self.records(), [
            "records %s: unfinished values, which a published record never has (pending, NOASSERTION or TODO): "
            ".upstream.licence_evidence: TODO: read LICENSE; .toolchain.static_asan.checked.pending: true" % RECORD])

    def test_binaries_that_are_not_the_published_builds(self):
        self.edit(**{"binaries.1.sha256": "0" * 64})
        self.assertFound("binaries differ from the published builds of projects/zlib/checksum_fuzzer/harness.yaml "
                         "(each build's sha256 and bytes): ubsan")
        self.edit(**{"binaries.1": None})
        self.assertFound("3 binaries, not 4: a record has one of each build")
        self.edit(**{"binaries.0.build": "asan-ubsan"})
        self.assertFound("binaries names the build asan-ubsan more than once")

    def test_a_harness_with_fewer_published_builds(self):
        h = "projects/zlib/checksum_fuzzer/harness.yaml"
        y = self.t.yaml(h)
        y["builds"]["asan"] = {"file": "checksum_fuzzer.asan", "withheld": "not-yet-published"}
        self.t.put_yaml(h, y)
        self.assertFound("projects/zlib/checksum_fuzzer/harness.yaml publishes 3 builds, not 4")

    # the tails of builder images, as a finding names them: release.yaml's images.builder[0], which the fixture's
    # project and record name; the second builder list_second_builder lists; and a builder release.yaml does not list
    FIRST_TAIL, SECOND_TAIL, UNLISTED_TAIL = "3" * 20, "6" * 20, "4" * 20
    UNLISTED = "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain@sha256:" + "4" * 64

    def list_second_builder(self):
        """Append a second builder to release.yaml's images.builder and return it (the Rust toolchain's form)."""
        second = "ghcr.io/theorem-labs/oss-fuzz-theorems-toolchain-rust@sha256:" + "6" * 64
        r = self.t.yaml("release.yaml")
        r["images"]["builder"].append(second)
        self.t.put_yaml("release.yaml", r)
        return second

    def project_builder(self, image):
        """Make IMAGE zlib's build.builder; None: zlib's project.yaml has no build block, so no build.builder."""
        y = self.t.yaml("projects/zlib/project.yaml")
        if image is None:
            del y["build"]
        else:
            y["build"]["builder"] = image
        self.t.put_yaml("projects/zlib/project.yaml", y)

    def port_build(self):
        """Make zlib port-built (helpers.port_built) and the fixture's record a port record of it, which passes every
        records check as the recipe record did."""
        port_built(self.t, "zlib")
        r = self.t.yaml(RECORD)
        del r["recipe"]
        r["port"] = {"repository": "theorem-labs/oss-verify", "commit": "d" * 40, "path": "projects/zlib",
                     "asset": {"file": "zlib-port.tar.zst", "bytes": 1000, "sha256": "9" * 64}}
        self.t.put_yaml(RECORD, r)

    def assertOnly(self, text):
        """The record's one records finding is TEXT."""
        self.assertEqual(self.records(), ["records %s: %s" % (RECORD, text)])

    def test_a_builder_image_that_release_yaml_does_not_list(self):
        self.edit(**{"toolchain.builder_image": self.UNLISTED})
        self.assertOnly("toolchain.builder_image %s is not one of release.yaml's images.builder" % self.UNLISTED_TAIL)

    def test_a_project_builder_that_release_yaml_does_not_list(self):
        """A record built in the image its project's build.builder names is refused when release.yaml does not list
        that image, a recipe record and a port record alike."""
        self.project_builder(self.UNLISTED)
        self.edit(**{"toolchain.builder_image": self.UNLISTED})
        self.assertOnly("toolchain.builder_image %s is not one of release.yaml's images.builder" % self.UNLISTED_TAIL)
        self.port_build()
        self.assertOnly("toolchain.builder_image %s is not one of release.yaml's images.builder" % self.UNLISTED_TAIL)

    def test_a_project_with_no_build_builder(self):
        """The recipe record names images.builder[0], and its project names no builder: a finding."""
        self.project_builder(None)
        self.assertOnly("toolchain.builder_image %s is not projects/zlib/project.yaml's build.builder"
                        % self.FIRST_TAIL)

    def test_a_port_record_on_a_listed_builder_other_than_the_first_that_is_the_projects_own_passes(self):
        """rustls's case: a port built the binaries in the second listed builder, the one its project names."""
        self.port_build()
        self.assertEqual(self.records(), [])
        second = self.list_second_builder()
        self.project_builder(second)
        self.edit(**{"toolchain.builder_image": second})
        self.assertEqual(self.records(), [])

    def test_a_recipe_record_on_a_listed_builder_other_than_the_first(self):
        """Both publish paths rebuild a recipe-built target in images.builder[0], so a recipe record on the second
        listed builder is refused even when its project names that builder."""
        second = self.list_second_builder()
        self.project_builder(second)
        self.edit(**{"toolchain.builder_image": second})
        self.assertOnly("toolchain.builder_image %s is not release.yaml's images.builder[0]: both publish paths "
                        "rebuild a recipe-built target in images.builder[0]" % self.SECOND_TAIL)

    def test_a_listed_builder_that_is_not_the_projects_own(self):
        """A recipe record on images.builder[0] while its project names the second listed builder, and a port record
        on either listed builder while its project names the other: each a finding."""
        second = self.list_second_builder()
        first = self.t.yaml("release.yaml")["images"]["builder"][0]
        self.project_builder(second)
        self.assertOnly("toolchain.builder_image %s is not projects/zlib/project.yaml's build.builder"
                        % self.FIRST_TAIL)
        self.port_build()
        self.assertOnly("toolchain.builder_image %s is not projects/zlib/project.yaml's build.builder"
                        % self.FIRST_TAIL)
        self.project_builder(first)
        self.edit(**{"toolchain.builder_image": second})
        self.assertOnly("toolchain.builder_image %s is not projects/zlib/project.yaml's build.builder"
                        % self.SECOND_TAIL)

    def test_records_name_one_static_asan_commit(self):
        """A build record without a proof (json's) is held to the rule too."""
        add_build_record(self.t, "json/fuzzer-parse_bjdata")
        self.assertEqual(self.records(), [])
        self.edit(JSON_RECORD, **{"toolchain.static_asan.commit": "c1" * 20})
        found = self.records()
        self.assertEqual(len(found), 2, found)
        for rel in (RECORD, JSON_RECORD):
            self.assertTrue(any(f.startswith("records %s: toolchain.static_asan.commit is " % rel) and
                                "every build record names the one static-asan commit" in f for f in found), found)
        self.edit(JSON_RECORD, **{"toolchain.static_asan.commit": None})
        self.assertFound("toolchain.static_asan.commit is None, not a full commit id", JSON_RECORD)

    def test_a_binary_archive_that_is_not_the_projects(self):
        self.edit(**{"binary_asset.sha256": "0" * 64})
        self.assertFound("binary_asset is not projects/zlib/project.yaml's assets.bin")
        self.edit(**{"binary_asset.bytes": "18000000"})
        self.assertFound("binary_asset.bytes: expected an integer")

    def test_source_archives_that_are_not_the_projects(self):
        self.edit(**{"source_asset.src_manifest": None})
        self.assertFound("source_asset is not projects/zlib/project.yaml's assets.src and assets.src_manifest: "
                         "the record has no source_asset.src_manifest, and project.yaml has assets.src_manifest")

    def test_a_record_names_its_archives_by_file_bytes_and_sha256_and_no_release(self):
        """Contract C1: project.yaml's assets are the one place that names an archive's release, so the fixture's
        record, which names none, passes (test_a_complete_record_passes_every_rule).  A record written before C1
        names a release too: it passes when that release is project.yaml's, and is refused when it is another."""
        r = self.t.yaml(RECORD)
        self.assertEqual([k for a in (r["binary_asset"], *r["source_asset"].values()) for k in a if k == "release"], [])
        self.edit(**{"binary_asset.release": "v2026.11.0", "source_asset.src.release": "v2026.11.0",
                     "source_asset.src_manifest.release": "v2026.11.0"})
        self.assertEqual(self.records(), [])
        self.edit(**{"binary_asset.release": "v2026.10.0"})
        self.assertFound("binary_asset is not projects/zlib/project.yaml's assets.bin")
        self.edit(**{"binary_asset.release": None, "source_asset.src.release": "v2026.10.0"})
        self.assertFound("source_asset is not projects/zlib/project.yaml's assets.src and assets.src_manifest")

    def test_licence_texts_are_exactly_the_components(self):
        lic = "proofs/zlib/checksum_fuzzer/provenance/LICENSES/"
        self.t.write(lic + "extra-LICENSE", "another text\n")
        self.assertFound("LICENSES/ is not the texts licence.components names: not named LICENSES/extra-LICENSE")
        os.remove(self.t.path(lic + "extra-LICENSE"))
        os.remove(self.t.path(lic + "musl-COPYRIGHT"))
        self.assertFound("LICENSES/ is not the texts licence.components names: missing LICENSES/musl-COPYRIGHT")
        self.edit(**{"licence.components": []})
        self.assertFound("LICENSES/ is not the texts licence.components names")

    def test_an_upstream_licence_nobody_confirmed(self):
        self.edit(**{"upstream.licence": None})
        self.assertFound("upstream.licence is None: the record names the upstream licence")

    SRC = {"file": "zlib-src.tar.zst", "sha256": "5b" * 32}
    MANIFEST = {"file": "zlib-src.MANIFEST.tsv", "sha256": "5c" * 32}
    RECIPE = {"file": "recipe.tar.zst", "sha256": "5d" * 32}
    TOOLCHAIN = {"file": "toolchain-src.tar.zst", "sha256": "1" * 64}

    def test_a_copyleft_component_cites_its_source_as_the_facts_pin_it(self):
        """licence.source_bundle is Contract C1's list: each file by name and the SHA-256 that project.yaml's assets
        or release.yaml's recipes and sources pin it with, the project's source archive among them."""
        self.edit(**{"licence.components.0.licence": "GPL-2.0-or-later"})
        self.assertFound("a GPL- or LGPL-licensed component, and licence.source_bundle is 'not required by the "
                         "licences; ")
        self.edit(**{"licence.source_bundle": [self.SRC, self.MANIFEST, self.RECIPE]})
        self.assertEqual(self.records(), [])
        self.edit(**{"licence.source_bundle": [self.MANIFEST, self.RECIPE]})
        self.assertEqual(self.records(), ["records %s: licence.source_bundle does not cite zlib-src.tar.zst, the "
                                          "project's source archive" % RECORD])
        self.edit(**{"licence.source_bundle": [dict(self.SRC, sha256="0" * 64), self.MANIFEST]})
        self.assertEqual(self.records(), [
            "records %s: licence.source_bundle cites zlib-src.tar.zst (sha256 %s), which neither "
            "projects/zlib/project.yaml's assets nor release.yaml's recipes and sources pin with that sha256"
            % (RECORD, "0" * 64)])
        self.edit(**{"licence.source_bundle": [self.SRC, self.MANIFEST, self.TOOLCHAIN]})
        self.assertEqual(self.records(), [
            "records %s: licence.source_bundle cites toolchain-src.tar.zst (sha256 %s), which neither "
            "projects/zlib/project.yaml's assets nor release.yaml's recipes and sources pin with that sha256"
            % (RECORD, "1" * 64)])
        r = self.t.yaml("release.yaml")
        r["sources"] = {"release": "sources-v1",
                        "toolchain": {"file": "toolchain-src.tar.zst", "bytes": 1, "sha256": "1" * 64},
                        "sysroot": {"file": "sysroot-src.tar.zst", "bytes": 1, "sha256": "2" * 64}}
        self.t.put_yaml("release.yaml", r)
        self.assertEqual(self.records(), [])

    def test_a_source_bundle_that_is_not_contract_c1_s_list(self):
        self.edit(**{"licence.components.0.licence": "LGPL-2.1-only"})
        text = "https://github.com/theorem-labs/oss-verify-proofs/releases/tag/v2026.11.0: `zlib-src.tar.zst`"
        for name, bundle in (("the text before C1", text), ("an empty list", []),
                             ("an entry that names a release", [dict(self.SRC, release="v2026.11.0")]),
                             ("a sha256 that is not 64 hex digits", [dict(self.SRC, sha256="5b")])):
            with self.subTest(bundle=name):
                self.edit(**{"licence.source_bundle": bundle})
                found = self.records()
                self.assertEqual(len(found), 1, found)
                self.assertIn("licence.source_bundle is %.80r, not a list of {file, sha256} entries (Contract C1"
                              % (bundle,), found[0])
        self.edit(**{"licence.source_bundle": [self.SRC, self.MANIFEST, self.SRC]})
        self.assertEqual(self.records(), ["records %s: licence.source_bundle cites zlib-src.tar.zst more than once"
                                          % RECORD])

    def test_a_patch_that_is_not_build_glue(self):
        """c-gate-plants W4 (verification v126): the plant, a patch that is not build glue.  The same record with its
        patch's class as add_build_record writes it gives no records finding; with the planted class, the rule records
        names the record, the patch and its class."""
        self.assertEqual(self.records(), [])
        self.edit(**{"recipe.patches.0.class": "Security fix."})
        self.assertEqual(self.records(), ["records %s: recipe.patches are not all build glue: 0001-build.patch "
                                          "(Security fix.)" % RECORD])

    def test_overlay_files_are_the_manifests(self):
        recipe = "proofs/zlib/checksum_fuzzer/provenance/recipe/"
        body = b"#!/bin/sh\nmake\n"
        self.t.write(recipe + "targets/checksum_fuzzer/build.sh", body, "wb")
        self.t.write(recipe + "MANIFEST.tsv", "path\tsha256\tkind\ntargets/checksum_fuzzer/build.sh\t%s\tours\n"
                     % hashlib.sha256(body).hexdigest())
        self.edit(**{"recipe.overlay": ["targets/checksum_fuzzer/build.sh"]})
        self.assertEqual(self.records(), [])
        self.t.write(recipe + "targets/checksum_fuzzer/build.sh", "#!/bin/sh\nmake all\n")
        self.assertFound("recipe.overlay files missing, or not of the sha256 recipe/MANIFEST.tsv gives: "
                         "targets/checksum_fuzzer/build.sh")
        self.edit(**{"recipe.overlay": ["../PROVENANCE.md"]})
        self.assertFound("recipe.overlay files missing, or not of the sha256 recipe/MANIFEST.tsv gives: "
                         "../PROVENANCE.md")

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
    GLUE = b"--- a/Makefile\n+++ b/Makefile\n@@ -1 +1 @@\n-CC = cc\n+CC = clang\n"
    # the names the port gives them, in the form of zlib's port
    FIX_NAME, GLUE_NAME = "zlib-checksum_fuzzer.0001-port-fix.patch", "zlib-checksum_fuzzer.0002-build.patch"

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

    def test_a_not_a_defect_entry_with_the_bytes_is_accepted(self):
        entry_patch(self.t, "zlib", "port-build", self.GLUE_NAME, self.GLUE, upstream="not-a-defect")
        self.carry((self.GLUE_NAME, self.GLUE))
        self.assertEqual(self.found(), [])

    def test_a_public_findings_entry_under_another_name_is_accepted_with_and_without_its_finding(self):
        """The public finding's own patches entry, named by its slug, has the patch's bytes and its report's url, and
        names a file other than the port's name for the patch."""
        add_findings(self.t)
        public_patch(self.t)
        finding = self.t.yaml(FINDING + "/finding.yaml")
        with open(self.t.path(FINDING, finding["patch"]), "rb") as f:
            data = f.read()
        entry = self.t.yaml("projects/zlib/project.yaml")["patches"][-1]
        name = "zlib-checksum_fuzzer.0001-stand-in-abort.patch"
        self.assertEqual((finding["state"], entry["id"], entry["upstream"], entry["url"]),
                         ("public", "stand-in-abort", "reported", finding["upstream"]))
        self.assertNotEqual(entry["file"], name)
        self.carry((name, data))
        self.assertEqual(self.found(), [])
        shutil.rmtree(self.t.path("findings"))
        self.assertEqual(self.found(), [])

    def test_bytes_that_no_entry_has_are_refused(self):
        self.carry((self.FIX_NAME, self.FIX))
        refusal = self.assertRefused("port.patches[0] %s" % self.FIX_NAME,
                                     "no patches entry of projects/zlib/project.yaml has its bytes")
        with self.subTest(release=True):
            self.assertEqual(self.found(release=True).count(refusal), 1)

    def test_bytes_that_no_entry_has_are_refused_under_changed_only(self):
        """As pr.yml's lint runs: on a committed tree, with --changed-only, after a change of the record alone."""
        base = git_repo(self.t.root)
        self.carry((self.FIX_NAME, self.FIX))
        self.assertEqual({p for p in lint.changed_since(self.t.root, base)
                          if not p.startswith(os.path.dirname(RECORD) + "/")}, set())
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertRefused("port.patches[0] %s" % self.FIX_NAME,
                               "no patches entry of projects/zlib/project.yaml has its bytes", changed_only=base)

    def test_a_reported_entry_with_no_url_is_refused(self):
        entry_patch(self.t, "zlib", "port-fix", self.FIX_NAME, self.FIX, upstream="reported")
        self.carry((self.FIX_NAME, self.FIX))
        self.assertRefused("port.patches[0] %s" % self.FIX_NAME, "patches[1] %s (upstream reported, no url)"
                           % self.FIX_NAME)

    def test_an_entry_that_names_the_file_with_other_bytes_is_refused(self):
        """A match by name would accept it: the patches entry names the port's file, and its file holds other text."""
        entry_patch(self.t, "zlib", "port-fix", self.FIX_NAME, self.GLUE, upstream="reported", url=self.URL)
        self.carry((self.FIX_NAME, self.FIX))
        self.assertRefused("port.patches[0] %s" % self.FIX_NAME,
                           "no patches entry of projects/zlib/project.yaml has its bytes")

    def test_port_patches_out_of_the_series_order_are_refused(self):
        entry_patch(self.t, "zlib", "port-fix", self.FIX_NAME, self.FIX, upstream="reported", url=self.URL)
        entry_patch(self.t, "zlib", "port-build", self.GLUE_NAME, self.GLUE)
        self.carry((self.FIX_NAME, self.FIX), (self.GLUE_NAME, self.GLUE))
        self.assertEqual(self.found(), [])
        patches = self.t.yaml(RECORD)["port"]["patches"]
        self.set_port(patches=patches[::-1])
        refusal = self.assertRefused("port.patches lists %s, %s" % (self.GLUE_NAME, self.FIX_NAME),
                                     "%sseries" % COPY, "lists %s, %s" % (self.FIX_NAME, self.GLUE_NAME))
        with self.subTest(release=True):
            self.assertEqual(self.found(release=True).count(refusal), 1)
        with self.subTest("the record lists no patch, and its series lists one"):
            self.carry()
            self.t.write(COPY + "series", self.FIX_NAME + "\n")
            self.assertRefused("port.patches lists no patch", "%sseries" % COPY, "lists %s" % self.FIX_NAME)

    def test_port_patches_with_no_series_copy_are_refused(self):
        entry_patch(self.t, "zlib", "port-fix", self.FIX_NAME, self.FIX, upstream="reported", url=self.URL)
        self.carry((self.FIX_NAME, self.FIX))
        os.remove(self.t.path(COPY + "series"))
        self.assertRefused("port.patches lists %s" % self.FIX_NAME, "no copy of the port's series",
                           "%sseries" % COPY)

    def test_a_project_held_whole_or_private_is_not_judged(self):
        """A patch that no patches entry has: a project held back whole may carry undisclosed patches."""
        self.carry((self.FIX_NAME, self.FIX))
        with self.subTest(hold="a patched finding"):
            add_findings(self.t)
            self.assertEqual(facts.hold(facts.load(self.t.root)).held, {"zlib"})
            self.assertEqual(self.found(), [])
            shutil.rmtree(self.t.path("findings"))
        with self.subTest(hold="release: private"):
            y = self.t.yaml("projects/zlib/project.yaml")
            self.t.put_yaml("projects/zlib/project.yaml", dict(y, release="private"))
            self.assertEqual(facts.hold(facts.load(self.t.root)).private, {"zlib"})
            self.assertEqual(self.found(), [])

    def test_a_project_held_only_by_private_harnesses_is_judged(self):
        """As zlib is on main: it holds a fuzz target, and ships the others."""
        y = self.t.yaml("projects/zlib/project.yaml")
        self.t.put_yaml("projects/zlib/project.yaml", dict(y, private_harnesses=["api-driver"]))
        held = facts.hold(facts.load(self.t.root))
        self.assertEqual((held.whole, held.harnesses), (set(), {"zlib": ("api-driver",)}))
        self.carry((self.FIX_NAME, self.FIX))
        self.assertRefused("port.patches[0] %s" % self.FIX_NAME,
                           "no patches entry of projects/zlib/project.yaml has its bytes")

    def test_an_enrolled_project_held_only_by_statements_is_judged(self):
        """An enrolled project whose only holding finding is open, held as test_hold.EnrolledHold holds one: it ships
        its binaries, with the statements the finding names held back."""
        add_findings(self.t)
        y = self.t.yaml("projects/zlib/project.yaml")
        self.t.put_yaml("projects/zlib/project.yaml", dict(y, enrolled=True))
        y = self.t.yaml(FINDING + "/finding.yaml")
        normal = y["control"]["plain"]
        y.update(state="open", statements=["asan_agrees"],
                 input={"plain": dict(normal), "asan": dict(normal, stdout_sha256="c0" * 32)},
                 control={"plain": dict(normal), "asan": dict(normal)})
        self.t.put_yaml(FINDING + "/finding.yaml", y)
        self.t.write("findings/zlib/checksum_fuzzer/series", "")
        align_unpatched_pins(self.t)
        held = facts.hold(facts.load(self.t.root))
        self.assertEqual(held.whole, set())
        self.assertIn("checksum_fuzzer/asan_agrees", held.statements["zlib"])
        self.carry((self.FIX_NAME, self.FIX))
        self.assertRefused("port.patches[0] %s" % self.FIX_NAME,
                           "no patches entry of projects/zlib/project.yaml has its bytes")

    def test_a_malformed_port_patches_entry_is_refused(self):
        entry_patch(self.t, "zlib", "port-fix", self.FIX_NAME, self.FIX, upstream="reported", url=self.URL)
        self.carry((self.FIX_NAME, self.FIX))
        self.assertEqual(self.found(), [])
        good = self.t.yaml(RECORD)["port"]["patches"][0]
        for what, entry in (("a file name alone", self.FIX_NAME), ("no sha256", {"file": self.FIX_NAME}),
                            ("a sha256 in upper case", dict(good, sha256=good["sha256"].upper())),
                            ("a sha256 of 40 digits", dict(good, sha256=good["sha256"][:40])),
                            ("a path for a file name", dict(good, file="../" + self.FIX_NAME))):
            with self.subTest(entry=what):
                self.set_port(patches=[entry])
                found = self.found()
                self.assertEqual(len([f for f in found if f.startswith("records %s: port.patches[0] is " % RECORD)
                                      and "not a mapping of a patch file name and its sha256" in f]), 1, found)
        for value in (dict(good), self.FIX_NAME, None):
            with self.subTest(patches=value):
                self.set_port(patches=value)
                self.assertRefused("port.patches is ", "not a list")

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
        """An unfinished value, and a fuzz target with a proof and no build record."""
        edit(self.t, self.records[0], lambda r: r["upstream"].update(licence_evidence="TODO: read LICENSE"))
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

    def test_a_record_that_keeps_no_copy_says_nothing(self):
        """Without the maintainers' own file nothing here knows whether they take part, so the field stands."""
        self.assertEqual(self.found(), [])
        self.enrolled(True)
        self.assertEqual(self.found(), [])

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

    def test_false_is_never_written(self):
        """Absence is the negative; a second spelling of it would let the two disagree."""
        for unit in self.UNITS:
            self.copied("n/a", unit)
        self.enrolled(False)
        self.assertEqual(self.found(), [("enrolled is False: the only value is true, and a project whose "
                                         "maintainers do not take part has no such field")])

    def test_a_record_of_another_port_commit_says_nothing(self):
        """Such a record holds the maintainers' file at its own commit, not at the one build.oss_verify names."""
        for unit in self.UNITS:
            self.copied(self.CONTACT, unit)
            rel = self.records[unit]
            r = self.t.yaml(rel)
            r["port"]["commit"] = "e" * 40
            self.t.put_yaml(rel, r)
        self.assertEqual(self.found(), [])

    def test_the_records_of_one_port_commit_must_agree(self):
        self.copied(self.CONTACT, self.UNITS[0])
        self.copied("n/a", self.UNITS[1])
        self.assertEqual(self.found(), ["the build records disagree on the maintainers' primary_contact: %s names "
                                        "one, and %s names none or n/a"
                                        % (self.copy(self.UNITS[0]), self.copy(self.UNITS[1]))])

    def test_the_rule_is_the_one_the_enrollment_writes_by(self):
        """tools/enroll/facts.py's enrolled_fields is the writer, and the two spell one rule.  This test cannot
        call it: `oft release-tree` ships tools/ and these tests but removes tools/enroll/, so an import of it
        would break every shipped run.  So each case here is one of that function's, read from its source.

        The last three are YAML's null, which both sides call nobody by the same list (`""`, `n/a`, `null`).
        Lower-case `null` is None to both loaders; `NULL` and `Null` are not, and are the reason that list has
        `null` in it.  yamlio, which `oft lint` reads the copy with, leaves those two as text, where the
        enrollment's PyYAML makes all three None (tools/enroll/tests/test_facts.py has the writer's cases)."""
        for contact, party in ((self.CONTACT, True), ("n/a", False), ("N/A", False), ("", False), (None, False),
                               (" someone" + "@" + "example.invalid ", True), ("null", False), ("NULL", False),
                               ("Null", False)):
            self.assertIs(lint.takes_part(contact), party, contact)

    def test_a_contact_the_two_loaders_read_differently_is_nobody(self):
        """`primary_contact: NULL` is text to yamlio and None to the enrollment's PyYAML; the field stays off."""
        for unit in self.UNITS:
            self.t.write(self.copy(unit), "repo: https://github.com/madler/zlib#%s\nprimary_contact: NULL\n" % ("5" * 40))
        self.assertEqual(self.found(), [])
        self.enrolled(True)
        self.assertEqual(self.found(), ["%s names no primary_contact, so remove `enrolled`, which no seeded "
                                        "project has" % self.copy(self.UNITS[0])])


if __name__ == "__main__":
    unittest.main()
