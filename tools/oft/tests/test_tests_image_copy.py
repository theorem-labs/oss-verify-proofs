"""tools/oft/ci/project-models/tests-image-copy.sh, the test image's copy in Artifact Registry, and the steps of
images.yml that copy and read it: the job copy's step that verifies the attestation of the digest -f copy_digest names
before it copies it, and verify-pins' step that reads the copy of the pinned digest.  The script copies and reads with
the real crane, here against a registry that crane serves on this machine (`crane registry serve`), seeded with images
whose digests the cases make themselves, so nothing reaches the network.  A Buck2 test action lays crane, and pr.yml's
tests job has none: the cases that run it skip outside an action where no crane is on PATH (NO_CRANE).  The cases of
`prepare`, whose download they stand in for, need none."""
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import unittest

from oft.tests import helpers, test_workflow_verdicts as verdicts
from oft.tests.helpers import REPO
from oft.tests.test_tests_image import LOCAL, PACKAGE, PLACEHOLDER, SCHEME, config

TEST_DATA = (
    "/.github/workflows/images.yml",
    "/tools/oft/ci/project-models/tests-image-copy.sh",
    "/tools/oft/ci/project-models/tests-image.py",
    "/tools/oft/model.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
    "/tools/oft/unitmodel.py",
    "/tools/oft/yamlio.py",
)
TEST_NAMED = ("/oft", "/release.yaml", "/tools", ".")
TEST_OUTSIDE = {"crane": "outside/crane"}
NO_ACTION_SKIP_REASONS = (
    "no crane on PATH: these cases copy and read with crane, which a test action lays and pr.yml's tests job does not "
    "install",
)

SCRIPT = os.path.join(REPO, "tools", "oft", "ci", "project-models", "tests-image-copy.sh")
# In a test action crane is the pinned release that TEST_OUTSIDE lays, named here whether it is laid or not, so that an
# action that lost it fails its cases.
CRANE = (os.path.join(os.path.dirname(os.path.abspath(__file__)), TEST_OUTSIDE["crane"], "crane")
         if os.environ.get("OSSV_TEST_ACTION") else shutil.which("crane"))
(NO_CRANE,) = NO_ACTION_SKIP_REASONS
# the test image's package and the copy's repository on the registry of a case, by their paths
SOURCE = PACKAGE.split("/", 1)[1]
COPY = "ar/ossv-test-images/oss-verify-tests"
# crane as the cases run it: ghcr.io/ is read as the case's registry (FAKE_GHCR), each call is logged to CRANE_LOG, and
# where MOVE_TAG_TO names an image, another writer moves the tag a copy wrote to that image right after the copy
CRANE_STAND_IN = r"""#!/bin/bash
args=("${@//ghcr.io\//$FAKE_GHCR/}")
echo "${args[*]}" >> "$CRANE_LOG"
"$REAL_CRANE" "${args[@]}" || exit
if [ "${args[0]}" = copy ] && [ -n "${MOVE_TAG_TO:-}" ]; then
  "$REAL_CRANE" copy "$MOVE_TAG_TO" "${args[-1]}" 2> /dev/null
fi
"""
# curl as `prepare` calls it: each call's arguments are logged to CURL_LOG, and the file of --output gets FAKE_ARCHIVE's
# bytes
CURL_STAND_IN = """#!%s
import os, sys
with open(os.environ["CURL_LOG"], "a") as f:
    f.write(" ".join(sys.argv[1:]) + "\\n")
with open(os.environ["FAKE_ARCHIVE"], "rb") as f, open(sys.argv[sys.argv.index("--output") + 1], "wb") as out:
    out.write(f.read())
""" % sys.executable


def pin(name):
    """The value of the script's line NAME=<value>, the pin of crane that `prepare` downloads."""
    with open(SCRIPT, encoding="utf-8") as f:
        return re.search(r"^%s=(\S+)$" % name, f.read(), re.M).group(1)


def blob(root, body):
    """body as a blob of the OCI layout root: its descriptor."""
    digest = hashlib.sha256(body).hexdigest()
    os.makedirs(os.path.join(root, "blobs", "sha256"), exist_ok=True)
    with open(os.path.join(root, "blobs", "sha256", digest), "wb") as f:
        f.write(body)
    return {"digest": "sha256:" + digest, "size": len(body)}


def layout(root, words):
    """An OCI layout at root of one image whose one layer is the word, where words is one word, or else of an index of
    one such image a word, each of another architecture: (the digest of its manifest or index, those bytes)."""
    manifests = []
    for arch, word in zip(("amd64", "arm64", "riscv64"), words):
        layer = blob(root, word.encode())
        config = blob(root, json.dumps({"architecture": arch, "os": "linux", "rootfs": {
            "type": "layers", "diff_ids": [layer["digest"]]}}).encode())
        body = json.dumps({"schemaVersion": 2, "mediaType": "application/vnd.oci.image.manifest.v1+json",
                           "config": dict(config, mediaType="application/vnd.oci.image.config.v1+json"),
                           "layers": [dict(layer, mediaType="application/vnd.oci.image.layer.v1.tar")]}).encode()
        manifests.append((body, dict(blob(root, body), mediaType="application/vnd.oci.image.manifest.v1+json",
                                     platform={"os": "linux", "architecture": arch})))
    if len(manifests) == 1:
        body, top = manifests[0]
    else:
        body = json.dumps({"schemaVersion": 2, "mediaType": "application/vnd.oci.image.index.v1+json",
                           "manifests": [d for _body, d in manifests]}).encode()
        top = dict(blob(root, body), mediaType="application/vnd.oci.image.index.v1+json")
    with open(os.path.join(root, "index.json"), "w") as f:
        json.dump({"schemaVersion": 2, "manifests": [top]}, f)
    with open(os.path.join(root, "oci-layout"), "w") as f:
        f.write('{"imageLayoutVersion": "1.0.0"}')
    return top["digest"], body


class Served:
    """A registry that crane serves on this machine for each case, empty when the case starts, and CRANE_STAND_IN as
    crane: serve() starts it under the case's directory and gives the variables that the stand-in and docker read."""

    def serve(self, bin_dir):
        log = os.path.join(self.dir, "registry.log")
        with open(log, "w") as f:
            server = subprocess.Popen([CRANE, "registry", "serve", "--address", "127.0.0.1:0"],
                                      stdout=subprocess.DEVNULL, stderr=f)
        self.addCleanup(server.wait)
        self.addCleanup(server.terminate)
        port, deadline = None, time.monotonic() + 60
        while port is None and time.monotonic() < deadline and server.poll() is None:
            with open(log) as f:
                port = re.search(r"serving on port (\d+)", f.read())
            if port is None:
                time.sleep(0.05)
        self.assertIsNotNone(port, "crane registry serve named no port in 60 s")
        self.host = "127.0.0.1:" + port.group(1)
        self.copy = self.host + "/" + COPY
        with open(os.path.join(bin_dir, "crane"), "w") as f:
            f.write(CRANE_STAND_IN)
        os.chmod(os.path.join(bin_dir, "crane"), 0o755)
        self.crane_log = os.path.join(self.dir, "crane.log")
        docker = os.path.join(self.dir, "docker-config")
        os.mkdir(docker)
        self.seeded = 0
        return {"REAL_CRANE": CRANE, "FAKE_GHCR": self.host, "CRANE_LOG": self.crane_log, "DOCKER_CONFIG": docker}

    def seed(self, *words):
        """An image (one word) or an index (more) made by layout(), pushed to the test image's package on this
        registry: (its digest, the bytes of its manifest or index)."""
        self.seeded += 1
        root = os.path.join(self.dir, "layout-%d" % self.seeded)
        digest, body = layout(root, words)
        subprocess.run([CRANE, "push", root, "%s/%s:seed-%d" % (self.host, SOURCE, self.seeded)], check=True,
                       capture_output=True, env=self.env)
        return digest, body

    def source(self, digest):
        return "%s/%s@%s" % (self.host, SOURCE, digest)

    def crane(self, *args):
        """The real crane's (exit, standard output)."""
        r = subprocess.run([CRANE, *args], capture_output=True, text=True, env=self.env)
        return r.returncode, r.stdout.strip()

    def script(self, *args, **env):
        """The script with args, and env beside the case's: (its exit, its output)."""
        r = subprocess.run(["bash", SCRIPT, *args], capture_output=True, text=True, env=dict(self.env, **env))
        return r.returncode, r.stdout + r.stderr

    def crane_calls(self):
        if not os.path.exists(self.crane_log):
            return []
        with open(self.crane_log) as f:
            return f.read().splitlines()


@unittest.skipUnless(CRANE, NO_CRANE)
class Registry(Served, unittest.TestCase):
    """The script run with the case's registry, and nothing else on PATH but the machine's own."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="oft-tests-image-copy-")
        self.addCleanup(tmp.cleanup)
        self.dir = tmp.name
        bin_dir = os.path.join(self.dir, "bin")
        os.mkdir(bin_dir)
        self.env = dict(os.environ, PATH=bin_dir + os.pathsep + os.environ["PATH"], **self.serve(bin_dir))


@unittest.skipUnless(CRANE, NO_CRANE)
class ServedStep(Served, verdicts.AttestationStandIn):
    """A step of images.yml run as GitHub runs it (StandIn.run_step), with AttestationStandIn's gh and the case's
    registry as ghcr.io and as Artifact Registry."""

    def setUp(self):
        super().setUp()
        self.served = self.serve(os.path.join(self.dir, "bin"))
        self.env = dict(os.environ, PATH=self.path, **self.served)

    def checkout(self, files=None):
        """A checkout of this tree's tools beside `files` {path: text}, in one commit."""
        checkout = tempfile.mkdtemp(dir=self.dir)
        os.symlink(os.path.join(REPO, "tools"), os.path.join(checkout, "tools"))
        for path, text in (files or {}).items():
            with open(os.path.join(checkout, path), "w") as f:
                f.write(text)
        helpers.git_repo(checkout)
        return checkout

    def run_served_step(self, s, env, cwd, text=None):
        """The step `s` (its text, or `text`) in `cwd`, given `env` beside the registry's variables and the copy's
        repository: (its exit, its output, its summary)."""
        return self.run_step(s["run"] if text is None else text,
                             dict(self.served, TESTS_COPY_REPOSITORY=self.copy, **env), cwd=cwd)


class Copy(Registry):
    def test_a_copy_keeps_the_digest_of_an_image_and_of_an_index(self):
        """The copy is the manifest as it is, an index too (no platform chosen): its tag names the digest, the copy
        read by that digest is the same bytes, and `read` finds it."""
        for name, words in (("an image", ("one",)), ("an index", ("amd64 layer", "arm64 layer"))):
            with self.subTest(copied=name):
                digest, body = self.seed(*words)
                tag = "copy-7-%d" % self.seeded
                rc, out = self.script("copy", self.source(digest), self.copy, tag)
                self.assertEqual(rc, 0, out)
                self.assertIn("%s copied to %s:%s, which names its digest" % (self.source(digest), self.copy, tag), out)
                self.assertIn("%s@%s: the copy, read by its digest" % (self.copy, digest), out)
                self.assertNotIn("::error::", out)
                self.assertEqual(self.crane("digest", "%s:%s" % (self.copy, tag)), (0, digest))
                self.assertEqual(self.crane("manifest", "%s@%s" % (self.copy, digest)), (0, body.decode()))
                rc, out = self.script("read", digest, self.copy)
                self.assertEqual(rc, 0, out)
                self.assertIn("%s@%s: the copy, read by its digest" % (self.copy, digest), out)

    def test_a_tag_that_names_another_image_when_it_is_read_back_fails_naming_both_digests(self):
        """Another writer moves the tag the copy wrote to another image before it is read back: the copy fails with
        one error that names both digests.  A copy that read nothing back would pass here."""
        digest, _ = self.seed("one")
        other, _ = self.seed("two")
        rc, out = self.script("copy", self.source(digest), self.copy, "copy-7-1", MOVE_TAG_TO=self.source(other))
        self.assertEqual(rc, 1, out)
        self.assertEqual(verdicts.errors_in(out), [
            "::error::the copy %s:copy-7-1 has the digest %s, not %s, the digest of %s"
            % (self.copy, other, digest, self.source(digest))])
        self.assertEqual(self.crane("digest", self.copy + ":copy-7-1"), (0, other))

    def test_a_tag_that_is_there_already_is_not_moved(self):
        digest, _ = self.seed("one")
        other, _ = self.seed("two")
        self.assertEqual(self.crane("copy", self.source(other), self.copy + ":copy-7-1")[0], 0)
        rc, out = self.script("copy", self.source(digest), self.copy, "copy-7-1")
        self.assertEqual(rc, 1, out)
        self.assertIn("refusing to clobber existing tag", out)
        self.assertIn("::error::crane copy of %s to %s:copy-7-1 failed" % (self.source(digest), self.copy), out)
        self.assertEqual(self.crane("digest", self.copy + ":copy-7-1"), (0, other))

    def test_a_read_of_a_copy_that_is_not_there_fails(self):
        """Nothing in the repository, or only another image there: `read` fails naming the repository and the
        digest, though the test image's package holds the digest."""
        digest, _ = self.seed("one")
        other, _ = self.seed("two")
        for name, held in (("nothing", None), ("another image", other)):
            with self.subTest(copy=name):
                if held:
                    self.assertEqual(self.crane("copy", self.source(held), self.copy + ":copy-7-1")[0], 0)
                rc, out = self.script("read", digest, self.copy)
                self.assertEqual(rc, 1, out)
                self.assertEqual(verdicts.errors_in(out), [
                    "::error::%s holds no copy of %s that crane can read: its error is above" % (self.copy, digest)])

    def test_a_wrong_call_exits_2_before_crane_runs(self):
        """An image by tag, a repository with a tag or a digest, one with no path, a tag crane cannot write, a short
        digest, a missing argument and another verb: each exits 2 with one error, and crane is never called."""
        digest = "sha256:" + "3c" * 32
        image = self.source(digest)
        for args in (("copy", self.host + "/" + SOURCE + ":latest", self.copy, "copy-7-1"),
                     ("copy", image, self.copy + ":copy", "copy-7-1"),
                     ("copy", image, "repository", "copy-7-1"),
                     ("copy", image, self.copy, "a tag"),
                     ("copy", image, self.copy),
                     ("read", "sha256:3c3c", self.copy),
                     ("read", digest, "%s@%s" % (self.copy, digest)),
                     ("push", image, self.copy),
                     ()):
            with self.subTest(args=args):
                rc, out = self.script(*args)
                self.assertEqual(rc, 2, out)
                self.assertEqual(len(verdicts.errors_in(out)), 1, out)
                self.assertEqual(self.crane_calls(), [])


class CopyDigestStep(ServedStep):
    """images.yml's job copy, its step that copies the digest -f copy_digest names, in a checkout of this tree's tools:
    an attested digest is copied under the run's tag and read back; one whose attestation gh refuses is not copied, and
    the same step with the verify left out copies it (the control).  The run's ref, the digest's form and gh are the
    job's first step's (ImagesAttestationTest.test_the_job_copy_takes_a_digest_on_main_alone)."""

    def setUp(self):
        super().setUp()
        self.step = verdicts.step(verdicts.load("images.yml")["jobs"]["copy"], verdicts.COPY_DIGEST)
        self.where = self.checkout()

    def run_copy_step(self, digest, refuse=(), text=None):
        """The step (its text, or `text`) given digest as -f copy_digest, the stand-in gh refusing the digests
        `refuse`: (its exit, its output, gh's verifies)."""
        self.assertEqual(sorted(self.step["env"]), ["DIGEST", "GH_TOKEN"])
        rc, out, _summary = self.run_served_step(self.step, {
            "GH_TOKEN": "t", "DIGEST": digest, "REFUSE": " ".join(refuse), "GITHUB_REPOSITORY": verdicts.REPOSITORY,
            "GITHUB_RUN_ID": "19876543210", "GITHUB_RUN_ATTEMPT": "2"}, self.where, text)
        verified = self.verified()
        self.forget()
        return rc, out, verified

    def test_an_attested_digest_is_copied_under_the_run_s_tag_and_read_back(self):
        digest, _ = self.seed("one")
        rc, out, verified = self.run_copy_step(digest)
        self.assertEqual(rc, 0, out)
        self.assertEqual(verified, [self.command(PACKAGE + "@" + digest)])
        self.assertIn("attestation verified: %s@%s" % (PACKAGE, digest), out)
        self.assertEqual(self.crane("digest", self.copy + ":copy-19876543210-2"), (0, digest))
        self.assertIn("%s@%s: the copy, read by its digest" % (self.copy, digest), out)

    def test_an_unattested_digest_is_refused_before_any_copy(self):
        digest, _ = self.seed("one")
        rc, out, verified = self.run_copy_step(digest, refuse=[digest])
        self.assertEqual(rc, 1, out)
        self.assertEqual(verified, [self.command(PACKAGE + "@" + digest)])
        self.assertEqual(verdicts.errors_in(out),
                         ["::error::gh attestation verify refused %s@%s: it is not copied" % (PACKAGE, digest)])
        self.assertEqual(self.crane_calls(), [])
        self.assertNotEqual(self.crane("digest", "%s@%s" % (self.copy, digest))[0], 0)
        # the control: the same step with its verify left out copies the digest gh refuses
        text, cut = re.subn(r"\n *if ! gh attestation verify .*?\n *fi(?=\n)", "", self.step["run"], flags=re.S)
        self.assertEqual(cut, 1)
        rc, out, verified = self.run_copy_step(digest, refuse=[digest], text=text)
        self.assertEqual(rc, 0, out)
        self.assertEqual(verified, [])
        self.assertEqual(self.crane("digest", self.copy + ":copy-19876543210-2"), (0, digest))


class VerifyPinsReadStep(ServedStep):
    """verify-pins' step that reads the copy of the test image tests_image pins, in a checkout whose Buck2 local
    configuration pins it: a pinned digest whose copy is there passes, read by that digest; one whose copy is absent
    fails naming the digest, also in a run whose verify step refused another pin; with no pin it says so and calls no
    crane."""

    ATTESTATION = verdicts.ImagesAttestationTest

    def setUp(self):
        super().setUp()
        self.job = verdicts.load("images.yml")["jobs"]["verify-pins"]
        self.step = verdicts.step(self.job, verdicts.COPY_READ)

    def pinned(self, digest):
        """Buck2's local configuration, with tests_image naming the test image's package at digest."""
        return {LOCAL: config(SCHEME + PACKAGE + "@" + digest)}

    def read(self, where):
        self.assertEqual(self.step["env"], {"PYTHONDONTWRITEBYTECODE": "1"})
        return self.run_served_step(self.step, {"PYTHONDONTWRITEBYTECODE": "1"}, where)

    def missing(self, digest):
        return ["::error::%s holds no copy of %s that crane can read: its error is above" % (self.copy, digest)]

    def test_a_pinned_digest_whose_copy_is_there_passes_read_by_that_digest(self):
        digest, _ = self.seed("one")
        self.assertEqual(self.crane("copy", self.source(digest), self.copy + ":copy-1-1")[0], 0)
        rc, out, _summary = self.read(self.checkout(self.pinned(digest)))
        self.assertEqual(rc, 0, out)
        self.assertIn("%s@%s: the copy, read by its digest" % (self.copy, digest), out)
        self.assertTrue([c for c in self.crane_calls() if "%s@%s" % (self.copy, digest) in c], self.crane_calls())

    def test_a_pinned_digest_with_no_copy_fails_naming_it(self):
        """The repository holds another image's copy alone, and the test image's package holds the digest."""
        digest, _ = self.seed("one")
        other, _ = self.seed("two")
        self.assertEqual(self.crane("copy", self.source(other), self.copy + ":copy-1-1")[0], 0)
        rc, out, _summary = self.read(self.checkout(self.pinned(digest)))
        self.assertEqual(rc, 1, out)
        self.assertEqual(verdicts.errors_in(out), self.missing(digest))

    def test_no_pin_says_so_and_calls_no_crane(self):
        for name, files in (("no such file", {}), ("another image", {LOCAL: config(PLACEHOLDER)})):
            with self.subTest(case=name):
                rc, out, _summary = self.read(self.checkout(files))
                self.assertEqual(rc, 0, out)
                self.assertIn("tests_image names no image of %s: no copy to read" % PACKAGE, out)
                self.assertEqual(verdicts.errors_in(out), [])
                self.assertEqual(self.crane_calls(), [])

    def test_a_run_whose_verify_step_refused_a_pin_still_names_a_missing_copy(self):
        """The verify step refuses release.yaml's checker pin and fails; the read, whose condition lets it run after a
        failed step (ImagesCopyTest), fails too, naming the pinned digest that has no copy: one run names both."""
        digest, _ = self.seed("one")
        a = self.ATTESTATION
        where = self.checkout(dict(self.pinned(digest), **{"release.yaml": a.release()}))
        verify = verdicts.step(self.job, a.VERIFY_PINS_STEP)
        values = {"GH_TOKEN": "t", "PYTHONPATH": "tools", "PYTHONDONTWRITEBYTECODE": "1"}
        env = {k: values[k] for k in verify.get("env", {})}
        rc, out, _summary = self.run_step(verify["run"], dict(env, GITHUB_REPOSITORY=verdicts.REPOSITORY,
                                                              REFUSE=a.PINNED[0]), cwd=where)
        self.assertEqual(rc, 1, out)
        self.assertIn("::error::images.checker %s: gh attestation verify refused it" % a.PINS["checker"], out)
        self.assertEqual(self.step["if"], "${{ !cancelled() }}")
        rc, out, _summary = self.read(where)
        self.assertEqual(rc, 1, out)
        self.assertEqual(verdicts.errors_in(out), self.missing(digest))


class Prepare(unittest.TestCase):
    """`prepare DIR`, with a stand-in curl that serves the archive: an archive whose sha256 is not the pinned one is
    refused before anything of it is extracted, and a call with no DIR or more than it before anything is
    downloaded."""

    VERSION, SHA256 = pin("CRANE_VERSION"), pin("CRANE_SHA256")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="oft-tests-image-copy-")
        self.addCleanup(tmp.cleanup)
        self.dir = tmp.name
        bin_dir = os.path.join(self.dir, "bin")
        os.mkdir(bin_dir)
        with open(os.path.join(bin_dir, "curl"), "w") as f:
            f.write(CURL_STAND_IN)
        os.chmod(os.path.join(bin_dir, "curl"), 0o755)
        self.curl_log = os.path.join(self.dir, "curl.log")
        self.archive = os.path.join(self.dir, "archive")
        self.env = dict(os.environ, PATH=bin_dir + os.pathsep + os.environ["PATH"], CURL_LOG=self.curl_log,
                        FAKE_ARCHIVE=self.archive)
        self.crane_dir = os.path.join(self.dir, "crane")

    def prepare(self):
        r = subprocess.run(["bash", SCRIPT, "prepare", self.crane_dir], capture_output=True, text=True,
                           env=self.env)
        return r.returncode, r.stdout + r.stderr

    def curl_calls(self):
        if not os.path.exists(self.curl_log):
            return []
        with open(self.curl_log) as f:
            return f.read().splitlines()

    def test_a_call_with_no_dir_or_more_than_it_exits_2_before_any_download(self):
        for args in ((), (self.crane_dir, "more")):
            with self.subTest(args=args):
                r = subprocess.run(["bash", SCRIPT, "prepare", *args], capture_output=True, text=True, env=self.env)
                self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
                self.assertEqual(len(verdicts.errors_in(r.stdout + r.stderr)), 1)
                self.assertEqual(self.curl_calls(), [])
                self.assertFalse(os.path.exists(self.crane_dir))

    def test_an_archive_of_another_sha256_is_refused_before_anything_of_it_is_extracted(self):
        """The archive is the pinned version's, from crane's release on GitHub; a release archive of another sha256,
        which holds a crane, fails with one error that names both, and no crane of it is left in DIR."""
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w:gz") as tar:
            crane = b"#!/bin/sh\necho a crane of no pinned release\n"
            member = tarfile.TarInfo("crane")
            member.size, member.mode = len(crane), 0o755
            tar.addfile(member, io.BytesIO(crane))
        body = buffer.getvalue()
        with open(self.archive, "wb") as f:
            f.write(body)
        rc, out = self.prepare()
        self.assertEqual(rc, 1, out)
        self.assertEqual(verdicts.errors_in(out), ["::error::the crane %s archive's sha256 is %s, not %s"
                                                   % (self.VERSION, hashlib.sha256(body).hexdigest(), self.SHA256)])
        [call] = self.curl_calls()
        self.assertTrue(call.endswith(" https://github.com/google/go-containerregistry/releases/download/v%s/"
                                      "go-containerregistry_Linux_x86_64.tar.gz" % self.VERSION), call)
        self.assertFalse(os.path.exists(os.path.join(self.crane_dir, "crane")))
        self.assertRegex(self.SHA256, r"^[0-9a-f]{64}$")
        self.assertRegex(self.VERSION, r"^\d+\.\d+\.\d+$")


if __name__ == "__main__":
    unittest.main()
