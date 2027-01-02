"""The pins of images and models of one tree, each held to what it stands for.

  lps_pin.py --map FILE --tree TAR... --moves FILE --images TAR --image-files FILE --models TAR --gh ARCHIVE
             --trusted-root FILE --repository OWNER/NAME

release.yaml, project.yaml and harness.yaml files name checker images and the commits of the process model that they
were built from; release.yaml names the runner image, and Buck2's local configuration the test image. Each image must
be one that images.yml built and attested on main, and each model the one that its pin names, on every run. An image
whose pin moved is also held to this tree: to the files that it was built from, to its package list and to its labels.
A moved test image must also be small enough for the build service.

  --map          {path of the tree: file}, and --tree, archives of further files of the tree
  --moves        moves.py's answer for the pins. A file of the tree that its list does not name is refused: a change of
                 that file would move no pin
  --images       images.json with its bundles, manifests and configurations: each image's attestations, not verified,
                 and the files of the commits that they name
  --image-files  {image: {"manifest": file, "config": file, "facts": file}} by the rows of IMAGES (images.bzl). An image
                 with no row has its manifest and its configuration of --images, which its name's digest pins: so a
                 runner moves in one change, whose row the base's copy of this check does not know. A checker needs the
                 facts too, so its row comes one change before its pin
  --models       objects, the git objects of the models' commits, as buck2/internal/ci/commit_archive.py writes them
  --gh           the release archive of GitHub's client, which verifies the attestations with no network
  --repository   the repository whose images.yml built and attested each image

It prints what it checked, and each fault on stderr with exit 1.

A change of this file, or of one that it loads, is judged by the base's copy too, over the change's pins
(buck2/rules/base/names.bzl, BASE_CHECKS), so that no change passes by a check that it weakened.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zlib

import yaml

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
from oft import model, unitmodel, yamlio  # noqa: E402

_spec = importlib.util.spec_from_file_location("moves", os.path.join(HERE, "moves.py"))
moves_of = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(moves_of)
tests_image = moves_of.tests_image
listed = moves_of.program(os.path.join(HERE, "listed.py")).listed

REF = "refs/heads/main"
IDENTITY = "https://github.com/%s/.github/workflows/images.yml@" + REF
PREDICATE = "https://slsa.dev/provenance/v1"
MODEL = "https://github.com/theorem-labs/rocq-linux-process-semantics"
RECIPE, RUNNER_RECIPE = "toolchain/checker.Dockerfile", "toolchain/runner.Dockerfile"
RELEASE_CUT, MODEL_YAML = "toolchain/lps-core.paths", "tools/oft/model.yaml"
ROCQ_LABEL = "oss-fuzz-theorems.rocq."
TREE_LABEL = "oss-fuzz-theorems.tools.tree"
INDEXES = ("application/vnd.oci.image.index.v1+json", "application/vnd.docker.distribution.manifest.list.v2+json")
MANIFESTS = ("application/vnd.oci.image.manifest.v1+json", "application/vnd.docker.distribution.manifest.v2+json")
# The build service's router admits an image of at most this many bytes, by the sizes that its manifest gives.
ADMITTED = 4 << 30
VERSION = re.compile(r"[0-9A-Za-z][0-9A-Za-z+._~-]*")
STRICT_PIN = re.compile(r"[0-9a-f]{64}")
# The stock Rocq of toolchain/checker.Dockerfile, which images.yml's rule replaces in a build from Theorem's fork.
STOCK_ROCQ = ("rocq-runtime.9.2.0", "rocq-core.9.2.0")


class Refused(Exception):
    """One fault, which ends the rule that finds it."""


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def text_of(root, rel):
    text = model.read_text(root, rel)
    if text is None:
        raise Refused("%s is missing or unreadable" % rel)
    return text


def gh_program(archive, folder):
    """The path of gh, taken out of its release archive into folder."""
    out = os.path.join(folder, "gh")
    with tarfile.open(archive) as tar, open(out, "wb") as f:
        found = [m for m in tar if m.isreg() and re.fullmatch(r"gh_[0-9.]+_linux_amd64/bin/gh", m.name)]
        if len(found) != 1:
            raise Refused("%s holds %d files <release>/bin/gh, not one" % (archive, len(found)))
        shutil.copyfileobj(tar.extractfile(found[0]), f)
    os.chmod(out, 0o755)
    return out


def attested_commits(manifest, bundle, gh, trusted_root, repository):
    """The commits, sorted, at which images.yml on main of repository built the image of the file manifest, by the
    attestations of the file bundle that gh verifies; none where its answer has another form. Refused, with gh's last
    line, when it verifies none."""
    with tempfile.TemporaryDirectory() as home:
        # The file and its bundle, never oci://<image>: for that gh reads the registry even where it has a bundle.
        done = subprocess.run(
            [gh, "attestation", "verify", manifest, "--bundle", bundle, "--custom-trusted-root", trusted_root,
             "--repo", repository, "--cert-identity", IDENTITY % repository, "--source-ref", REF,
             "--predicate-type", PREDICATE, "--format", "json"],
            env={"HOME": home, "GH_CONFIG_DIR": home}, capture_output=True, text=True)
    if done.returncode:
        raise Refused((done.stderr.strip() or "exit %d" % done.returncode).splitlines()[-1])
    try:
        return sorted({str(row["verificationResult"]["signature"]["certificate"]["sourceRepositoryDigest"])
                       for row in json.loads(done.stdout)})
    except (KeyError, TypeError, ValueError):
        return []


def manifest_kind(data):
    """("index", "image" or "other", the words for its type) of a manifest's bytes. The kind comes from the bytes that
    the digest covers, never from a registry's header; OCI allows an index with no mediaType."""
    values, at, text = [], 0, data.decode("utf-8", "replace").strip()
    try:
        while at < len(text):
            value, end = json.JSONDecoder().raw_decode(text, at)
            values.append(value)
            at = end + len(text[end:]) - len(text[end:].lstrip())
    except ValueError:
        return "other", "not JSON"
    if len(values) != 1:
        return "other", "%d JSON values, not one" % len(values)
    body = values[0]
    if not isinstance(body, dict):
        kinds = {list: "array", str: "string", bool: "boolean", type(None): "null"}
        return "other", "a JSON %s, not an object" % kinds.get(type(body), "number")
    if "mediaType" in body:
        kind = body["mediaType"]
        return ("index", kind) if kind in INDEXES else ("image", kind) if kind in MANIFESTS else \
            ("other", "mediaType %s" % json.dumps(kind))
    if "manifests" in body:
        return "index", "no mediaType, with a manifests list"
    if isinstance(body.get("config"), dict) and isinstance(body.get("layers"), list):
        return "image", "no mediaType, with a config and layers"
    return "other", "no mediaType, and neither a manifests list nor a config and layers"


def lay_objects(archive, folder):
    """The git objects of archive as a bare repository at folder, each held to its id. A second reader of the form that
    buck2/python/git_objects.py reads, since nothing of tools/ imports buck2/."""
    subprocess.run(["git", "init", "-q", "--bare", "--template=", folder], check=True)
    at = 0
    while at < len(archive):
        end = archive.index(b"\n", at)
        oid, kind, size = archive[at:end].decode().split()
        at = end + 1 + int(size)
        data = b"%s %s\0" % (kind.encode(), size.encode()) + archive[end + 1:at]
        if hashlib.sha1(data).hexdigest() != oid:
            raise Refused("the models' object %s has other bytes" % oid)
        path = os.path.join(folder, "objects", oid[:2], oid[2:])
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(zlib.compress(data, 1))
    return folder


class Pin:
    """One checker image with the model that its files name. `sha256` and `paths`, the model's hash and cut, are None
    until the model is held."""

    def __init__(self, image, of, commit, record, moved):
        self.image, self.of, self.commit, self.record, self.moved = image, of, commit, record, moved
        self.sha256 = self.paths = None


class Check:
    def __init__(self, root, moves, images, model_git, gh, trusted_root, repository):
        self.root, self.moves, self.images, self.model_git = root, moves, images, model_git
        self.gh, self.trusted_root, self.repository = gh, trusted_root, repository
        self.faults, self.commits, self.bad_manifests = [], {}, set()

    def hold(self, rule, *args):
        """rule's answer; a fault that it raises joins the others, and None is the answer."""
        try:
            return rule(*args)
        except Refused as e:
            self.faults.append(str(e))
            return None

    def run(self):
        for path in moves_of.BUILT_FROM:
            if moves_of.object_id(os.path.join(self.root, path)) != self.moves["objects"][path]:
                self.faults.append("the check has another %s than the tree whose pins it holds" % path)
        release = self.hold(self.release)
        if release is not None:
            pin, runner = release
            self.hold(self.attested, pin.image, pin.of)
            self.hold(self.release_model, pin)
            self.checkers([pin])
            self.hold(self.attested, runner, "release.yaml's images.runner")
            if self.moves["runner_moved"]:
                self.hold(self.built_from, runner, "tests/toy")
                self.hold(self.built_from, runner, RUNNER_RECIPE)
                self.hold(self.runner_label, runner)
        image = self.hold(self.tests_image)
        if image:
            self.hold(self.attested, image, "tests_image of Buck2's local configuration")
            if self.moves["tests_moved"]:
                self.hold(self.built_from, image, "buck2/python/image")
                self.hold(self.admitted, image, "tests_image of Buck2's local configuration")
        self.checkers(self.hold(self.own_pins) or [])
        return self.faults

    def release(self):
        try:
            data = yaml.safe_load(text_of(self.root, "release.yaml"))
            images = data["images"]
            return (Pin(str(images["checker"]), "release.yaml's images.checker", data["semantics"]["commit"],
                        images.get("checker_build"), self.moves["checker_moved"]), str(images["runner"]))
        except (AttributeError, KeyError, TypeError, yaml.YAMLError) as e:
            raise Refused("release.yaml names no model with a checker and a runner image: %r" % e) from None

    def file(self, image, kind, of):
        """The bytes of image's manifest or configuration, by the digests from the image's name on."""
        files = self.images.get(image, {})
        if kind not in files:
            raise Refused("%s, %s, is no image that the build knows: neither its row of IMAGES (images.bzl) nor the "
                          "reads job gives its %s" % (image, of, kind))
        with open(files[kind], "rb") as f:
            data = f.read()
        want = image.rpartition("@sha256:")[2]
        if kind == "config":
            want = str((json.loads(self.file(image, "manifest", of)).get("config") or {}).get("digest"))[7:]
        if sha256(data) != want:
            raise Refused("the %s of %s, %s, has the SHA-256 %s, not %s" % (kind, image, of, sha256(data), want))
        return data

    def facts(self, image, of):
        if "facts" not in self.images.get(image, {}):
            raise Refused("%s, %s, has no list of its packages and model files. A checker moves in two changes: first "
                          "add its row to IMAGES (images.bzl) in a change of its own, and once that change is merged, "
                          "move the pin" % (image, of))
        with open(self.images[image]["facts"], encoding="utf-8") as f:
            return json.load(f)

    def attested(self, image, of):
        """The rule on every image: images.yml built and attested it on main. One that a file names twice is verified
        once, and named with the first."""
        if image in self.commits:
            return
        self.commits[image] = None
        self.file(image, "manifest", of)
        if "bundle" not in self.images[image]:
            raise Refused("%s, %s, has no attestation in the reads job's answer" % (image, of))
        try:
            commits = attested_commits(self.images[image]["manifest"], self.images[image]["bundle"], self.gh,
                                       self.trusted_root, self.repository)
        except Refused as e:
            raise Refused("gh attestation verify refused %s: %s is no image images.yml built and attested on main (gh: "
                          "%s; an authority of GitHub that is newer than the trusted root needs a new line of `gh "
                          "attestation trusted-root`)" % (image, of, e)) from None
        if not commits:
            raise Refused("gh attestation verify passed %s and named no commit images.yml built it at" % image)
        for commit in commits:
            if not model.COMMIT.fullmatch(commit):
                raise Refused("the attestation of %s names %r as the commit images.yml built it at, not a commit"
                              % (image, commit))
            if commit not in self.images[image]["builds"]:
                raise Refused("the reads job read no files of %s, the commit images.yml built %s at" % (commit, image))
        self.commits[image] = commits
        print("%s, %s: images.yml built it on refs/heads/main at %s" % (image, of, " ".join(commits)))

    def built_at(self, image, commit, path):
        """{"oid"} and a file's "text", or {} where the commit that built image has none at path."""
        files = self.images[image]["builds"][commit]
        if path not in files:
            raise Refused("the reads job read no %s of %s, the commit images.yml built %s at" % (path, commit, image))
        return files[path] or {}

    def built_from(self, image, path):
        """A moved image was built from this tree's path. Only the runner's self-test may be missing, on both sides."""
        here = self.moves["objects"][path]
        for commit in self.commits[image] or ():
            there = self.built_at(image, commit, path).get("oid")
            if there != here or here is None and path != "tests/toy":
                raise Refused("%s was built from another %s than this change's: images.yml built it at %s, whose %s is "
                              "%s, and this change's is %s" % (image, path, commit, path, there or "none", here or "none"))

    def admitted(self, image, of):
        data = self.file(image, "manifest", of)
        kind, what = manifest_kind(data)
        body = json.loads(data) if kind == "image" else {}
        if not isinstance(body.get("config"), dict) or not isinstance(body.get("layers"), list):
            raise Refused("%s, %s, is no manifest with a config and layers (%s), so its size is not known"
                          % (image, of, what))
        sizes = [part.get("size") if isinstance(part, dict) else None for part in (body["config"], *body["layers"])]
        for size in sizes:
            if type(size) not in (int, float) or not float(size).is_integer() or size < 0:
                raise Refused("the manifest of %s, %s, gives a size of %s, not a whole number"
                              % (image, of, json.dumps(size)))
        if sum(sizes) > ADMITTED:
            raise Refused("the layers and the config of %s, %s, are %d bytes together, over 4 GiB, the bound of the "
                          "build service's router" % (image, of, sum(sizes)))

    def runner_label(self, image):
        labels = self.labels(image, "release.yaml's images.runner")
        tree = labels.get(TREE_LABEL, "none")
        if not isinstance(tree, str) or not model.COMMIT.fullmatch(tree):
            raise Refused("the runner image %s names no git tree of the tools/oft it carries: its label %s is '%s'"
                          % (image, TREE_LABEL, tree))

    def labels(self, image, of):
        labels = (json.loads(self.file(image, "config", of)).get("config") or {}).get("Labels")
        if labels is not None and not isinstance(labels, dict):
            raise Refused("the labels of %s, %s, are not one JSON object: %r" % (image, of, labels))
        return labels or {}

    def tests_image(self):
        text = text_of(self.root, tests_image.LOCAL)
        try:
            image = tests_image.image_of(tests_image.value_of(text))
        except tests_image.Refused as e:
            raise Refused(str(e)) from None
        if not image:
            raise Refused("tests_image of %s names no image of %s by digest" % (tests_image.LOCAL, tests_image.NAME))
        return image

    def release_model(self, pin):
        """release.yaml's model, cut as the image build cuts it, has the hash that the Dockerfile pins."""
        repository = yaml.safe_load(text_of(self.root, "release.yaml"))["semantics"].get("repository")
        if repository != MODEL:
            raise Refused("release.yaml's semantics.repository is '%s'" % repository)
        if not isinstance(pin.commit, str) or not model.COMMIT.fullmatch(pin.commit):
            raise Refused("release.yaml's semantics.commit is '%s'" % pin.commit)
        # The value as the file has it, since a blank after it would be part of what the image build compares.
        pins = model.pins(text_of(self.root, RECIPE))
        if len(pins) != 1 or not STRICT_PIN.fullmatch(pins[0]):
            raise Refused("%s pins no one LPS_TREE_SHA256 of 64 lower-case hexadecimal characters: %s" % (RECIPE, pins))
        paths, got = self.cut({"cut": RELEASE_CUT}, pin)
        if got != pins[0]:
            raise Refused("the two pins name different models: release.yaml's semantics.commit %s hashes to %s, and %s "
                          "pins LPS_TREE_SHA256 %s" % (pin.commit, got, RECIPE, pins[0]))
        pin.sha256, pin.paths = got, paths

    def cut(self, line, pin):
        """(the pathspecs of line's cut in this tree, the hash of pin's model over them)."""
        try:
            paths = model.cut_pathspecs(line, self.root, lambda rel: model.read_text(self.root, rel))
            return paths, model.cut_sha256(self.model_git, pin.commit, paths)
        except model.ModelError as e:
            raise Refused("the model %s, of %s, cannot be cut: %s" % (pin.commit, pin.of, e)) from None

    def own_pins(self):
        """A Pin for each image, model and record that project.yaml and harness.yaml files name for their own, with
        every file that names them."""
        for rel in moves_of.projects.every_file(self.root):
            text_of(self.root, rel)
        try:
            files = model.own_files(self.root)
        except unitmodel.UnitModelError as e:
            raise Refused(str(e)) from None
        found = {}
        for where, own in sorted(files.items()):
            named = self.hold(self.own_pin, where, own)
            if named:
                record, moved = named
                found.setdefault((own.commit, own.checker, json.dumps(record, sort_keys=True)),
                                 [record, []])[1].append((where, moved))
        pins = [Pin(checker, "the images.checker of " + ", ".join(where for where, _ in files), commit, record,
                    any(moved for _, moved in files))
                for (commit, checker, _), (record, files) in found.items()]
        for pin in pins:
            named = [where for (_, checker, _), (_, files) in found.items() if checker == pin.image for where, _ in files]
            self.hold(self.attested, pin.image, "the images.checker of " + ", ".join(sorted(named)))
        held = {}
        for pin in pins:
            of = [p for p in pins if p.commit == pin.commit]
            if of[0] is pin:
                held[pin.commit] = self.hold(self.own_model, pin, ", ".join(sorted(p.of for p in of)))
            if held[pin.commit]:
                pin.sha256, pin.paths = held[pin.commit]
        return pins

    def own_pin(self, where, own):
        if own.semantics["repository"] != MODEL or not unitmodel.CHECKER_PATTERN.fullmatch(own.checker):
            raise Refused("%s must name the model of %s and its checker image by digest, "
                          "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>, not %s and %s"
                          % (where, MODEL, own.semantics["repository"], own.checker))
        harness = where.endswith("/harness.yaml")
        record = unitmodel.blocks(text_of(self.root, where), where, harness=harness)["images"].get("checker_build")
        if record is not None and not isinstance(record, dict):
            raise Refused("%s's images.checker_build is not a mapping, the record of its checker's fork build: %r"
                          % (where, record))
        return record, moves_of.projects.owner(where)[0] in self.moves["projects_moved"]

    def own_model(self, pin, of):
        """(the hash, the pathspecs) of a model that files name for their own: a line of model.yaml pins it."""
        data = yamlio.load(text_of(self.root, MODEL_YAML), MODEL_YAML)
        line = model.line_named(pin.commit, data)
        if line is None:
            raise Refused("%s names the model %s, and no line of %s has that commit" % (of, pin.commit, MODEL_YAML))
        paths, got = self.cut(line, pin)
        if got != line["sha256"]:
            raise Refused("the model %s, of %s, cut by its line of %s (%s), hashes to %s, not to the line's sha256 %s"
                          % (pin.commit, of, MODEL_YAML, model.cut_name(line), got, line["sha256"]))
        return got, paths

    def checkers(self, pins):
        for pin in pins:
            if pin.sha256:
                self.hold(self.holds_model, pin)
            if not pin.moved:
                continue
            if pin.image not in self.bad_manifests and self.hold(self.one_manifest, pin):
                self.hold(self.rocq_labels, pin)
            self.hold(self.packages, pin)
            if pin.sha256:
                self.rollback(pin)

    def holds_model(self, pin):
        got = self.facts(pin.image, pin.of)["lps_sha256"]
        if got != pin.sha256:
            raise Refused("%s, %s, was built from another model: its files hash to %s, and the pin of %s is %s"
                          % (pin.image, pin.of, got, pin.commit, pin.sha256))

    def one_manifest(self, pin):
        kind, what = manifest_kind(self.file(pin.image, "manifest", pin.of))
        if kind == "image":
            return True
        self.bad_manifests.add(pin.image)
        raise Refused("%s, %s, is %s (%s)%s: pin the digest of one image manifest in its place" % (
            pin.image, pin.of, *(("an image index or a manifest list", what, ", whose digest can resolve to a different "
                                  "child image on each platform") if kind == "index" else
                                 ("neither an image index nor one image manifest", what, ""))))

    def rocq_labels(self, pin):
        """images.yml labels a build from Theorem's fork of Rocq with its release, and the record beside the pin names
        the same one: without a record, the image has none of the labels."""
        names, rocq = ("repository", "tag", "commit"), (pin.record or {}).get("rocq")
        if pin.record is not None and not (isinstance(rocq, dict) and all(isinstance(rocq.get(n), str) for n in names)):
            raise Refused("the images.checker_build beside %s names no rocq.repository, rocq.tag and rocq.commit, each "
                          "text" % pin.of)
        labels = self.labels(pin.image, pin.of)
        for name in names:
            label = ROCQ_LABEL + name
            has, want = labels.get(label), rocq[name] if rocq else None
            if has == want:
                continue
            carries = "carries the label %s %s" % (label, json.dumps(has)) if has is not None else \
                "carries no label %s" % label
            self.faults.append("%s, %s, %s, and %s" % (pin.image, pin.of, carries, (
                "its images.checker_build names rocq.%s %s" % (name, json.dumps(want))) if pin.record else
                "no fork build is recorded beside it (images.checker_build)"))

    def packages(self, pin):
        """The image has the opam packages that the Dockerfile lists, each at its version. A build from the fork has
        the list of its record, which must be the Dockerfile's by images.yml's rule: so a record alone cannot pin a
        package that toolchain/ does not name."""
        lines = [l for l in text_of(self.root, RECIPE).splitlines() if l.startswith("ARG OPAM_PACKAGES=")]
        if len(lines) != 1:
            raise Refused("%s gives ARG OPAM_PACKAGES a value %d time(s): the checker image pins one list of opam "
                          "packages" % (RECIPE, len(lines)))
        quoted = re.fullmatch(r'ARG OPAM_PACKAGES="([^"]*)"', lines[0])
        pinned, by = quoted.group(1).split() if quoted else [], RECIPE
        if not pinned:
            raise Refused("%s's ARG OPAM_PACKAGES is not one quoted list of NAME.VERSION" % RECIPE)
        if pin.record is not None:
            pinned, by = self.fork_packages(pin, pinned), "the images.checker_build beside %s" % pin.of
        have = dict(p.partition(".")[::2] for p in self.facts(pin.image, pin.of)["opam"])
        for package in pinned:
            name, _, version = package.partition(".")
            if not name or not version:
                self.faults.append("the OPAM_PACKAGES of %s names '%s', not NAME.VERSION" % (by, package))
            elif have.get(name) != version:
                self.faults.append("%s, %s, holds %s, and %s pins %s" % (
                    pin.image, pin.of, "%s.%s" % (name, have[name]) if name in have else "no opam package " + name, by,
                    package))

    def fork_packages(self, pin, default):
        rocq, args = pin.record.get("rocq"), pin.record.get("build_args")
        version = rocq.get("opam_version") if isinstance(rocq, dict) else None
        listed = args.get("OPAM_PACKAGES") if isinstance(args, dict) else None
        if not all(isinstance(v, str) and v.strip() and "\n" not in v for v in (version, listed)):
            raise Refused("the images.checker_build beside %s names no rocq.opam_version and build_args.OPAM_PACKAGES, "
                          "each one line of text" % pin.of)
        if not VERSION.fullmatch(version):
            raise Refused("the images.checker_build beside %s names rocq.opam_version '%s', not one opam version"
                          % (pin.of, version))
        lacking = [p for p in STOCK_ROCQ if p not in default]
        if lacking:
            raise Refused("a fork build is recorded beside %s (images.checker_build), and %s's OPAM_PACKAGES lacks %s, "
                          "which images.yml's rule replaces in a fork build" % (pin.of, RECIPE, " ".join(lacking)))
        forked = {STOCK_ROCQ[0]: ["rocq-runtime." + version],
                  STOCK_ROCQ[1]: ["rocq-core." + version, "coq-core." + version]}
        rule = [p for package in default for p in forked.get(package, [package])]
        if listed.split() != rule:
            raise Refused("the images.checker_build.build_args.OPAM_PACKAGES beside %s is not %s's OPAM_PACKAGES by "
                          "images.yml's rule at the record's rocq.opam_version %s: the record lists '%s', and the rule "
                          "gives '%s'" % (pin.of, RECIPE, version, " ".join(listed.split()), " ".join(rule)))
        return rule

    def rollback(self, pin):
        """A moved checker was built from this tree's Dockerfile, less the pin of a model, at a commit that holds the
        model's cut. An image of an older recipe can accept a proof that this tree's refuses."""
        here = model.recipe(text_of(self.root, RECIPE))
        for commit in self.commits[pin.image] or ():
            if model.recipe(self.built_at(pin.image, commit, RECIPE).get("text")) != here:
                self.faults.append("%s, %s, was built from another %s than this change's, less its ARG "
                                   "LPS_TREE_SHA256= line: images.yml built it at %s"
                                   % (pin.image, pin.of, RECIPE, commit))
            held = self.hold(self.cuts_at, pin, commit)
            if held is not None and (pin.sha256, pin.paths) not in [cut[1:] for cut in held]:
                self.faults.append("%s, %s, was built at %s, which holds the model %s's cut as %s, not with this "
                                   "change's pathspecs %s and sha256 %s" % (
                                       pin.image, pin.of, commit, pin.commit,
                                       "; ".join("%s, sha256 %s over %s" % cut for cut in held) or "nothing",
                                       pin.paths, pin.sha256))

    def cuts_at(self, pin, commit):
        """(how, sha256, pathspecs) of each cut of pin's model that commit holds: as release.yaml's, by the Dockerfile
        and its cut file, and as the line of its model.yaml."""
        def text(path):
            return self.built_at(pin.image, commit, path).get("text")

        def paths(line):
            try:
                return model.cut_pathspecs(line, self.root, text)
            except model.ModelError:
                return False

        out, release = [], (model.pin(text(RECIPE) or ""), paths({"cut": RELEASE_CUT}))
        if release[0] is not None and release[1] is not False:
            out.append(("its %s and LPS_TREE_SHA256" % RELEASE_CUT, *release))
        try:
            line = model.line_named(pin.commit, yaml.safe_load(text(MODEL_YAML) or ""))
        except yaml.YAMLError:
            line = None
        if line is not None and paths(line) is not False:
            out.append(("its %s line for %s" % (MODEL_YAML, pin.commit), line.get("sha256"), paths(line)))
        return out


def check(root, moves, images, model_git, gh, trusted_root, repository):
    """The faults of the tree at root (the module's docstring). images joins, for each image, its files and what the
    reads job read of its attestations."""
    return Check(root, moves, images, model_git, gh, trusted_root, repository).run()


def unpack(archive, folder):
    with tarfile.open(archive) as tar:
        tar.extractall(folder, filter="data")
        return tar.getnames()


def lay_tree(root, files, archives, patterns):
    """The files of the tree at root; Refused for one that is no file, or that the list of the moves does not name."""
    paths = list(files)
    for path, source in files.items():
        if os.path.islink(source) or not os.path.isfile(source):
            raise Refused("%s is no regular file of the check's inputs" % path)
        target = os.path.join(root, path)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        shutil.copyfile(source, target)
    for archive in archives:
        paths += unpack(archive, root)
    unlisted = [path for path in paths if not listed(path, patterns)]
    if unlisted:
        raise Refused("the check reads %s, which MOVES of the base's names.bzl does not list, so a change of it would "
                      "move no pin: the list takes it one change earlier" % ", ".join(sorted(unlisted)))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    for flag in ("--map", "--moves", "--images", "--image-files", "--models", "--gh", "--trusted-root",
                 "--repository"):
        parser.add_argument(flag, required=True)
    parser.add_argument("--tree", action="append", default=[])
    args = parser.parse_args(argv)

    def given(path):
        with open(path, encoding="utf-8") as f:
            return json.load(f)

    with tempfile.TemporaryDirectory() as work:
        root, reads, objects = (os.path.join(work, name) for name in ("tree", "images", "models"))
        os.mkdir(root)
        try:
            moves = given(args.moves)
            lay_tree(root, given(args.map), args.tree, moves["files"])
            unpack(args.images, reads)
            images = {image: dict(files) for image, files in given(args.image_files).items()}
            for image, answer in given(os.path.join(reads, "images.json")).items():
                row = images.setdefault(image, {})
                row.update(bundle=os.path.join(reads, answer["bundle"]), builds=answer["builds"])
                for kind in answer.keys() & {"manifest", "config"}:
                    row.setdefault(kind, os.path.join(reads, answer[kind]))
            unpack(args.models, objects)
            with open(os.path.join(objects, "objects"), "rb") as f:
                model_git = lay_objects(f.read(), os.path.join(work, "models.git"))
            faults = check(root, moves, images, model_git, gh_program(args.gh, work), args.trusted_root,
                           args.repository)
        except Refused as e:
            faults = [str(e)]
    for fault in faults:
        print("lps_pin: " + fault, file=sys.stderr)
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
