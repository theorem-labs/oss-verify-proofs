"""tools/oft/model.py, read with git from local repositories (no network), lint rules `model` and `pins`, which run
with --release on what model.Public reads, and the words `ossv-gate publish` refuses a file at another model with
(not_the_default, R2 of OSSV-775, which OSSV-798 keeps on that route alone)."""
import os
import subprocess
import tempfile
import unittest

from oft import facts, model, unitmodel
from oft.tests import helpers
from oft.tests.helpers import B_CHECKER, FIXTURE_LPS_TREE, REPO, Public, Tree, add_build_record
from oft.tests.test_records import add_proof
from oft.tests.test_unitmodel import (AT_A, AT_B, DEFAULT_CHECKER, OWN_YAML as UNIT_OWN_YAML, PUB_YAML as UNIT_PUB_YAML,
                                      RELEASE, at_b)

GIT = ["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"]
MODEL_URL = "https://github.com/theorem-labs/rocq-linux-process-semantics"
STATIC_ASAN_URL = "https://github.com/theorem-labs/static-asan"
RECORD = "proofs/zlib/checksum_fuzzer/provenance/PROVENANCE.yaml"


class Repo:
    """A git repository in a temporary directory, made by the test."""

    def __init__(self, d):
        self.root = d
        os.makedirs(d)
        self.git("init", "-q", "-b", "main")

    def git(self, *args):
        return subprocess.run(GIT + ["-C", self.root] + list(args), check=True, capture_output=True,
                              text=True).stdout.strip()

    def commit(self, files, message="c"):
        for rel, text in files.items():
            p = os.path.join(self.root, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "w") as f:
                f.write(text)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD")


def dockerfile_hash(repo, commit, pathspecs):
    """The hash as toolchain/checker.Dockerfile computes it, by the shell's own tools."""
    with tempfile.TemporaryDirectory() as d:
        ctx = os.path.join(d, "ctx")
        os.makedirs(ctx)
        if pathspecs:
            archive = "git -C %s archive %s -- %s | tar -x -C %s" % (repo.root, commit, " ".join(
                "'%s'" % p for p in pathspecs), ctx)
        else:
            archive = "git -C %s archive %s package | tar -x -C %s" % (repo.root, commit, ctx)
            ctx = os.path.join(ctx, "package")
        subprocess.run(["bash", "-c", archive], check=True)
        return subprocess.run(["bash", "-c", "cd '%s' && find . -type f -printf '%%P\\n' | LC_ALL=C sort | "
                               "xargs -d '\\n' -r sha256sum | sha256sum | cut -c1-64" % ctx],
                              check=True, capture_output=True, text=True).stdout.strip()


MODEL_FILES = {"dune-project": "(lang dune 3.0)\n", "theories/A.v": "Definition a := 1.\n",
               "theories/b c.v": "Definition b := 2.\n", "theories/Common/C.v": "Definition c := 3.\n",
               "theories/Sub/D.v": "Definition d := 4.\n", "README.md": "the model\n",
               "package/theories/A.v": "Definition a := 1.\n", "package/dune-project": "(lang dune 3.0)\n"}
CUT = ["dune-project", "theories", ":(exclude)theories/Common"]
# the model release.yaml and curl name, its cut (the pathspecs toolchain/lps-core.paths lists, theories/Common
# included) and that cut's hash, which its line of model.yaml requires
C0DD863A = "c0dd863a0f8f307beca7f2ee5cb4d7686a875779"
C0DD863A_SHA256 = "3c00fedfece3a07062c75c74f116ead141858da6779015d2b5633c3fc10a247f"
C0DD863A_PATHS = ["dune-project", "dune", "rocq-linux-process-semantics-core.opam", "LICENSE", "theories",
                  ":(exclude)theories/Examples", "tools/elf_snapshot.py", "tools/gen_fd_lemmas.py"]
# the model of linux-process-semantics #2049 as public rocq-linux-process-semantics #153 holds it, newer than c0dd863a:
# its line of model.yaml holds inline the cut lps-core.paths lists now, its git tree, and that cut's hash
V2049 = "3de439eaddb18f04bdf05e5bdd184489a074a8e5"
V2049_TREE = "a84e1b2d18a9be889ac695dfa368f86bbd378abe"
V2049_SHA256 = "832ed3fa2501e5dbc71377b954378d73c06aab58c6a4a9cee998b3ac97dc31d7"
# an older model, whose line of model.yaml holds inline the cut lps-core.paths listed before it took theories/Common
V2AFBA80 = "2afba80c0da41869607bbdbf2be6a5af3c7fd9e9"
V2AFBA80_PATHS = C0DD863A_PATHS[:5] + [":(exclude)theories/Common"] + C0DD863A_PATHS[5:]
CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "5" * 64


class Model(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="oft-model-")
        self.addCleanup(tmp.cleanup)
        self.tmp = tmp.name
        self.origin = Repo(os.path.join(self.tmp, "origin"))

    def test_the_cut_hashes_as_the_checker_dockerfile_hashes_it(self):
        c = self.origin.commit(MODEL_FILES)
        os.symlink("A.v", os.path.join(self.origin.root, "theories", "link.v"))
        c = self.origin.commit({}, "a link, which is no regular file")
        for spec in (CUT, None):
            with self.subTest(spec=spec):
                got = model.cut_sha256(self.origin.root, c, spec)
                self.assertEqual(got, dockerfile_hash(self.origin, c, spec))
        self.assertNotEqual(model.cut_sha256(self.origin.root, c, CUT), model.cut_sha256(self.origin.root, c, None))

    def test_a_model_commit_takes_the_hash_of_its_line(self):
        first = self.origin.commit(MODEL_FILES)
        tree = self.origin.git("rev-parse", first + "^{tree}")
        later = self.origin.commit({"theories/E.v": "Definition e := 5.\n"})
        self.origin.git("checkout", "-q", "--orphan", "other")
        apart = self.origin.commit({"package/X.v": "Definition x := 0.\n"})
        line = {"cut": "toolchain/lps-core.paths", "commit": "0" * 40, "tree": tree, "sha256": "1" * 64}
        data = {"lines": [line], "other": {"cut": "package/", "sha256": "2" * 64}}
        self.assertEqual(model.required_tree(self.origin.root, later, data), ("1" * 64, "toolchain/lps-core.paths"))
        self.assertEqual(model.required_tree(self.origin.root, first, data), ("1" * 64, "toolchain/lps-core.paths"))
        self.assertEqual(model.required_tree(self.origin.root, apart, data), ("2" * 64, "package/"))
        data["lines"][0].update(commit=first, tree="0" * 40)
        self.assertEqual(model.required_tree(self.origin.root, later, data), ("1" * 64, "toolchain/lps-core.paths"))
        with self.assertRaises(model.ModelError):
            model.required_tree(self.origin.root, "f" * 40, data)

    def test_a_commit_takes_the_line_that_names_it(self):
        """A commit can lie on several lines, the newer models descending from the older; it takes the line whose
        commit it is, wherever that line is listed, and a commit no line names takes the first line that holds it.
        For a commit a line names no history is read (a clone one commit deep answers it)."""
        first = self.origin.commit(MODEL_FILES)
        later = self.origin.commit({"theories/E.v": "Definition e := 5.\n"})
        after = self.origin.commit({"theories/F.v": "Definition f := 6.\n"})
        older = {"cut": "toolchain/lps-core.paths", "commit": first, "tree": "0" * 40, "sha256": "1" * 64}
        named = {"paths": CUT, "commit": later, "tree": "0" * 40, "sha256": "3" * 64}
        data = {"lines": [older, named], "other": {"cut": "package/", "sha256": "2" * 64}}
        self.assertIs(model.line_of(self.origin.root, later, data), named)
        self.assertEqual(model.required_tree(self.origin.root, later, data), ("3" * 64, "inline paths:"))
        self.assertEqual(model.required_cut(self.origin.root, later, self.tmp, data), (named, CUT, "3" * 64))
        self.assertIs(model.line_of(os.path.join(self.tmp, "no-such-repository"), later, data), named)
        self.assertIs(model.line_of(self.origin.root, after, data), older)
        self.assertEqual(model.required_tree(self.origin.root, after, data), ("1" * 64, "toolchain/lps-core.paths"))
        self.assertIs(model.line_of(self.origin.root, first, data), older)

    def test_the_line_named_by_a_commit_in_any_model_yaml(self):
        """line_named, line_of's first answer, read from any data, as images.yml and the rollback rule read a model.yaml
        at another commit: the line whose commit it is, the first of two; None for no such line, and for data with no
        list of lines, where what is no line is skipped."""
        a, b = {"commit": "a" * 40, "sha256": "1" * 64}, {"commit": "b" * 40, "sha256": "2" * 64}
        data = {"lines": ["not a line", a, b, dict(b, sha256="3" * 64)]}
        self.assertIs(model.line_named("b" * 40, data), b)
        self.assertIs(model.line_named("a" * 40, data), a)
        for commit, held in (("c" * 40, data), ("a" * 40, None), ("a" * 40, []), ("a" * 40, {"lines": {"a": a}}),
                             ("a" * 40, {"lines": None})):
            with self.subTest(held=held):
                self.assertIsNone(model.line_named(commit, held))

    def test_the_recipe_is_the_checker_dockerfile_less_its_pin(self):
        """recipe: toolchain/checker.Dockerfile's lines less its ARG LPS_TREE_SHA256= line, so that two Dockerfiles
        that pin other cuts are one recipe, and any other change is another; None for no file."""
        text = 'FROM scratch\nARG OPAM_PACKAGES="dune.3.23.0"\nARG LPS_TREE_SHA256=%s\nRUN true\n'
        self.assertEqual(model.recipe(text % ("ab" * 32)), ["FROM scratch", 'ARG OPAM_PACKAGES="dune.3.23.0"',
                                                           "RUN true"])
        self.assertEqual(model.recipe(text % ("ab" * 32)), model.recipe(text % ("cd" * 32)))
        self.assertNotEqual(model.recipe(text % ("ab" * 32)),
                            model.recipe((text % ("ab" * 32)).replace("3.23", "3.24")))
        self.assertIsNone(model.recipe(None))

    def test_the_pins_are_the_values_of_the_dockerfile_s_pin_lines(self):
        """pins: the value of each ARG LPS_TREE_SHA256= line of a Dockerfile's text, in order and as the line holds
        it (lint's rule `model` judges each), the line recipe leaves out; none for a text with no such line, or with
        one that does not start the line."""
        text = 'FROM scratch\nARG LPS_TREE_SHA256=%s\nRUN true\n'
        self.assertEqual(model.pins(text % ("ab" * 32)), ["ab" * 32])
        self.assertEqual(model.pins(text % ("ab" * 32) + "ARG LPS_TREE_SHA256=%s\n" % ("cd" * 32)),
                         ["ab" * 32, "cd" * 32])
        self.assertEqual(model.pins(text % " x "), [" x "])
        self.assertEqual(model.pins(text % ""), [""])
        self.assertEqual(model.pins("ARG LPS_TREE_SHA256=%s" % ("ab" * 32)), ["ab" * 32])
        for other in ("", "FROM scratch\n", " ARG LPS_TREE_SHA256=%s\n" % ("ab" * 32),
                      "ARG LPS_TREE_SHA=%s\n" % ("ab" * 32), "# ARG LPS_TREE_SHA256=%s\n" % ("ab" * 32)):
            with self.subTest(text=other):
                self.assertEqual(model.pins(other), [])
        self.assertEqual(model.recipe(text % ("ab" * 32)), ["FROM scratch", "RUN true"])

    def test_the_pin_is_the_one_value_less_the_blanks_after_it(self):
        """pin: the value of a Dockerfile's one ARG LPS_TREE_SHA256= line less the blanks after it, so that lint's
        rules `model` and `release` hold the model's files to one hash whatever blank follows it.  A blank before the
        value stays part of it, so `ARG LPS_TREE_SHA256= <sha256>` pins no sha256 (BuildKit and lps_pin's sed refuse
        it); None for a text with no such line or with two, which pins no one hash."""
        text = 'FROM scratch\nARG LPS_TREE_SHA256=%s\nRUN true\n'
        self.assertEqual(model.pin(text % ("ab" * 32)), "ab" * 32)
        self.assertEqual(model.pin(text % ("ab" * 32 + " ")), "ab" * 32)
        self.assertEqual(model.pin(text % (" " + "ab" * 32)), " " + "ab" * 32)
        self.assertIsNone(model.pin("FROM scratch\n"))
        self.assertIsNone(model.pin(text % ("ab" * 32) + "ARG LPS_TREE_SHA256=%s\n" % ("ab" * 32)))

    def test_a_cut_file_lists_its_lines_less_blanks_and_comments(self):
        """pathspecs, the line rule of a cut file: a blank line, one of blanks and a line that starts with `#` are
        no pathspec, and every other line is one as it is, its blanks kept (git reads them so)."""
        text = "# the model's files\n\ndune-project\n   \n theories \n # not a comment\n:(exclude)theories/Common\n#\n"
        self.assertEqual(model.pathspecs(text), ["dune-project", " theories ", " # not a comment",
                                                 ":(exclude)theories/Common"])
        self.assertEqual(model.pathspecs(""), [])

    def test_an_inline_cut_hashes_as_the_same_pathspecs_in_a_file(self):
        c = self.origin.commit(MODEL_FILES)
        checkout = os.path.join(self.tmp, "checkout")
        os.makedirs(os.path.join(checkout, "toolchain"))
        with open(os.path.join(checkout, "toolchain", "lps-core.paths"), "w") as f:
            f.write("# the files of the model the image takes\n\n" + "\n".join(CUT) + "\n")
        filed = {"cut": "toolchain/lps-core.paths", "commit": c, "tree": "0" * 40, "sha256": "1" * 64}
        inline = {"paths": list(CUT), "commit": c, "tree": "0" * 40, "sha256": "1" * 64}
        self.assertEqual(model.cut_pathspecs(filed, checkout), CUT)
        self.assertEqual(model.cut_pathspecs(inline, checkout), CUT)
        self.assertEqual(model.cut_pathspecs(inline, self.tmp), CUT)   # an inline cut reads no file
        got = model.cut_sha256(self.origin.root, c, model.cut_pathspecs(inline, checkout))
        self.assertEqual(got, model.cut_sha256(self.origin.root, c, model.cut_pathspecs(filed, checkout)))
        self.assertEqual(got, dockerfile_hash(self.origin, c, CUT))
        self.assertIsNone(model.cut_pathspecs({"cut": "package/", "sha256": "2" * 64}, checkout))
        with self.assertRaises(model.ModelError):
            model.cut_pathspecs(filed, self.tmp)   # a line whose file the tree lacks has no cut

    def test_a_cut_that_is_no_path_inside_the_tree_is_refused_before_any_read(self):
        """A line's `cut:` names a file of this repository by a relative, normal path: an absolute path, one under
        `..`, one that is not its own normal form, an empty one, one holding a NUL byte and one that is no string are
        each a ModelError before anything is read, with a reader and with the plain open.  The tree holds
        toolchain/lps-core.paths, and outside.paths beside it holds pathspecs too, so that each of these cuts would
        read a file there without the check, but `..` and the empty cut, which name a folder, and
        toolchain/lps-core.paths/, which names a file as a folder: the plain open refuses those three anyway, and the
        reader reads them."""
        root, outside = os.path.join(self.tmp, "tree"), os.path.join(self.tmp, "outside.paths")
        os.makedirs(os.path.join(root, "toolchain"))
        for path in (os.path.join(root, "toolchain", "lps-core.paths"), outside):
            with open(path, "w") as f:
                f.write("dune-project\n")
        calls = []

        def read(rel):
            calls.append(rel)
            return "dune-project\n"
        for cut in (outside, "../outside.paths", "..", "toolchain/../../outside.paths", "toolchain/./lps-core.paths",
                    "./toolchain/lps-core.paths", "toolchain//lps-core.paths", "toolchain/lps-core.paths/", "",
                    "toolchain/lps-core.paths\0", ["toolchain/lps-core.paths"]):
            for reader in (read, None):
                with self.subTest(cut=cut, reader=reader), self.assertRaises(model.ModelError):
                    model.cut_pathspecs({"cut": cut, "commit": "a" * 40}, root, reader)
        self.assertEqual(calls, [])

    def test_read_text_reads_a_regular_file_of_the_tree_alone(self):
        """read_text, the reader the project-models action gives cut_pathspecs over the change's tree: a regular file
        of UTF-8 text within its cap is its text.  A symbolic link to a file outside the tree, a file through a link
        to a folder outside it, a file over its cap, a FIFO, a folder, a file that is not UTF-8 and a missing file are
        None, and the file a link leads to is not read.  Its default cap is facts.MAX_BYTES, lint's, and its check of
        the folders on the way, link_on_path, gives facts.link_on_path's answer for each of these paths."""
        root, outside = os.path.join(self.tmp, "tree"), os.path.join(self.tmp, "outside")
        os.makedirs(os.path.join(root, "toolchain"))
        os.makedirs(outside)
        for path, data in ((os.path.join(root, "toolchain", "lps-core.paths"), b"theories\n"),
                           (os.path.join(outside, "lps-core.paths"), b"theories\n"),
                           (os.path.join(root, "eleven.paths"), b"theories\nx\n"),
                           (os.path.join(root, "latin-1.paths"), b"th\xe9ories\n")):
            with open(path, "wb") as f:
                f.write(data)
        os.symlink(os.path.join(outside, "lps-core.paths"), os.path.join(root, "toolchain", "linked.paths"))
        os.symlink(outside, os.path.join(root, "up"))
        os.mkfifo(os.path.join(root, "fifo.paths"))
        self.assertEqual(model.read_text(root, "toolchain/lps-core.paths"), "theories\n")
        self.assertEqual(model.read_text(root, "eleven.paths", 11), "theories\nx\n")
        refused = (("toolchain/linked.paths", model.MAX_BYTES), ("up/lps-core.paths", model.MAX_BYTES),
                   ("eleven.paths", 10), ("fifo.paths", model.MAX_BYTES), ("toolchain", model.MAX_BYTES),
                   ("latin-1.paths", model.MAX_BYTES), ("missing.paths", model.MAX_BYTES))
        for rel, cap in refused:
            with self.subTest(rel=rel):
                self.assertIsNone(model.read_text(root, rel, cap))
        self.assertEqual(model.MAX_BYTES, facts.MAX_BYTES)
        for rel in ["toolchain/lps-core.paths"] + [rel for rel, _ in refused]:
            with self.subTest(link_on_path=rel):
                self.assertEqual(facts.link_on_path(root, rel), model.link_on_path(root, rel))

    def test_a_cut_is_read_by_the_reader_given_and_one_it_cannot_read_shows_none_of_its_text(self):
        """With read (lint's reader of the tree it lints), a `cut:` file is what read gives for the cut: its pathspecs.
        None (a file missing, a symbolic link, no regular file or over its cap) is a ModelError that names the cut and
        says it is missing or unreadable, and holds no text of the file, which then is not opened under root either.
        An inline cut and package/ read nothing."""
        secret = "SECRET_LINE_IN_THE_CUT"
        os.makedirs(os.path.join(self.tmp, "toolchain"))
        with open(os.path.join(self.tmp, "toolchain", "lps-core.paths"), "w") as f:
            f.write(secret + "\n")
        line = {"cut": "toolchain/lps-core.paths", "commit": "a" * 40, "tree": "0" * 40, "sha256": "1" * 64}
        calls = []

        def reader(text):
            return lambda rel: calls.append(rel) or text
        self.assertEqual(model.cut_pathspecs(line, self.tmp, reader("# the cut\n\n" + "\n".join(CUT) + "\n")), CUT)
        self.assertEqual(calls, ["toolchain/lps-core.paths"])
        with self.assertRaises(model.ModelError) as e:
            model.cut_pathspecs(line, self.tmp, reader(None))
        self.assertEqual(str(e.exception), "toolchain/lps-core.paths, the cut of model.yaml's line for %s, is missing "
                                           "or unreadable" % ("a" * 40))
        self.assertNotIn(secret, str(e.exception))
        self.assertEqual(model.cut_pathspecs({"paths": list(CUT)}, self.tmp, reader(None)), CUT)
        self.assertIsNone(model.cut_pathspecs({"cut": "package/"}, self.tmp, reader(None)))
        self.assertEqual(calls, ["toolchain/lps-core.paths"] * 2)

    def test_every_model_line_has_one_cut_and_c0dd863a_takes_its_own_line(self):
        """Every line has one cut, toolchain/lps-core.paths or inline, and other has the package cut.  c0dd863a, the
        model release.yaml and curl name, takes its own line, found by its commit and not by its place, with the cut
        lps-core.paths lists now and that cut's hash; the line of 2afba80, a cut from before lps-core.paths took
        theories/Common, holds that cut inline, since the file's cut hashes otherwise."""
        data = model.load()
        for line in data["lines"]:
            with self.subTest(commit=line["commit"]):
                self.assertEqual(("cut" in line) + ("paths" in line), 1, line)
                if "cut" in line:
                    self.assertEqual(line["cut"], "toolchain/lps-core.paths")
                self.assertTrue(model.cut_pathspecs(line, REPO))
        self.assertEqual(data["other"]["cut"], "package/")
        nowhere = os.path.join(self.tmp, "no-such-repository")   # a commit a line names reads no history
        line = model.line_of(nowhere, C0DD863A, data)
        self.assertEqual(model.cut_pathspecs(line, REPO), C0DD863A_PATHS)
        self.assertEqual(model.required_tree(nowhere, C0DD863A, data)[0], C0DD863A_SHA256)
        self.assertEqual(model.cut_pathspecs(model.line_of(nowhere, V2AFBA80, data), self.tmp), V2AFBA80_PATHS)

    def test_the_model_of_2049_takes_its_own_line_with_the_cut_lps_core_paths_lists_inline(self):
        """The model of linux-process-semantics #2049, public #153's commit, takes its own line, found by its commit:
        the cut lps-core.paths lists now, held inline so that a later change to that file leaves it as it is, the
        commit's git tree, and the hash of that cut at the commit, which lps_pin and images.yml require.  Its line
        comes before c0dd863a's, newest first: a commit no line names takes the first line that holds it (line_of),
        so a commit that descends from #2049's model takes this line and not c0dd863a's."""
        data = model.load()
        nowhere = os.path.join(self.tmp, "no-such-repository")   # a commit a line names reads no history
        line = model.line_of(nowhere, V2049, data)
        self.assertEqual(line, {"paths": C0DD863A_PATHS, "commit": V2049, "tree": V2049_TREE, "sha256": V2049_SHA256})
        self.assertEqual(model.required_tree(nowhere, V2049, data), (V2049_SHA256, "inline paths:"))
        self.assertEqual(model.required_cut(nowhere, V2049, self.tmp, data)[1:], (C0DD863A_PATHS, V2049_SHA256))
        commits = [l["commit"] for l in data["lines"]]
        self.assertLess(commits.index(V2049), commits.index(C0DD863A))   # c0dd863a is an ancestor of #2049's model

    def test_the_branches_and_tags_that_hold_a_commit(self):
        c1 = self.origin.commit({"a": "1\n"})
        self.origin.git("tag", "-a", "v1", "-m", "v1")
        c2 = self.origin.commit({"a": "2\n"})
        loose = self.origin.git("commit-tree", "-p", c2, "-m", "on no branch", c2 + "^{tree}")
        d = os.path.join(self.tmp, "fetched")
        os.makedirs(d)   # an empty directory, as a caller's scratch directory is
        model.fetch_history(self.origin.root, d)
        self.assertEqual(sorted(model.containing(d, c1)), ["heads/main", "tags/v1"])
        self.assertEqual(model.containing(d, c2), ["heads/main"])
        self.assertEqual(model.containing(d, loose), [])
        self.assertEqual(model.containing(d, "0" * 40), [])
        self.origin.git("tag", "-d", "v1")
        model.fetch_history(self.origin.root, d)
        self.assertEqual(model.containing(d, c1), ["heads/main"])

    def test_public_fetches_each_repository_once_and_a_failed_fetch_fails_every_read(self):
        c = self.origin.commit(MODEL_FILES)
        public = model.Public()
        self.addCleanup(public.close)
        self.assertEqual(public.containing(self.origin.root, c), ["heads/main"])
        self.assertEqual(public.cut_sha256(self.origin.root, c, CUT), dockerfile_hash(self.origin, c, CUT))
        self.assertEqual(public.required_tree(self.origin.root, c)[1], "package/")
        self.assertEqual(public.containing(self.origin.root, c), ["heads/main"])
        self.assertEqual(len(os.listdir(public._tmp.name)), 1)
        missing = os.path.join(self.tmp, "no-such-repository")
        for _ in range(2):
            with self.assertRaises(model.ModelError):
                public.containing(missing, c)
        self.assertEqual(len(os.listdir(public._tmp.name)), 2)
        public.close()
        self.assertIsNone(public._tmp)

    def test_a_commit_that_is_not_one_is_refused_before_git_reads_it(self):
        for bad in ("--all", "HEAD", "a" * 39, None):
            with self.subTest(bad=bad), self.assertRaises(model.ModelError):
                model.cut_sha256(self.origin.root, bad)


OWN = "projects/json/project.yaml"
# the checker a harness names over its project's, in the harness cases (helpers.name_harness_model)
HARNESS_CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "7" * 64


def own_model(t, commit):
    """Make the fixture's json a `release: private` project at its own model: release.yaml's at commit, with a
    checker of its own (unitmodel.py)."""
    y = t.yaml(OWN)
    y.update(release="private", semantics=dict(t.yaml("release.yaml")["semantics"], commit=commit),
             images={"checker": CHECKER})
    t.put_yaml(OWN, y)


def harness_model(t, commit, project_commit):
    """The shared fixture's shape (helpers): its public project pub names its own model at project_commit, and its
    harness pub/own its own at commit, each with a checker of its own, so pub/sib is at its project's."""
    helpers.name_project_model(t, commit=project_commit, checker=CHECKER)
    helpers.name_harness_model(t, commit=commit, checker=HARNESS_CHECKER)


class ModelRule(unittest.TestCase):
    """`model`: the cut of the model at semantics.commit hashes to what toolchain/checker.Dockerfile pins, and
    model.yaml requires that hash of the commit; each model a project or a harness names is the commit of a line of
    model.yaml, and its cut with that line's cut hashes to the line's sha256."""

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        self.commit = self.t.yaml("release.yaml")["semantics"]["commit"]

    def model(self, public):
        return [str(f) for f in self.t.lint(release=True, public=public) if f.rule == "model"]

    def test_the_three_hashes_agree(self):
        public = Public()
        self.assertEqual([str(f) for f in self.t.lint(release=True, public=public)], [])
        self.assertIn(("cut_sha256", MODEL_URL, self.commit, ("dune-project", "theories", ":(exclude)theories/Common")),
                      public.read)
        self.assertIn(("required_tree", MODEL_URL, self.commit, None), public.read)
        self.assertEqual(self.t.lint(), [])

    def test_a_cut_that_is_not_the_pin(self):
        self.assertEqual(self.model(Public(cut="0b" * 32)), [
            "model toolchain/checker.Dockerfile: LPS_TREE_SHA256 is %s, the toolchain/lps-core.paths cut of "
            "semantics.commit %s hashes to %s, and tools/oft/model.yaml requires %s (the toolchain/lps-core.paths cut) "
            "of that commit: the three are one hash" % (FIXTURE_LPS_TREE, self.commit, "0b" * 32, FIXTURE_LPS_TREE)])

    def test_a_model_on_another_line(self):
        found = self.model(Public(required="0c" * 32, line="package/"))
        self.assertEqual(len(found), 1, found)
        self.assertIn("requires %s (the package/ cut)" % ("0c" * 32), found[0])

    def test_the_package_cut_without_lps_core_paths(self):
        os.remove(self.t.path("toolchain", "lps-core.paths"))
        public = Public()
        found = self.model(public)
        self.assertIn(("cut_sha256", MODEL_URL, self.commit, None), public.read)
        self.assertEqual(found, [])

    def test_a_dockerfile_that_pins_nothing(self):
        self.t.write("toolchain/checker.Dockerfile", "FROM scratch\n")
        self.assertEqual(self.model(Public()), [
            "model toolchain/checker.Dockerfile: no ARG LPS_TREE_SHA256=<sha256>: the checker image pins the hash of "
            "the model's files"])

    def test_a_model_that_cannot_be_read(self):
        class Unreadable(Public):
            def cut_sha256(self, url, commit, pathspecs):
                raise model.ModelError("%s: fatal: could not read from remote repository" % url)
        found = self.model(Unreadable())
        self.assertEqual(found, ["model release.yaml: could not read the model: %s: fatal: could not read from remote "
                                 "repository" % MODEL_URL])

    def own_lines(self):
        """(commit, its line of model.yaml, the cut its line reads in the fixture tree, how lint names that cut) for
        two models a project may name: c0dd863a, whose line reads the tree's toolchain/lps-core.paths, and 2afba80,
        whose line holds its cut inline."""
        lines = model.load()["lines"]
        own = [(C0DD863A, CUT, "toolchain/lps-core.paths"), (V2AFBA80, V2AFBA80_PATHS, "inline paths:")]
        return [(c, next(l for l in lines if l["commit"] == c), cut, how) for c, cut, how in own]

    def test_a_projects_own_model_whose_cut_is_its_lines(self):
        for commit, line, cut, _how in self.own_lines():
            with self.subTest(commit=commit[:8]):
                own_model(self.t, commit)
                public = Public(cut={self.commit: FIXTURE_LPS_TREE, commit: line["sha256"]},
                                lines=model.load()["lines"])
                self.assertEqual(self.model(public), [])
                self.assertIn(("required_cut", MODEL_URL, commit, None), public.read)
                self.assertIn(("cut_sha256", MODEL_URL, commit, tuple(cut)), public.read)
                self.assertIn(("cut_sha256", MODEL_URL, self.commit, tuple(CUT)), public.read)   # release.yaml's
                self.assertEqual(self.t.lint(), [])

    def test_a_projects_own_model_whose_cut_is_not_its_lines(self):
        for commit, line, _cut, how in self.own_lines():
            with self.subTest(commit=commit[:8]):
                own_model(self.t, commit)
                public = Public(cut={self.commit: FIXTURE_LPS_TREE, commit: "0d" * 32}, lines=model.load()["lines"])
                self.assertEqual(self.model(public), [
                    "model %s: the %s cut of semantics.commit %s hashes to %s, and the line of tools/oft/model.yaml "
                    "for that commit requires %s: the checker built for it pins that hash, so these are not the files "
                    "of the model the line holds" % (OWN, how, commit, "0d" * 32, line["sha256"])])

    def test_a_harness_s_own_model_whose_cut_is_its_lines(self):
        """Each model a project or a harness names is judged: on the shared fixture's shape, pub names one line's
        commit and pub/own the other's, and each cut is read with its own line's cut."""
        lines = self.own_lines()
        for (commit, line, cut, _how), (other, other_line, other_cut, _) in (lines, lines[::-1]):
            with self.subTest(commit=commit[:8]):
                harness_model(self.t, commit, other)
                public = Public(cut={self.commit: FIXTURE_LPS_TREE, commit: line["sha256"],
                                     other: other_line["sha256"]}, lines=model.load()["lines"])
                self.assertEqual(self.model(public), [])
                for c, c_cut in ((commit, cut), (other, other_cut)):
                    self.assertIn(("required_cut", MODEL_URL, c, None), public.read)
                    self.assertIn(("cut_sha256", MODEL_URL, c, tuple(c_cut)), public.read)
                self.assertEqual(self.t.lint(), [])

    def test_a_harness_s_own_model_whose_cut_is_not_its_lines(self):
        """The finding names the harness.yaml that names the model; its project's model, whose cut is its line's,
        gives none."""
        lines = self.own_lines()
        for (commit, line, _cut, how), (other, other_line, _, _) in (lines, lines[::-1]):
            with self.subTest(commit=commit[:8]):
                harness_model(self.t, commit, other)
                public = Public(cut={self.commit: FIXTURE_LPS_TREE, commit: "0d" * 32, other: other_line["sha256"]},
                                lines=model.load()["lines"])
                self.assertEqual(self.model(public), [
                    "model %s: the %s cut of semantics.commit %s hashes to %s, and the line of tools/oft/model.yaml "
                    "for that commit requires %s: the checker built for it pins that hash, so these are not the files "
                    "of the model the line holds" % (helpers.OWN_YAML, how, commit, "0d" * 32, line["sha256"])])

    def test_a_projects_own_model_that_no_line_names(self):
        """A project may name only a model the code-owned model.yaml carries: a commit no line names is refused,
        one on no line at all and one a line holds only by its history alike, and its cut is not read."""
        data = model.load()
        lines = data["lines"]
        held = model.line_named(V2AFBA80, data)

        class Descendant(Public):   # model.yaml's 2afba80c line holds the commit by its history
            def required_cut(self, url, commit, root, read=None):
                self.read.append(("required_cut", url, commit, None))
                return held, model.cut_pathspecs(held, root, read), held["sha256"]

        for public in (Public(lines=lines), Descendant()):
            with self.subTest(public=type(public).__name__):
                own_model(self.t, "e" * 40)
                self.assertEqual(self.model(public), [
                    "model %s: semantics.commit %s is the commit of no line of tools/oft/model.yaml: a project or a "
                    "harness may name only a model that code-owned file carries, so add the commit's line there (its "
                    "cut, its tree and the sha256 of its cut) in a change its code owners review" % (OWN, "e" * 40)])
                self.assertNotIn("e" * 40, [r[2] for r in public.read if r[0] == "cut_sha256"])

    def test_a_projects_own_model_that_cannot_be_read(self):
        own_model(self.t, C0DD863A)
        public = Public(cut={self.commit: FIXTURE_LPS_TREE}, lines=model.load()["lines"])
        self.assertEqual(self.model(public), [
            "model %s: could not read the model: git archive: fatal: not a valid object name %s" % (OWN, C0DD863A)])


class PinsRule(unittest.TestCase):
    """`pins`: each commit a release pins in another repository is on a branch or tag of its public repository, each
    model commit a project or a harness names among them."""

    def setUp(self):
        self.t = Tree()
        self.addCleanup(self.t.close)
        add_proof(self.t, "zlib/checksum_fuzzer/plain_halts")
        add_build_record(self.t)
        self.assertEqual(self.t.generate(), 0, self.t.last_output)
        self.commit = self.t.yaml("release.yaml")["semantics"]["commit"]

    def pins(self, public):
        return [str(f) for f in self.t.lint(release=True, public=public) if f.rule == "pins"]

    def test_commits_on_a_branch_or_tag(self):
        public = Public(refs=("tags/v1",))
        self.assertEqual(self.pins(public), [])
        self.assertIn(("containing", MODEL_URL, self.commit, None), public.read)
        self.assertIn(("containing", STATIC_ASAN_URL, "b0" * 20, None), public.read)

    def test_commits_on_no_branch_or_tag(self):
        self.assertEqual(self.pins(Public(refs=())), [
            "pins release.yaml: semantics.commit %s is on no branch or tag of %s" % (self.commit, MODEL_URL),
            "pins %s: toolchain.static_asan.commit %s, which 1 build record(s) name, is on no branch or tag of %s"
            % (RECORD, "b0" * 20, STATIC_ASAN_URL)])

    def test_a_fallback_records_public_static_asan_commit(self):
        r = self.t.yaml(RECORD)
        r["fallback"] = {"static_asan": {"internal_commit": "f" * 40, "public_commit": "d0" * 20}}
        self.t.put_yaml(RECORD, r)
        public = Public()
        self.assertEqual(self.pins(public), [])
        self.assertIn(("containing", STATIC_ASAN_URL, "d0" * 20, None), public.read)
        self.assertNotIn(("containing", STATIC_ASAN_URL, "b0" * 20, None), public.read)

    def test_a_repository_that_cannot_be_read(self):
        class Unreadable(Public):
            def containing(self, url, commit):
                raise model.ModelError("%s: fatal: could not read from remote repository" % url)
        found = self.pins(Unreadable())
        self.assertEqual(found, [
            "pins release.yaml: could not read %s: fatal: could not read from remote repository" % MODEL_URL,
            "pins %s: could not read %s: fatal: could not read from remote repository" % (RECORD, STATIC_ASAN_URL)])

    def test_without_release_nothing_is_read(self):
        public = Public()
        self.t.lint(public=public)
        self.assertEqual(public.read, [])

    def test_a_projects_own_model_on_a_branch_or_tag(self):
        own_model(self.t, C0DD863A)
        public = Public(refs={self.commit: ["heads/main"], "b0" * 20: ["heads/main"], C0DD863A: ["tags/v2"]})
        self.assertEqual(self.pins(public), [])
        self.assertIn(("containing", MODEL_URL, C0DD863A, None), public.read)

    def test_a_projects_own_model_on_no_branch_or_tag(self):
        own_model(self.t, C0DD863A)
        public = Public(refs={self.commit: ["heads/main"], "b0" * 20: ["heads/main"]})
        self.assertEqual(self.pins(public), [
            "pins %s: semantics.commit %s is on no branch or tag of %s" % (OWN, C0DD863A, MODEL_URL)])

    def test_a_harness_s_own_model_on_no_branch_or_tag(self):
        """The finding names the harness.yaml that names the commit; its project's own, on a tag, gives none."""
        harness_model(self.t, C0DD863A, V2AFBA80)
        public = Public(refs={self.commit: ["heads/main"], "b0" * 20: ["heads/main"], V2AFBA80: ["tags/v2"]})
        self.assertEqual(self.pins(public), [
            "pins %s: semantics.commit %s is on no branch or tag of %s" % (helpers.OWN_YAML, C0DD863A, MODEL_URL)])
        self.assertIn(("containing", MODEL_URL, V2AFBA80, None), public.read)

    def test_no_harness_of_a_refused_project_yaml_is_judged(self):
        """Fail closed (model.named_models, Harness.own_harness_model): on the shared fixture's shape, pub's
        project.yaml names semantics and no images, so the resolver refuses it, and with it every harness of pub,
        whatever the harness names.  The lint fails naming pub's project.yaml, and pub/own's harness.yaml, whose own
        model is on no branch or tag, gets no model or pins finding: its commit is not read."""
        harness_model(self.t, C0DD863A, V2AFBA80)
        self.t.put_yaml(helpers.PUB_YAML, {k: v for k, v in self.t.yaml(helpers.PUB_YAML).items() if k != "images"})
        public = Public(refs={self.commit: ["heads/main"], "b0" * 20: ["heads/main"]})
        found = [str(f) for f in self.t.lint(release=True, public=public)]
        self.assertIn("schema %s: names semantics and no images: a project names its own model with %s, and keeps "
                      "release.yaml's with neither" % (helpers.PUB_YAML, unitmodel.FORM), found)
        self.assertEqual([f for f in found if f.split(" ")[0] in ("model", "pins") and helpers.OWN_YAML in f], [])
        self.assertNotIn(C0DD863A, [r[2] for r in public.read])


class NotTheDefault(unittest.TestCase):
    """D7, D8: not_the_default, the finding `ossv-gate publish` gives each file that names a model other than
    release.yaml's (OSSV-798 keeps that refusal on that route alone; oft release-tree cuts such a tree), by
    its model() (name, version, repository, commit) or its checker: every field of unitmodel.MODEL_FIELDS on both
    sides, and both checkers.  Its cases take test_unitmodel's shared fixture by its own names, pub and pub/own
    (UNIT_PUB_YAML, UNIT_OWN_YAML), not the fixture tree's stand-ins (helpers.PUB_YAML, helpers.OWN_YAML) that
    test_release_tree's ReleaseTreeModels cuts."""
    DEFAULT = unitmodel.resolve(RELEASE)

    def finding(self, where, m):
        return ("%s: names the model %s %s %s at %s and the checker %s, and ossv-gate publish states release.yaml's "
                "alone, %s %s %s at %s and %s"
                % ((where,) + tuple(m.semantics[k] for k in unitmodel.MODEL_FIELDS) + (m.checker,)
                   + tuple(RELEASE["semantics"][k] for k in unitmodel.MODEL_FIELDS) + (DEFAULT_CHECKER,)))

    def test_a_finding_per_differing_file_names_every_field_on_both_sides(self):
        named = [(UNIT_PUB_YAML, AT_A), (UNIT_OWN_YAML, AT_B)]
        self.assertEqual(model.not_the_default(self.DEFAULT, named), [self.finding(w, m) for w, m in named])
        self.assertEqual(model.not_the_default(self.DEFAULT, named)[1], (
            "projects/pub/own/harness.yaml: names the model linux-process-semantics unreleased "
            "https://github.com/theorem-labs/rocq-linux-process-semantics at " + "b0" * 20 + " and the checker "
            "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "6" * 64 + ", and ossv-gate publish states "
            "release.yaml's alone, linux-process-semantics 1.0.0 "
            "https://github.com/theorem-labs/rocq-linux-process-semantics at " + "1a" * 20 + " and "
            "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:" + "1" * 64))
        # a file that differs in its version alone shows that difference
        version = unitmodel.UnitModel(dict(RELEASE["semantics"], version="2.0.0"), DEFAULT_CHECKER, True, UNIT_OWN_YAML)
        self.assertEqual(model.not_the_default(self.DEFAULT, [(UNIT_OWN_YAML, version)]),
                         [self.finding(UNIT_OWN_YAML, version)])
        self.assertIn(" linux-process-semantics 2.0.0 ", self.finding(UNIT_OWN_YAML, version))

    def test_blocks_equal_to_release_yaml_s_give_none(self):
        same = unitmodel.resolve(RELEASE, None, at_b(semantics=dict(RELEASE["semantics"]),
                                                     images={"checker": DEFAULT_CHECKER}))
        self.assertTrue(same.own)
        # published is no field of the model
        published = unitmodel.UnitModel(dict(RELEASE["semantics"], published=True), DEFAULT_CHECKER, True,
                                        UNIT_PUB_YAML)
        named = [(UNIT_OWN_YAML, same), (UNIT_PUB_YAML, published)]
        self.assertEqual(model.not_the_default(self.DEFAULT, named), [])
        self.assertEqual(model.not_the_default(self.DEFAULT, []), [])

    def test_a_file_equal_in_model_with_another_checker_gives_one(self):
        other = unitmodel.UnitModel(dict(RELEASE["semantics"]), B_CHECKER, True, UNIT_OWN_YAML)
        named = [(UNIT_OWN_YAML, other), (UNIT_PUB_YAML, self.DEFAULT)]
        self.assertEqual(model.not_the_default(self.DEFAULT, named), [self.finding(UNIT_OWN_YAML, other)])


if __name__ == "__main__":
    unittest.main()
