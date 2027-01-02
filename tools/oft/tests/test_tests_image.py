"""tools/oft/ci/project-models/tests-image.py, the one reader of the test image's pin, whose docstring holds its rules
and refusals, and buck2/python/image/third-party.py, the image's rule of the third-party Python it holds.  This module
holds the fixtures of every test of the reader, test_workflow_verdicts' among them (LpsPinTestImageTest and
ImagesAttestationTest run the workflows' steps that call it): the file's name, the package, the section, the key, the
scheme, two images of the package and a placeholder of another, fixed here and not read from the reader, and config(),
which writes the file.  ReaderShared's cases are the other key's, shared_image's, over every configuration file."""
import importlib.util
import os
import subprocess
import sys
import tempfile
import unittest

from oft.tests import helpers
from oft.tests.helpers import REPO

TEST_DATA = (
    "/buck2/python/image/third-party.py",
    "/tools/oft/ci/project-models/tests-image.py",
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_NAMED = (".", "/.buckconfig", "/buck2", "/oft", "/tools", "README.md", "__init__.py")

READER = os.path.join(REPO, "tools", "oft", "ci", "project-models", "tests-image.py")
THIRD_PARTY = os.path.join(REPO, "buck2", "python", "image", "third-party.py")
# The file's name and the scheme apart from its image, each in parts: lint reads the whole name as a private host name,
# and a scheme with its image as a link.
LOCAL = ".buckconfig" + ".local"
PACKAGE = "ghcr.io/theorem-labs/oss-verify-tests"
SECTION, KEY = "[ossv_platforms]", "tests_image"
# The root's other configuration files, over which the reader reads shared_image too
ROOT_FILE, FOLDER = ".buckconfig", ".buckconfig.d"
SCHEME = "docker:" + "//"
IMAGE = PACKAGE + "@sha256:" + "3c" * 32
OTHER = PACKAGE + "@sha256:" + "4d" * 32
# A value that names an image of another package, as a placeholder before the first pin does
PLACEHOLDER = SCHEME + "example.org/python@sha256:" + "4" * 64


def config(value, section=SECTION):
    """Buck2's local configuration whose section sets the key to value."""
    return "%s\n  rocq_pool = rocq\n  %s = %s\n" % (section, KEY, value)


def load_reader():
    """The reader as a module, for its names and its reading of a value, which neither form prints."""
    spec = importlib.util.spec_from_file_location("tests_image", READER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Reader(unittest.TestCase):
    """A git repository of its own for each test, with a commit for each text of the file it is given."""

    reader = load_reader()

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="oft-tests-image-")
        self.root = os.path.join(self._tmp.name, "repo")
        os.makedirs(self.root)
        with open(os.path.join(self.root, "README.md"), "w") as f:
            f.write("x\n")
        helpers.git_repo(self.root)

    def tearDown(self):
        self._tmp.cleanup()

    def commit(self, text):
        """A commit whose file is text (None: no such file); its id.  It is HEAD until the next."""
        path = os.path.join(self.root, LOCAL)
        if text is None:
            if os.path.lexists(path):
                os.remove(path)
        else:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
        return helpers.git_commit(self.root, "the file")

    def run_reader(self, *args):
        """(its exit, its standard output's lines, its standard error)."""
        r = subprocess.run([sys.executable, READER, *args], capture_output=True, text=True)
        return r.returncode, r.stdout.splitlines(), r.stderr

    def image(self, rev, repo=None):
        """--image REPO REV: (its exit, its standard output's lines, its standard error)."""
        return self.run_reader("--image", repo or self.root, rev)

    def move(self, before="", listed="", repo=None):
        """ROOT BEFORE LISTED, ROOT the repository: (its exit, its standard output's lines, its standard error)."""
        return self.run_reader(repo or self.root, before, listed)

    def value(self, rev):
        """The value the reader reads at rev (it raises the reader's Refused where it refuses)."""
        return self.reader.value_of(self.reader.text_at(self.root, rev))


class ReaderMove(Reader):
    """ROOT BEFORE LISTED, as both plan steps run it: HEAD's value against BEFORE's, where LISTED is "" or lists the
    file."""

    def listed(self, *paths):
        """A file of changed paths, one of its own, listing paths; its path."""
        fd, path = tempfile.mkstemp(prefix="changed-", suffix=".txt", dir=self._tmp.name)
        with os.fdopen(fd, "w") as f:
            f.write("".join(p + "\n" for p in paths))
        return path

    def test_the_answers_against_before_and_the_list(self):
        """A value that differs from BEFORE's is a move to the image it names, and so is a value with no BEFORE, or
        with a BEFORE that lacks the file; one value either side, or a list that does not name the file, is no move.
        A value before the first pin, another image's, names no image of the package."""
        before = self.commit(config(SCHEME + OTHER))
        self.commit(config(SCHEME + IMAGE))
        moved, unmoved = ["tests_repin=true", "tests_image=" + IMAGE], ["tests_repin=false", "tests_image=" + IMAGE]
        for name, args, want in (("a move", (before, ""), moved),
                                 ("a move the list names", (before, self.listed("README.md", LOCAL)), moved),
                                 ("a list that does not name the file", (before, self.listed("README.md")), unmoved),
                                 ("no BEFORE", ("", ""), moved),
                                 ("BEFORE itself", (self.commit(config(SCHEME + IMAGE)), ""), unmoved)):
            with self.subTest(case=name):
                rc, out, err = self.move(*args)
                self.assertEqual((rc, out), (0, want), err)
        lacking = self.commit(None)
        self.commit(config(SCHEME + IMAGE))
        self.assertEqual(self.move(lacking)[:2], (0, moved))
        self.commit("[ossv_platforms]\n  rocq_pool = rocq\n  tests_image = \\\n    %s\n" % (SCHEME + IMAGE))
        self.assertEqual(self.move(before)[:2], (0, moved))
        placeholder = config(PLACEHOLDER)
        self.commit(placeholder)
        unpinned = self.commit(placeholder + "  x = 1\n")
        self.assertEqual(self.move(unpinned)[:2], (0, ["tests_repin=false", "tests_image="]))

    def test_a_move_to_no_image_of_the_package_is_refused(self):
        """BEFORE's pin names the package: the line removed, the line folded by a backslash into the key before it,
        the file deleted, and another image each move the pin to no image of the package, which is refused, so that
        no pin vanishes as no pin.  An unreadable list is refused too."""
        pinned = config(SCHEME + IMAGE)
        for name, text, now in (("the line removed", "[ossv_platforms]\n  rocq_pool = rocq\n", ""),
                                ("the line folded into the key before it",
                                 "[ossv_platforms]\n  rocq_pool = rocq\\\n  tests_image = %s\n" % (SCHEME + IMAGE), ""),
                                ("the file deleted", None, ""),
                                ("another image", config(PLACEHOLDER), PLACEHOLDER)):
            with self.subTest(case=name):
                before = self.commit(pinned)
                self.commit(text)
                rc, out, err = self.move(before, self.listed(LOCAL))
                self.assertEqual((rc, out), (1, []), err)
                self.assertIn("::error::tests_image of %s moves to '%s', which names no image of %s by digest"
                              % (LOCAL, now, PACKAGE), err)
        rc, out, err = self.move("", os.path.join(self._tmp.name, "no-such-list.txt"))
        self.assertEqual((rc, out), (1, []), err)
        self.assertIn("the list of changed paths", err)


class ReaderFailsClosed(Reader):
    def test_a_read_that_fails_exits_1(self):
        """A blob the blobless clone lacks and cannot fetch: the read fails, and so does each form, where a file the
        commit does not hold reads as empty.  ls-tree answers from the trees the clone holds."""
        source = self.root
        helpers.git(source, "config", "uploadpack.allowfilter", "true")
        helpers.git(source, "config", "uploadpack.allowanysha1inwant", "true")
        with_pin = self.commit(config(SCHEME + IMAGE))
        clone = os.path.join(self._tmp.name, "clone")
        helpers.git(self._tmp.name, "clone", "-q", "--no-checkout", "--filter=blob:none", "file://" + source, clone)
        self.assertEqual(self.image(with_pin, repo=clone)[:2], (0, [IMAGE]))
        rc, out, err = self.image("HEAD~1", repo=clone)
        self.assertEqual((rc, out), (0, [""]), err)
        clone = os.path.join(self._tmp.name, "offline")
        helpers.git(self._tmp.name, "clone", "-q", "--no-checkout", "--filter=blob:none", "file://" + source, clone)
        helpers.git(clone, "remote", "set-url", "origin", "file://" + os.path.join(self._tmp.name, "gone.git"))
        for name, (rc, out, err) in (("--image", self.image(with_pin, repo=clone)),
                                     ("ROOT BEFORE LISTED", self.move(repo=clone))):
            with self.subTest(form=name):
                self.assertEqual((rc, out), (1, []), err)
                self.assertIn("cannot be read", err)

    def test_a_file_that_is_no_regular_file_no_commit_and_a_wrong_call_exit_1_or_2(self):
        os.symlink("README.md", os.path.join(self.root, LOCAL))
        link = helpers.git_commit(self.root, "a link")
        os.remove(os.path.join(self.root, LOCAL))
        for name, rev, said in (("a link", link, "is no regular file"),
                                ("no such commit", "f" * 40, "git ls-tree cannot list")):
            with self.subTest(case=name):
                rc, out, err = self.image(rev)
                self.assertEqual((rc, out), (1, []), err)
                self.assertIn(said, err)
        for args in (("--image", self.root), (self.root, ""), ("--name", self.root)):
            with self.subTest(args=args):
                self.assertEqual(self.run_reader(*args)[0], 2)

    def test_a_file_that_is_not_utf8_exits_1(self):
        """The pin and a comment line holding the byte 0xff: Buck2 reads no such file, and each form refuses it."""
        with open(os.path.join(self.root, LOCAL), "wb") as f:
            f.write(config(SCHEME + IMAGE).encode() + b"# \xff\n")
        helpers.git_commit(self.root, "a byte that is no UTF-8")
        for name, (rc, out, err) in (("--image", self.image("HEAD")), ("ROOT BEFORE LISTED", self.move())):
            with self.subTest(form=name):
                self.assertEqual((rc, out), (1, []), err)
                self.assertIn("::error::%s at HEAD is not UTF-8 text" % LOCAL, err)

    def test_an_executable_file_is_read_as_a_regular_file(self):
        """git mode 100755, which Buck2 reads like 100644: each form reads the pin."""
        with open(os.path.join(self.root, LOCAL), "w") as f:
            f.write(config(SCHEME + IMAGE))
        helpers.git(self.root, "add", LOCAL)
        helpers.git(self.root, "update-index", "--chmod=+x", LOCAL)
        helpers.git(self.root, "commit", "-q", "-m", "the file, executable")
        self.assertTrue(helpers.git(self.root, "ls-tree", "HEAD", LOCAL).startswith("100755 blob "))
        self.assertEqual(self.image("HEAD")[:2], (0, [IMAGE]))
        self.assertEqual(self.move()[:2], (0, ["tests_repin=true", "tests_image=" + IMAGE]))


class ReaderShared(Reader):
    """shared_image, which ROOT BEFORE LISTED reads at HEAD over .buckconfig.d/, .buckconfig and Buck2's local
    configuration with what they include, and refuses anywhere but on one line of the last one's [ossv_platforms]."""

    PIN = config(SCHEME + IMAGE)
    ANSWERS = ["tests_repin=true", "tests_image=" + IMAGE]
    BLOCK = "[ossv_platforms]\n  shared_image = x\n"
    ONLY = "::error::shared_image may be set only on one line of [ossv_platforms] in %s, which includes no file, but: "

    def commit_files(self, files):
        """A commit that holds files alone, each path with its text, or with (path,) for a symbolic link to path; its
        id.  It is HEAD until the next."""
        helpers.git(self.root, "rm", "-rqf", "--ignore-unmatch", ".")
        for rel, text in files.items():
            path = os.path.join(self.root, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            if isinstance(text, tuple):
                os.symlink(text[0], path)
                continue
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
        return helpers.git_commit(self.root, "the files")

    def test_one_line_of_the_local_file_or_none_passes_with_the_answers_of_tests_image(self):
        """The value as Buck2 reads the key, None for no line in any configuration file, which is no fault: not in the
        public repository, which has no local file, and not in a tree that dropped the key.  A file that no
        configuration file includes is none; an include outside the local file is followed once, its own cycle too."""
        for name, files, want, answers in (
                ("one line", {ROOT_FILE: "[cells]\n  root = .\n", LOCAL: self.PIN + "  shared_image = x\n"}, "x",
                 self.ANSWERS),
                ("one line that a backslash continues", {LOCAL: self.PIN + "  shared_image = x\\\n    y\n"}, "xy",
                 self.ANSWERS),
                ("a line with no value", {LOCAL: self.PIN + "  shared_image =\n"}, "", self.ANSWERS),
                ("no line in any file", {FOLDER + "/a": "[other]\n  k = v\n", ROOT_FILE: "[cells]\n  root = .\n",
                                         LOCAL: self.PIN + "  # shared_image = x\n  shared_images = x\n"}, None,
                 self.ANSWERS),
                ("no local file", {ROOT_FILE: "[cells]\n  root = .\n"}, None, ["tests_repin=false", "tests_image="]),
                ("no configuration file", {"README.md": "x\n"}, None, ["tests_repin=false", "tests_image="]),
                ("a line in a file that none includes", {"more/a": self.BLOCK, LOCAL: self.PIN}, None, self.ANSWERS),
                ("includes of no line", {ROOT_FILE: "<file:more/a>\n<?file:absent/b>\n",
                                         "more/a": "[other]\n  k = v\n<file:a>\n<file:../.buckconfig>\n",
                                         LOCAL: self.PIN}, None, self.ANSWERS)):
            with self.subTest(case=name):
                rev = self.commit_files(files)
                self.assertEqual(self.reader.shared_at(self.root, rev), want)
                rc, out, err = self.move()
                self.assertEqual((rc, out), (0, answers), err)

    def test_a_line_anywhere_else_is_refused_naming_its_file_and_its_line(self):
        """Each place that Buck2 would take the key from but the one line; a line at home beside a stray one is not
        named, and a second line at home is named with the first, as the reader cannot tell which one is meant."""
        pin, home = self.PIN, self.PIN + "  shared_image = x\n"
        for name, files, said in (
                ("the root's file alone", {ROOT_FILE: "# a\n" + self.BLOCK, LOCAL: pin},
                 ".buckconfig line 3, shared_image = x, under [ossv_platforms]"),
                ("the root's file with no local file", {ROOT_FILE: self.BLOCK},
                 ".buckconfig line 2, shared_image = x, under [ossv_platforms]"),
                ("the root's file beside the one line", {ROOT_FILE: self.BLOCK, LOCAL: home},
                 ".buckconfig line 2, shared_image = x, under [ossv_platforms]"),
                ("a file of the folder", {FOLDER + "/a": self.BLOCK, LOCAL: pin},
                 ".buckconfig.d/a line 2, shared_image = x, under [ossv_platforms]"),
                ("a file of a folder's folder, with a space in its name", {FOLDER + "/b/c d": self.BLOCK, LOCAL: pin},
                 ".buckconfig.d/b/c d line 2, shared_image = x, under [ossv_platforms]"),
                ("another section", {LOCAL: pin + "[ ossv_platforms ]\n  shared_image = x\n"},
                 LOCAL + " line 5, shared_image = x, under [ ossv_platforms ]"),
                ("before every section", {LOCAL: "shared_image = x\n" + pin},
                 LOCAL + " line 1, shared_image = x, under no section"),
                ("a second line", {LOCAL: home + "  shared_image = y\n"},
                 LOCAL + " line 4, shared_image = x, under [ossv_platforms]; " +
                 LOCAL + " line 5, shared_image = y, under [ossv_platforms]"),
                ("a second line split by a backslash", {LOCAL: home + "  shared_\\\n  image = x\n"},
                 LOCAL + " line 4, shared_image = x, under [ossv_platforms]; " +
                 LOCAL + " line 5, shared_image = x, under [ossv_platforms]"),
                ("a file that the root's file includes, in the section it is included in",
                 {ROOT_FILE: "[ossv_platforms]\n<file:more/a>\n", "more/a": "shared_image = x\n", LOCAL: pin},
                 "more/a line 1, shared_image = x, in a file that .buckconfig includes"),
                ("a file that an included file includes, from its own folder",
                 {FOLDER + "/a": "<?file:../more/a>\n", "more/a": "<file:b/c>\n", "more/b/c": self.BLOCK, LOCAL: pin},
                 "more/b/c line 2, shared_image = x, in a file that more/a includes"),
                ("a file whose path git reads as more/a without --literal-pathspecs",
                 {ROOT_FILE: "<file::/more/a>\n", ":/more/a": self.BLOCK, LOCAL: pin},
                 ":/more/a line 2, shared_image = x, in a file that .buckconfig includes"),
                ("the local file, which the root's file includes", {ROOT_FILE: "<file:%s>\n" % LOCAL, LOCAL: home},
                 LOCAL + " line 4, shared_image = x, in a file that .buckconfig includes")):
            with self.subTest(case=name):
                rev = self.commit_files(files)
                rc, out, err = self.move()
                self.assertEqual((rc, out), (1, []), err)
                self.assertEqual(err.splitlines()[-1], self.ONLY % LOCAL + said)
                with self.assertRaises(self.reader.Refused):
                    self.reader.shared_at(self.root, rev)

    def test_an_include_line_of_the_local_file_is_refused_with_the_line_of_the_file_it_includes(self):
        """ROOT BEFORE LISTED stops at the include, which tests_image's reading refuses first; the reading of
        shared_image alone names both."""
        for name, included, said in (("a file with no line", "[other]\n  k = v\n", ""),
                                     ("a file with a line", self.BLOCK, "; more/a line 2, shared_image = x, in a file "
                                                                        "that %s includes" % LOCAL)):
            with self.subTest(case=name):
                rev = self.commit_files({LOCAL: self.PIN + "<file:more/a>\n", "more/a": included})
                with self.assertRaises(self.reader.Refused) as refused:
                    self.reader.shared_at(self.root, rev)
                self.assertEqual("::error::%s" % refused.exception,
                                 self.ONLY % LOCAL + LOCAL + " line 4, <file:more/a>, an include line" + said)
                rc, out, err = self.move()
                self.assertEqual((rc, out), (1, []), err)
                self.assertIn("::error::%s has the include line 4, <file:more/a>:" % LOCAL, err)

    def test_a_configuration_file_that_the_commit_cannot_give_is_refused(self):
        """A line behind a symbolic link or outside the commit's tree would be no line to a reader that passes over
        what it cannot open."""
        for name, files, said in (
                ("the root's file, a link", {ROOT_FILE: ("more/a",), "more/a": self.BLOCK},
                 ".buckconfig at HEAD is no regular file (git mode 120000)"),
                ("the folder, a link", {FOLDER: ("more",), "more/a": self.BLOCK},
                 ".buckconfig.d at HEAD is no regular file (git mode 120000)"),
                ("a link in the folder", {FOLDER + "/a": ("../more/a",), "more/a": self.BLOCK},
                 ".buckconfig.d/a at HEAD is no regular file (git mode 120000)"),
                ("an include through a link", {ROOT_FILE: "<file:l/a>\n", "l": ("more",), "more/a": self.BLOCK},
                 "l/a at HEAD is under l, which is no folder (git mode 120000)"),
                ("an include that leaves the tree", {ROOT_FILE: "\n<file:more/../../a>\n"},
                 ".buckconfig line 2, <file:more/../../a>, names no file of the commit's tree"),
                ("an include by an absolute path", {ROOT_FILE: "<?file:/etc/a>\n"},
                 ".buckconfig line 1, <?file:/etc/a>, names no file of the commit's tree")):
            with self.subTest(case=name):
                self.commit_files({LOCAL: self.PIN, **files})
                rc, out, err = self.move()
                self.assertEqual((rc, out), (1, []), err)
                self.assertEqual(err.splitlines()[-1], "::error::" + said)

    def test_before_s_lines_are_not_read_and_a_removed_line_is_no_refusal(self):
        """The change that drops the key passes, and so does one that repairs a tree that sets it elsewhere."""
        for name, before in (("the one line", {LOCAL: self.PIN + "  shared_image = x\n"}),
                             ("a line in the root's file", {ROOT_FILE: self.BLOCK, LOCAL: self.PIN})):
            with self.subTest(before=name):
                was = self.commit_files(before)
                self.commit_files({LOCAL: self.PIN})
                rc, out, err = self.move(was)
                self.assertEqual((rc, out), (0, ["tests_repin=false", "tests_image=" + IMAGE]), err)

    def test_the_image_form_reads_the_local_file_alone(self):
        """images.yml's verify-pins checks out no other configuration file and keeps no credential to fetch one: in a
        clone that lacks the root's file, --image prints the image, and ROOT BEFORE LISTED fails on the read."""
        source = self.root
        helpers.git(source, "config", "uploadpack.allowfilter", "true")
        helpers.git(source, "config", "uploadpack.allowanysha1inwant", "true")
        rev = self.commit_files({ROOT_FILE: self.BLOCK, LOCAL: self.PIN})
        self.assertEqual(self.image(rev)[:2], (0, [IMAGE]))
        clone = os.path.join(self._tmp.name, "clone")
        helpers.git(self._tmp.name, "clone", "-q", "--no-checkout", "--filter=blob:none", "file://" + source, clone)
        helpers.git(clone, "cat-file", "blob", "HEAD:" + LOCAL)
        helpers.git(clone, "remote", "set-url", "origin", "file://" + os.path.join(self._tmp.name, "gone.git"))
        rc, out, err = self.image("HEAD", repo=clone)
        self.assertEqual((rc, out), (0, [IMAGE]), err)
        rc, out, err = self.move(repo=clone)
        self.assertEqual((rc, out), (1, []), err)
        self.assertIn("::error::.buckconfig at HEAD cannot be read", err)


class ThirdParty(unittest.TestCase):
    def run_third_party(self, site, *args):
        """third-party.py, run by a python whose one folder for third-party packages is site: (its exit, its standard
        output's lines, its standard error)."""
        r = subprocess.run([sys.executable, "-S", THIRD_PARTY, *args], capture_output=True, text=True,
                           env=dict(os.environ, PYTHONPATH=site, PYTHONDONTWRITEBYTECODE="1"))
        return r.returncode, r.stdout.splitlines(), r.stderr

    def test_a_bytecode_cache_is_no_package(self):
        """A module, a package and a .pth file in a site-packages folder are third-party Python; its __pycache__
        folder, which holds bytecode and no package, is none, and nor is a file of no module."""
        with tempfile.TemporaryDirectory(prefix="oft-third-party-") as d:
            site = os.path.join(d, "site-packages")
            for rel in ("__pycache__/m.cpython-312.pyc", "m.py", "pkg/__init__.py", "planted.pth", "notes.txt"):
                os.makedirs(os.path.dirname(os.path.join(site, rel)), exist_ok=True)
                open(os.path.join(site, rel), "w").close()
            third = [os.path.join(site, name) for name in ("m.py", "pkg", "planted.pth")]
            self.assertEqual(self.run_third_party(site, "list")[:2], (0, third))
            rc, _, err = self.run_third_party(site, "check")
            self.assertEqual(rc, 1, err)
            self.assertIn("python3 finds third-party Python: " + ", ".join(third), err)
            for path in third:
                os.remove(path) if os.path.isfile(path) else os.remove(os.path.join(path, "__init__.py"))
            os.rmdir(os.path.join(site, "pkg"))
            self.assertEqual(self.run_third_party(site, "list")[:2], (0, []))
            self.assertEqual(self.run_third_party(site, "check")[:2],
                             (0, ["python3 finds no third-party module, package or .pth file"]))


if __name__ == "__main__":
    unittest.main()
