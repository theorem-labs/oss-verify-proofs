"""tools/oft/ci/project-models/tests-image.py, the one reader of the test image's pin, whose docstring holds its rules
and refusals, and buck2/python/image/third-party.py, the image's rule of the third-party Python it holds.  This module
holds the fixtures of every test of the reader, test_workflow_verdicts' among them (LpsPinTestImageTest and
ImagesAttestationTest run the workflows' steps that call it): the file's name, the package, the section, the key, the
scheme, two images of the package and a placeholder of another, fixed here and not read from the reader, and config(),
which writes the file."""
import importlib.util
import os
import subprocess
import sys
import tempfile
import unittest

from oft.tests import helpers

READER = os.path.join(helpers.REPO, "tools", "oft", "ci", "project-models", "tests-image.py")
THIRD_PARTY = os.path.join(helpers.REPO, "buck2", "python", "image", "third-party.py")
# The file's name and the scheme apart from its image, each in parts: lint reads the whole name as a private host name,
# and a scheme with its image as a link.
LOCAL = ".buckconfig" ".local"
PACKAGE = "ghcr.io/theorem-labs/oss-verify-tests"
SECTION, KEY = "[ossv_platforms]", "tests_image"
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


class ReaderValue(Reader):
    def test_the_value_as_buck2_reads_the_key(self):
        """A section line closes with ] before any ` #` comment; a comment line, after # or ;, is no key, another key
        is none, and the value stands as written, trimmed of Rust's White_Space alone, so a \\x1c, which Python's
        strip() also takes, stays; a line that ends in a backslash goes on in the next unless it is a comment, and a
        comment that follows it adds nothing, so a key line that ends in one takes the tests_image line after it into
        its value, and only a newline ends a line; no file and no key each read as empty (Buck2's
        legacy_configs/parser.rs, parse_lines)."""
        for name, text, want in (
                ("the value", config(PLACEHOLDER), PLACEHOLDER),
                ("a comment after the section line", "[ossv_platforms] # the pools\ntests_image=x\n", "x"),
                ("a comment line", "[ossv_platforms]\n# tests_image = y\n; tests_image = z\ntests_image = x\n", "x"),
                ("a `;` comment line that ends in a backslash",
                 "[ossv_platforms]\n; note \\\n  tests_image = %s\n" % (SCHEME + IMAGE), SCHEME + IMAGE),
                ("a value that goes on in the next line", "[ossv_platforms]\ntests_image = a\\\n  b\n", "ab"),
                ("a `;` comment after a line that ends in a backslash",
                 "[ossv_platforms]\ntests_image = %s\\\n; note\n" % (SCHEME + IMAGE), SCHEME + IMAGE),
                ("a `#` comment after a line that ends in a backslash",
                 "[ossv_platforms]\ntests_image = %s\\\n# note\n" % (SCHEME + IMAGE), SCHEME + IMAGE),
                ("a value that ends in \\x1c", "[ossv_platforms]\ntests_image = %s\x1c\n" % (SCHEME + IMAGE),
                 SCHEME + IMAGE + "\x1c"),
                ("the value on the line after `tests_image = \\`",
                 "[ossv_platforms]\n  rocq_pool = rocq\n  tests_image = \\\n    %s\n" % (SCHEME + IMAGE),
                 SCHEME + IMAGE),
                ("the line folded into the key before it",
                 "[ossv_platforms]\n  rocq_pool = rocq\\\n  tests_image = %s\n" % (SCHEME + IMAGE), ""),
                ("a line separator inside a line", "[ossv_platforms]\nrocq_pool = r\u2028tests_image = x\n", ""),
                ("another key", "[ossv_platforms]\n  tests_images = x\n", ""),
                ("the section with no key", "[ossv_platforms]\n  rocq_pool = rocq\n", ""),
                ("no such file", None, "")):
            with self.subTest(case=name):
                self.assertEqual(self.value(self.commit(text)), want)


class ReaderSections(Reader):
    def test_the_key_under_any_other_section_is_refused_naming_it(self):
        """Only [ossv_platforms] may set the key (the reader's docstring): under `[ ossv_platforms ]`, whose name keeps
        its blanks, under another section, after a section line with no closing ], which opens no section and closes
        the one before it, and before every section, it is refused by each form, naming the line."""
        for name, text, said in (
                ("blanks inside the brackets", "[ ossv_platforms ]\ntests_image = x\n",
                 "line 2, tests_image = x, under [ ossv_platforms ]"),
                ("a block of that name after the pin",
                 config(SCHEME + IMAGE) + "[ ossv_platforms ]\n  tests_image = y\n",
                 "line 5, tests_image = y, under [ ossv_platforms ]"),
                ("another section", config("x", section="[other]"), "line 3, tests_image = x, under [other]"),
                ("before every section", "tests_image = x\n[ossv_platforms]\n",
                 "line 1, tests_image = x, under no section"),
                ("after a section line with no closing ]", "[ossv_platforms\ntests_image = %s\n" % (SCHEME + IMAGE),
                 "line 2, tests_image = %s, under no section" % (SCHEME + IMAGE)),
                ("after a section line with no closing ] that follows the section",
                 "[ossv_platforms]\n  rocq_pool = rocq\n[other\n  tests_image = %s\n" % (SCHEME + IMAGE),
                 "line 4, tests_image = %s, under no section" % (SCHEME + IMAGE))):
            with self.subTest(case=name):
                rev = self.commit(text)
                for rc, out, err in (self.image(rev), self.move()):
                    self.assertEqual((rc, out), (1, []), err)
                    self.assertIn("::error::%s sets tests_image outside [ossv_platforms], %s: only [ossv_platforms] "
                                  "may set it" % (LOCAL, said), err)


class ReaderImage(Reader):
    def test_an_image_of_the_package_by_digest_and_none(self):
        for name, value, want in (("the package by digest", SCHEME + IMAGE, IMAGE),
                                  ("another image", PLACEHOLDER, ""),
                                  ("a name that starts like the package", SCHEME + PACKAGE + "-x@sha256:" + "3c" * 32,
                                   ""),
                                  ("no value", "", "")):
            with self.subTest(case=name):
                rc, out, err = self.image(self.commit(config(value)))
                self.assertEqual((rc, out), (0, [want]), err)
        rc, out, err = self.image(self.commit(None))
        self.assertEqual((rc, out), (0, [""]), err)

    def test_the_package_named_in_another_form_is_refused(self):
        """By tag, bare, by a short digest, with another scheme or with none: each names the package, and none is
        an image by digest that Buck2 takes; the value itself reads as written."""
        for name, value in (("a tag", SCHEME + PACKAGE + ":latest"), ("bare", SCHEME + PACKAGE),
                            ("a short digest", SCHEME + PACKAGE + "@sha256:" + "3c" * 31),
                            ("another scheme", "oci:" + "//" + IMAGE), ("no scheme", IMAGE)):
            with self.subTest(case=name):
                rev = self.commit(config(value))
                for rc, out, err in (self.image(rev), self.move()):
                    self.assertEqual((rc, out), (1, []), err)
                    self.assertIn("must name the test image by one digest", err)
                self.assertEqual(self.value(rev), value)


class ReaderIncludes(Reader):
    def test_an_include_line_is_refused_naming_it(self):
        """The pin as it was, and an include line added: Buck2 reads the named file's keys as this file's, so the
        pin read here may not be the one it takes, and each form refuses the file, naming the line by its number and
        its text.  Buck2 finds the include anywhere in a line that is neither a section nor a key, and in a line that a
        backslash goes on from."""
        pinned = config(SCHEME + IMAGE)
        for name, text, said in (
                ("an include", pinned + "<file:other.cfg>\n", "the include line 4, <file:other.cfg>:"),
                ("an indented include", pinned + "    <file:other.cfg>\n", "the include line 4, <file:other.cfg>:"),
                ("an optional include", pinned + "<?file:mine.cfg>\n", "the include line 4, <?file:mine.cfg>:"),
                ("an include split by a backslash", pinned + "<fi\\\n  le:y>\n", "the include line 4, <file:y>:"),
                ("an include inside a line", pinned + "x <file:y>\n", "the include line 4, x <file:y>:"),
                ("two includes", "<file:a>\n" + pinned + "<?file:b>\n",
                 "the include line 1, <file:a>; line 5, <?file:b>:")):
            with self.subTest(case=name):
                rev = self.commit(text)
                for rc, out, err in (self.image(rev), self.move()):
                    self.assertEqual((rc, out), (1, []), err)
                    self.assertIn("::error::%s has %s Buck2 takes the included file's keys as this file's"
                                  % (LOCAL, said), err)

    def test_a_file_with_no_include_line_passes(self):
        """The same pin with no include, and with `file:` only in a comment line (Buck2's local configuration's
        second line has one) or in a key's value; and a commit with no such file gives no pin."""
        pinned = config(SCHEME + IMAGE)
        for name, text in (("no include", pinned),
                           ("file: in a comment line", "# this file: the release cut drops it\n" + pinned),
                           ("an include's form in a comment line", pinned + "# <file:other.cfg>\n"),
                           ("an include's form in a `;` comment line", pinned + "; <file:x.inc>\n"),
                           ("an include's form in a value", pinned + "  notes = <file:other.cfg>\n")):
            with self.subTest(case=name):
                rev = self.commit(text)
                self.assertEqual(self.image(rev)[:2], (0, [IMAGE]))
                self.assertEqual(self.move()[:2], (0, ["tests_repin=true", "tests_image=" + IMAGE]))
        rev = self.commit(None)
        self.assertEqual(self.image(rev)[:2], (0, [""]))
        self.assertEqual(self.move()[:2], (0, ["tests_repin=false", "tests_image="]))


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


class ReaderSecondLine(Reader):
    def test_a_second_tests_image_line_is_refused_naming_each_line(self):
        """A second tests_image line of [ossv_platforms], whole, split by a backslash, or in a second block of that
        section: each form refuses the file, naming every tests_image line of the section by its number and its
        text, joined as Buck2 joins it."""
        for name, text, said in (
                ("whole", config("a") + "  tests_image = b\n", "line 3, tests_image = a; line 4, tests_image = b"),
                ("split by a backslash", config("a") + "  tests_\\\n  image = b\n",
                 "line 3, tests_image = a; line 4, tests_image = b"),
                ("in a second block", config("a") + "[other]\n  k = v\n[ossv_platforms]\n  tests_image = b\n",
                 "line 3, tests_image = a; line 7, tests_image = b")):
            with self.subTest(case=name):
                rev = self.commit(text)
                for rc, out, err in (self.image(rev), self.move()):
                    self.assertEqual((rc, out), (1, []), err)
                    self.assertIn("::error::%s sets tests_image of [ossv_platforms] 2 times, %s: one value is the pin"
                                  % (LOCAL, said), err)


class ReaderName(Reader):
    def test_name_prints_the_package(self):
        self.assertEqual(self.run_reader("--name")[:2], (0, [PACKAGE]))


@unittest.skipUnless(os.path.isfile(THIRD_PARTY), "no buck2/python/image/third-party.py beside tools/oft")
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
