"""Tests of buck2/python/git_objects.py over archives that the test writes itself from `git cat-file --batch` of
planted repositories, each object's line and content in id order: the check of each object from the commit id down,
and the bare repository that lay writes, read by git as a case reads it."""
import io
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import git_objects  # noqa: E402

TEST_NAMED = (".", "/.gitattributes")

EMAIL = "t" + "@" + "example.invalid"
GIT_ENV = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": EMAIL, "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": EMAIL,
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "PATH": os.environ["PATH"]}
# The archive holds each object as its id names it, never as a replace ref of the planted repository shows it.
RAW = {"GIT_NO_REPLACE_OBJECTS": "1"}


def git(repo: Path, *argv: str, input: bytes | None = None, env: dict | None = None) -> bytes:
    return subprocess.run(["git", "-C", str(repo), *argv], input=input, check=True, capture_output=True,
                          env={**GIT_ENV, **(env or {})}).stdout


def text(repo: Path, *argv: str, env: dict | None = None) -> str:
    return git(repo, *argv, env=env).decode().strip()


def laid(dest: Path, *argv: str, input: bytes | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "--git-dir", str(dest), *argv], input=input, capture_output=True, env=GIT_ENV)


def commit(repo: Path, files: dict, parents: list[str], message: str) -> str:
    """Commit exactly files (path: text, ("exec", text) or ("link", target)) with those parents."""
    for entry in repo.iterdir():
        if entry.name != ".git":
            shutil.rmtree(entry) if entry.is_dir() and not entry.is_symlink() else entry.unlink()
    for rel, value in files.items():
        path = repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        kind, body = value if isinstance(value, tuple) else ("file", value)
        if kind == "link":
            os.symlink(body, path)
        else:
            path.write_text(body)
            path.chmod(0o755 if kind == "exec" else 0o644)
    git(repo, "add", "-A")
    tree = text(repo, "write-tree")
    return text(repo, "commit-tree", tree, *[a for p in parents for a in ("-p", p)], "-m", message)


def ids_for(repo: Path, made: str, paths: list[str]) -> set[str]:
    """The commit, its root tree, each tree on the way to each path and each tree and blob under it."""
    ids = {made, text(repo, "rev-parse", made + "^{tree}", env=RAW)}
    for path in paths:
        parts = path.split("/")
        ids |= {text(repo, "rev-parse", "%s:%s" % (made, "/".join(parts[:n])), env=RAW)
                for n in range(1, len(parts))}
        listed = text(repo, "ls-tree", "-r", "-t", "--format=%(objectname)", made, "--", path, env=RAW)
        ids |= set(listed.split())
    return ids


def objects(repo: Path, ids) -> dict[str, tuple[str, bytes]]:
    out = git(repo, "cat-file", "--batch", input="".join(i + "\n" for i in sorted(ids)).encode(), env=RAW)
    got, at = {}, 0
    while at < len(out):
        end = out.index(b"\n", at)
        oid, kind, size = out[at:end].decode().split(" ")
        got[oid] = (kind, out[end + 1:end + 1 + int(size)])
        at = end + 1 + int(size) + 1
    return got


def archive(held: dict[str, tuple[str, bytes]]) -> bytes:
    return b"".join(b"%s %s %d\n" % (oid.encode(), kind.encode(), len(content)) + content
                    for oid, (kind, content) in sorted(held.items()))


class Laid(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.repo = self.tmp / "repo"
        self.repo.mkdir()
        git(self.repo, "init", "-q")

    def assert_mismatch(self, data: bytes, row, *named: str) -> None:
        dest = self.tmp / "dest"
        with self.assertRaises(git_objects.ObjectMismatch) as caught:
            git_objects.lay(data, str(dest), row)
        for name in named:
            self.assertIn(name, str(caught.exception))
        self.assertFalse(dest.exists())


class Tree(Laid):
    FILES = {
        "keep/a/one.txt": "one\n",
        "keep/a/run.sh": ("exec", "#!/bin/sh\necho run\n"),
        "keep/a/link": ("link", "one.txt"),
        "keep/a/deep/two.txt": "two\n",
        "keep/b.txt": "beside\n",
        "outside/three.txt": "three\n",
        "outside/more/four.txt": "four\n",
        ".gitattributes": "*.txt text eol=lf\n",
    }

    def setUp(self):
        super().setUp()
        self.commit = commit(self.repo, self.FILES, [], "planted")
        self.held = objects(self.repo, ids_for(self.repo, self.commit, ["keep/a"]))

    def test_archive_with_worktree_attributes_gives_the_files_with_their_modes(self):
        dest = self.tmp / "dest"
        git_objects.lay(archive(self.held), str(dest), None)
        run = laid(dest, "archive", "--worktree-attributes", self.commit, "keep/a")
        self.assertEqual(run.returncode, 0, run.stderr)
        with tarfile.open(fileobj=io.BytesIO(run.stdout)) as tar:
            members = {m.name: m for m in tar.getmembers()}
            self.assertEqual(sorted(n for n, m in members.items() if not m.isdir()),
                             ["keep/a/deep/two.txt", "keep/a/link", "keep/a/one.txt", "keep/a/run.sh"])
            self.assertEqual(tar.extractfile(members["keep/a/one.txt"]).read(), b"one\n")
            self.assertEqual(tar.extractfile(members["keep/a/deep/two.txt"]).read(), b"two\n")
            self.assertEqual(tar.extractfile(members["keep/a/run.sh"]).read(), b"#!/bin/sh\necho run\n")
            self.assertTrue(members["keep/a/run.sh"].mode & 0o100)
            self.assertFalse(members["keep/a/one.txt"].mode & 0o111)
            self.assertTrue(members["keep/a/link"].issym())
            self.assertEqual(members["keep/a/link"].linkname, "one.txt")

    def test_a_blob_of_another_tree_under_its_own_id_is_reached_by_no_walk(self):
        other = text(self.repo, "rev-parse", self.commit + ":outside/three.txt")
        self.assert_mismatch(archive({**self.held, **objects(self.repo, [other])}), None, other)

    def test_another_blob_under_the_id_that_the_tree_names_does_not_hash_to_it(self):
        blob = text(self.repo, "rev-parse", self.commit + ":keep/a/one.txt")
        other = text(self.repo, "rev-parse", self.commit + ":outside/three.txt")
        planted = {**self.held, blob: objects(self.repo, [other])[other]}
        self.assert_mismatch(archive(planted), None, blob, "keep/a/one.txt", self.commit)

    def every_object(self) -> dict[str, tuple[str, bytes]]:
        """Each object of the planted commit, as its repository holds it loose."""
        return objects(self.repo, text(self.repo, "rev-list", "--objects", "--no-object-names", self.commit).split())

    def test_git_refuses_a_packed_object_whose_bytes_do_not_hash_to_its_id(self):
        blob = text(self.repo, "rev-parse", self.commit + ":keep/a/one.txt")
        dest = self.tmp / "dest"
        git(self.tmp, "init", "--bare", "-q", str(dest))
        git_objects._write_pack(str(dest / "objects" / "pack"), {**self.every_object(), blob: ("blob", b"not one\n")})
        fsck = laid(dest, "fsck", "--full", "--strict")
        self.assertNotEqual(fsck.returncode, 0)
        self.assertIn("packed %s from " % blob, fsck.stderr.decode())


class Replaced(Laid):
    """R, A, B and H, each on the one before, with B replaced by B', a graft of B onto R."""

    def setUp(self):
        super().setUp()
        self.r = commit(self.repo, {"p/f.txt": "r\n"}, [], "R")
        self.a = commit(self.repo, {"p/f.txt": "a\n"}, [self.r], "A")
        self.b = commit(self.repo, {"p/f.txt": "b\n"}, [self.a], "B")
        self.h = commit(self.repo, {"p/f.txt": "h\n"}, [self.b], "H")
        git(self.repo, "update-ref", "refs/heads/main", self.h)
        git(self.repo, "replace", "--graft", self.b, self.r)
        self.replacement = text(self.repo, "rev-parse", "refs/replace/" + self.b)
        ids = set()
        for made in (self.h, self.b, self.replacement, self.r):
            ids |= ids_for(self.repo, made, ["p"])
        self.data = archive(objects(self.repo, ids))

    def test_a_replaced_commit_is_no_boundary(self):
        dest = self.tmp / "dest"
        git_objects.lay(self.data, str(dest), None, {"refs/replace/" + self.b: self.replacement, "HEAD": self.h})
        self.assertFalse((dest / "shallow").exists())
        log = laid(dest, "log", "--format=%H", "HEAD", "--", "p")
        self.assertEqual((log.returncode, log.stderr), (0, b""))
        self.assertEqual(log.stdout.decode().split(), text(self.repo, "log", "--format=%H", self.h, "--", "p").split())
        self.assertEqual(log.stdout.decode().split(), [self.h, self.b, self.r])

    def test_without_its_replace_ref_the_commit_whose_first_parent_is_absent_is_a_boundary(self):
        dest = self.tmp / "dest"
        git_objects.lay(self.data, str(dest), None, {"HEAD": self.h})
        self.assertEqual((dest / "shallow").read_text(), self.b + "\n")


class Merge(Laid):
    """R, then P on it, S a root of its own, and C, the merge of S into P; the archive holds C and P alone."""

    def setUp(self):
        super().setUp()
        self.r = commit(self.repo, {"p/f.txt": "r\n"}, [], "R")
        self.p = commit(self.repo, {"p/f.txt": "p\n"}, [self.r], "P")
        self.s = commit(self.repo, {"p/s.txt": "s\n"}, [], "S")
        self.c = commit(self.repo, {"p/f.txt": "p\n", "p/s.txt": "s\n"}, [self.p, self.s], "C")
        self.data = archive(objects(self.repo, ids_for(self.repo, self.c, ["p"]) | ids_for(self.repo, self.p, ["p"])))

    def test_an_archive_of_every_commit_answers_with_the_first_parent_that_it_lacks_a_boundary(self):
        dest = self.tmp / "dest"
        git_objects.lay(self.data, str(dest), None)
        log = laid(dest, "log", "--first-parent", "--format=%H", self.c)
        self.assertEqual((log.returncode, log.stderr), (0, b""))
        self.assertEqual(log.stdout.decode().split(), [self.c, self.p])
        first = laid(dest, "rev-parse", self.c + "^1")
        self.assertEqual((first.returncode, first.stdout.decode().strip(), first.stderr), (0, self.p, b""))
        self.assertEqual((dest / "shallow").read_text(), self.p + "\n")
        tags = laid(dest, "for-each-ref", "--format=%(refname)").stdout.decode().split()
        self.assertEqual(tags, sorted(["refs/tags/c-" + self.c, "refs/tags/c-" + self.p]))

    def test_laid_with_walk_commit_it_names_the_extra_commit(self):
        self.assert_mismatch(self.data, (self.c, "commit"), self.p)

    def test_laid_with_walk_commit_it_names_the_missing_commit(self):
        other = archive(objects(self.repo, ids_for(self.repo, self.p, ["p"])))
        self.assert_mismatch(other, (self.c, "commit"), self.c)


if __name__ == "__main__":
    unittest.main()
