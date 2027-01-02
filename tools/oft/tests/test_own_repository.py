"""oft/tests/__init__.py takes the git variables of the caller's shell away, so the git of a test's throwaway repository
never commits to the repository that the caller works in."""
import os
import subprocess
import sys
import tempfile
import unittest

import oft.tests

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(oft.tests.__file__))))


class NoInheritedRepository(unittest.TestCase):
    def test_the_git_of_a_test_writes_its_own_repository_whatever_the_caller_exported(self):
        with tempfile.TemporaryDirectory(prefix="oft-tests-case-") as d:
            caller, own = os.path.join(d, "caller"), os.path.join(d, "own")
            for path in (caller, own):
                os.mkdir(path)
            subprocess.run(["git", "init", "-q", caller], check=True)
            gitdir = os.path.join(caller, ".git")
            child = ("import subprocess, sys; sys.path.insert(0, sys.argv[1]); import oft.tests; "
                     "git = ['git', '-C', sys.argv[2], '-c', 'user.name=t', '-c', 'user.email=t@t']; "
                     "subprocess.run([*git, 'init', '-q'], check=True); "
                     "subprocess.run([*git, 'commit', '-q', '--allow-empty', '-m', 'a test'], check=True); "
                     # of these commands a push alone writes its ref under GIT_NAMESPACE
                     "subprocess.run([*git, 'push', '-q', '.', 'HEAD:refs/heads/pushed'], check=True)")
            subprocess.run([sys.executable, "-c", child, TOOLS, own], check=True, env=dict(
                os.environ, GIT_DIR=gitdir, GIT_WORK_TREE=caller, GIT_COMMON_DIR=gitdir,
                GIT_INDEX_FILE=os.path.join(gitdir, "index"), GIT_OBJECT_DIRECTORY=os.path.join(gitdir, "objects"),
                GIT_NAMESPACE="caller"))
            commits = {path: subprocess.run(["git", "-C", path, "rev-list", "--count", *refs], check=True, text=True,
                                            capture_output=True).stdout.strip()
                       for path, refs in ((caller, ["--all"]), (own, ["refs/heads/pushed"]))}
            self.assertEqual(commits, {caller: "0", own: "1"})
            self.assertFalse(os.path.exists(os.path.join(gitdir, "index")))
