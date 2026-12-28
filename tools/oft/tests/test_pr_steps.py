"""tools/oft/ci/pr-steps.sh with a REPO that is a jj workspace with no .git, as a Legion virtual workspace is: each git
command on REPO runs on the git directory that holds the workspace's commits (the script's header says why), so the
merge commit it makes, and a rehearsal of this repository's pr.yml, are those of a git clone of the same commits, and a
HEAD or BASE that starts with HEAD starts at the workspace's own HEAD, the first parent of its working-copy commit.
Skipped where jj is not installed, as on CI.
"""
import os
import re
import shutil
import subprocess
import tempfile
import unittest

from oft.tests.helpers import HAVE_WORKFLOWS, NO_WORKFLOWS, WORKFLOWS, git
from oft.tests.test_workflow_verdicts import PR_STEPS, PrStepsRehearsal, run

NO_TOOLS = "jj, git or flock is not installed (OSSV's CI installs no jj)"


def jj_workspace(d, origin, *, ceiling=None):
    """A workspace, made with --no-colocate, of a colocated jj clone of the git repository ORIGIN, under D: its HEAD is
    ORIGIN's HEAD, and git cannot read it.  Gives (the workspace, the environment its jj runs with)."""
    config = os.path.join(d, "jj.toml")
    with open(config, "w") as f:
        f.write('[user]\nname = "t"\nemail = "t@t"\n[ui]\ncolor = "never"\npaginate = "never"\n')
    env = {"JJ_CONFIG": config}
    full = dict({k: v for k, v in os.environ.items() if not k.startswith("JJ_")}, **env)
    clone, ws = os.path.join(d, "jj-clone"), os.path.join(d, "jj-ws")
    for cwd, args in ((d, ["git", "clone", "--colocate", origin, clone]),
                      (clone, ["workspace", "add", "--no-colocate", "--name", "ws", ws])):
        subprocess.run(["jj", *args], cwd=cwd, env=full, check=True, capture_output=True, timeout=120)
    assert not os.path.lexists(os.path.join(ws, ".git"))
    assert subprocess.run(["git", "-C", ws, "rev-parse", "HEAD"], capture_output=True,
                          env=dict(os.environ, GIT_CEILING_DIRECTORIES=ceiling) if ceiling else None).returncode != 0
    return ws, env


@unittest.skipUnless(HAVE_WORKFLOWS, NO_WORKFLOWS)
@unittest.skipUnless(shutil.which("jj") and shutil.which("git") and shutil.which("flock"), NO_TOOLS)
class PrStepsJjWorkspace(PrStepsRehearsal):

    def test_the_merge_commit_is_the_git_clone_s_and_head_is_the_workspace_s(self):
        """--merge-ref-only prints the same commit over a jj workspace as over a git clone of the same commits, for
        commits named by id and by HEAD (the git clone's HEAD, the workspace's first parent: the same commit), for a
        push, and exits 1 for a HEAD that conflicts with BASE in both."""
        with tempfile.TemporaryDirectory(prefix="oft-pr-steps-") as d:
            repo = os.path.join(d, "git")
            os.mkdir(repo)
            git(repo, "init", "-q")
            root = self.commit(repo, {"root.txt": "root\n"}, "root")
            head = self.commit(repo, {"head.txt": "head\n"}, "head")
            branch = git(repo, "symbolic-ref", "--short", "HEAD")
            git(repo, "checkout", "-q", "-b", "other", root)
            base = self.commit(repo, {"base.txt": "base\n"}, "base")
            conflict = self.commit(repo, {"head.txt": "another head\n"}, "conflict")
            git(repo, "checkout", "-q", branch)
            ws, env = jj_workspace(d, repo)
            for flags, names, code in (((), (head, base), 0), ((), ("HEAD", base), 0), ((), ("HEAD~1", head), 0),
                                       (("--event", "push"), ("HEAD", base), 0), ((), (head, conflict), 1)):
                with self.subTest(flags=flags, names=names):
                    r = run(["bash", PR_STEPS, "--merge-ref-only", *flags, *names], REPO=repo)
                    self.assertEqual(r.returncode, code, r.stderr)
                    s = run(["bash", PR_STEPS, "--merge-ref-only", *flags, *names], REPO=ws, **env)
                    self.assertEqual((s.returncode, s.stdout), (r.returncode, r.stdout), s.stderr)
                    if code:
                        self.assertIn("conflicts with BASE", s.stderr)
                    elif not flags:
                        self.assertEqual(git(repo, "log", "-1", "--format=%P", r.stdout.strip()).split(),
                                         [git(repo, "rev-parse", names[1]), git(repo, "rev-parse", names[0])])

    def test_unreadable_jj_does_not_select_the_outer_git_checkout(self):
        with tempfile.TemporaryDirectory(prefix="oft-pr-steps-") as d:
            repo = os.path.join(d, "git")
            os.mkdir(repo)
            git(repo, "init", "-q")
            root = self.commit(repo, {"root.txt": "root\n"}, "root")
            self.commit(repo, {"head.txt": "head\n"}, "head")
            ws, env = jj_workspace(repo, repo, ceiling=repo)
            fakebin = os.path.join(d, "bin")
            os.mkdir(fakebin)
            shim = os.path.join(fakebin, "jj")
            with open(shim, "w") as out:
                out.write("#!/bin/sh\nexit 37\n")
            os.chmod(shim, 0o755)
            broken = dict(env, PATH=fakebin + os.pathsep + os.environ["PATH"], GIT_DIR=os.path.join(repo, ".git"))
            args = ["bash", PR_STEPS, "--event", "push", "--merge-ref-only", "HEAD", root]
            failed = run(args, REPO=ws, **broken)
            self.assertNotEqual(failed.returncode, 0, failed.stdout + failed.stderr)
            good = run(args, REPO=ws, **env)
            self.assertEqual((good.returncode, good.stdout.strip()), (0, git(repo, "rev-parse", "HEAD")), good.stderr)

    def test_git_checkout_in_a_colocated_workspace_sets_the_push_head(self):
        with tempfile.TemporaryDirectory(prefix="oft-pr-steps-") as d:
            repo = os.path.join(d, "git")
            os.mkdir(repo)
            git(repo, "init", "-q")
            root = self.commit(repo, {"root.txt": "root\n"}, "root")
            head = self.commit(repo, {"head.txt": "head\n"}, "head")
            _, env = jj_workspace(d, repo)
            colocated = os.path.join(d, "jj-clone")
            for target in (root, head):
                git(colocated, "checkout", "-q", target)
                result = run(["bash", PR_STEPS, "--event", "push", "--merge-ref-only", "HEAD", root],
                             REPO=colocated, **env)
                self.assertEqual((result.returncode, result.stdout.strip()), (0, target), result.stderr)

    def test_a_rehearsal_of_this_repository_s_pr_yml_is_the_git_clone_s(self):
        """--plan-only over a jj workspace runs what it runs over a git clone of the same commits: the checkout (a clone
        of the workspace's git directory), the requirements and the workflow read at the merge commit and at BASE, and
        each step whose script is a file of .github/scripts/pr/ read from BASE; its summary.txt is the same, but for
        each step's seconds, and holds no `FAIL setup: ` line."""
        with open(os.path.join(WORKFLOWS, "pr.yml")) as f:
            workflow = f.read()
        with tempfile.TemporaryDirectory(prefix="oft-pr-steps-") as d:
            repo, base = self.fixture(d, workflow)
            head = self.commit(repo, {"change.txt": "c\n"}, "the change")
            ws, env = jj_workspace(d, repo)
            said = {}
            for name, where, more in (("git", repo, {}), ("jj", ws, env)):
                # a run that stops before it writes OUT must not read as the other run's summary
                shutil.rmtree(os.path.join(d, "out"), ignore_errors=True)
                rc, summary, out = self.rehearse(d, where, head, base, "--plan-only", **more)
                self.assertNotIn("FAIL setup: ", summary, summary + out)
                said[name] = rc, re.sub(r" \(\d+ s\)", "", summary)
            self.assertEqual(said["jj"], said["git"])
            self.assertRegex(said["git"][1], r"(?m)^(PASS|FAIL\(\d+\)) plan/base( |$)")


if __name__ == "__main__":
    unittest.main()
