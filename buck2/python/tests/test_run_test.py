"""Tests of buck2/python/run_test.py, the command of a tool test action, and of script_case.py, run as an action runs
them: by the interpreter of an environment that make_env.py makes from wheels of the running pytest, its dependencies
and PyYAML, over test files planted in a folder of their own, each fixed commit in an archive that the test writes
from `git cat-file --batch` of a planted repository as test_git_objects.py writes them, and each pack of a set of the
tree's files written by pack.py, as a pack action writes it."""

import hashlib
import importlib.metadata
import json
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import textwrap
import time
import zipfile
from pathlib import Path

import pytest

TEST_DATA = ("../make_env.py", "../pack.py", "../script_case.py")
TEST_NAMED = (".", "..", "/buck2")

PYDIR = Path(__file__).resolve().parent.parent
RUN_TEST = PYDIR / "run_test.py"
PACK = PYDIR / "pack.py"
ARCHIVER = PYDIR.parent / "internal" / "ci" / "run_inputs.py"
CUT_SKIP_REASONS = ("the cut tree holds no run_inputs.py, whose archive function pack.py runs",)
DISTS = ("pytest", "pluggy", "iniconfig", "packaging", "pygments", "execnet", "pytest-xdist", "PyYAML")
EMAIL = "t" + "@" + "example.invalid"
GIT_ENV = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": EMAIL, "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": EMAIL,
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "PATH": os.environ["PATH"]}
UNITTEST_OPTIONS = ("-o", "python_functions=ossv_never_a_name", "-o", "python_classes=ossv_never_a_name")


@pytest.fixture(scope="module")
def env(tmp_path_factory):
    """An environment as make_env.py makes it for an action, from wheels of the installed distributions."""
    wheels = tmp_path_factory.mktemp("wheels")
    for name in DISTS:
        dist = importlib.metadata.distribution(name)
        filename = "%s-%s-py3-none-any.whl" % (re.sub(r"[-_.]+", "_", dist.metadata["Name"]), dist.version)
        with zipfile.ZipFile(wheels / filename, "w") as z:
            for file in dist.files:
                if file.parts[0] != ".." and "__pycache__" not in file.parts:
                    z.write(dist.locate_file(file), file.as_posix())
    out = tmp_path_factory.mktemp("env") / "env"
    made = subprocess.run([sys.executable, "-B", str(PYDIR / "make_env.py"), "--python",
                           os.path.realpath(sys._base_executable), "--out", str(out), *map(str, wheels.iterdir())],
                          capture_output=True, text=True)
    assert made.returncode == 0, made.stderr
    return out


def run_test(env, start, *args, timeout=120):
    """run_test.py, started in start by env's interpreter, with a variable of the caller's own."""
    (start / "tmp").mkdir(exist_ok=True)
    caller = {"PATH": os.environ["PATH"], "TMPDIR": str(start / "tmp"), "OSSV_CALLER_ONLY": "1"}
    return subprocess.run([str(env / "bin" / "python3"), "-B", str(RUN_TEST), *map(str, args)], cwd=start,
                          env=caller, capture_output=True, text=True, timeout=timeout)


def plant(start, **files):
    """start/root with each file of files: its name with / for each __, and .txt for a final _txt, else .py."""
    root = start / "root"
    for name, text in files.items():
        rel = name.replace("__", "/")
        path = root / (rel[:-4] + ".txt" if rel.endswith("_txt") else rel + ".py")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(textwrap.dedent(text).lstrip("\n"))
    return root


def passed(ran):
    assert ran.returncode == 0, ran.stdout + ran.stderr


CHILD = """
    import json
    import os
    import subprocess
    import tempfile

    import planted_helper


    def test_dump():
        code = "import json, os, sys; print(json.dumps({'env': dict(os.environ), 'prefix': sys.prefix}))"
        seen = subprocess.run(["python3", "-c", code], capture_output=True, text=True, check=True).stdout
        with open(os.environ["DUMP"], "w") as f:
            json.dump({**json.loads(seen), "tempdir": tempfile.gettempdir()}, f)
    """


@pytest.mark.parametrize("options, set_here", [
    (["--env", "PATH=/x/bin:/usr/bin"], {"PATH": "{env}/bin:/x/bin:/usr/bin"}),
    (["--whole-tree"], {"PATH": "{env}/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin",
                        "OSSV_WHOLE_TREE": "1"}),
], ids=["a planted PATH", "the whole tree"])
def test_a_child_sees_the_action_s_variables_and_none_of_the_caller_s(env, tmp_path, options, set_here):
    plant(tmp_path, test_child=CHILD)
    (tmp_path / "lib").mkdir()
    (tmp_path / "lib" / "planted_helper.py").write_text("")
    dump = tmp_path / "dump.json"
    passed(run_test(env, tmp_path, "--cwd", "root", "--path", "root", "lib", "--out", "out",
                    "--env", "DUMP=%s" % dump, *options, "--", "test_child.py"))
    seen = json.loads(dump.read_text())
    variables = {k: v for k, v in seen["env"].items() if not k.startswith("PYTEST_")}
    home, tmp = Path(variables.pop("HOME")), Path(variables.pop("TMPDIR"))
    shims, _, path = variables.pop("PATH").partition(":")
    assert variables == {
        "TZ": "UTC", "LANG": "C.UTF-8", "PYTHONHASHSEED": "0", "PYTHONPYCACHEPREFIX": str(tmp / "pycache"),
        "OSSV_TEST_ACTION": "1", "PYTHONPATH": "%s/root:%s/lib" % (tmp_path, tmp_path), "COLUMNS": "80", "LINES": "24",
        "DUMP": str(dump), **{k: v for k, v in set_here.items() if k != "PATH"}}
    assert path == set_here["PATH"].format(env=env)
    assert sorted(os.listdir(shims)) == ["python", "python3"]
    assert seen["prefix"] == str(env)
    assert seen["tempdir"] == str(tmp)
    assert len({home, tmp, Path(shims)}) == 3 and home.parent == tmp.parent == Path(shims).parent == tmp_path / "tmp"


def test_a_test_file_that_does_not_parse_is_reported_by_the_workers_as_pytest_reports_it(env, tmp_path):
    plant(tmp_path, test_bad="def test_x(:\n")
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--", "-n", "2", "test_bad.py")
    assert ran.returncode == 1 and "ERROR collecting test_bad.py" in ran.stdout, ran.stdout + ran.stderr
    assert "SyntaxError" in ran.stdout and "INTERNALERROR" not in ran.stdout + ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()


OUTCOMES = """
    import unittest

    import pytest

    SKIP_REASONS = ("no planted service here",)


    def test_passes():
        pass


    def test_skips():
        pytest.skip("no planted service here")


    class Sub(unittest.TestCase):
        def test_sub(self):
            with self.subTest("one", k=1):
                self.skipTest("no planted service here")
    """


ABSENT = """
    import pytest

    SKIP_REASONS = ("no planted tree here",)
    pytest.skip("no planted tree here", allow_module_level=True)
    """


# pytest-xdist's controller reads a subtest's kwargs through SubtestContext again, which applies saferepr to each
# value a second time.
@pytest.mark.parametrize("given, xdist, kwargs", [([], [], "(k=1)"), ([], ["-n", "2"], "(k='1')"),
                                                  (["--timeout", "100"], [], "(k=1)")],
                         ids=["plain", "xdist", "under a timeout"])
def test_the_result_is_written_on_a_pass_alone_with_the_same_bytes_each_time(env, tmp_path, given, xdist, kwargs):
    plant(tmp_path, test_absent=ABSENT, test_outcomes=OUTCOMES)
    args = ("--cwd", "root", "--path", "root", "--out", "out", *given, "--", *xdist, "test_absent.py",
            "test_outcomes.py")
    for _ in range(2):
        passed(run_test(env, tmp_path, *args))
        assert (tmp_path / "out").read_text() == (
            "pass\n"
            "test_absent.py\tskipped\tno planted tree here\n"
            "test_outcomes.py::Sub::test_sub\tpassed\n"
            "test_outcomes.py::Sub::test_sub [one] %s\tskipped\tno planted service here\n"
            "test_outcomes.py::test_passes\tpassed\n"
            "test_outcomes.py::test_skips\tskipped\tno planted service here\n" % kwargs)
        (tmp_path / "out").unlink()
    plant(tmp_path, test_outcomes=OUTCOMES + "\n\n    def test_fails():\n        assert False\n")
    failed = run_test(env, tmp_path, *args)
    assert failed.returncode == 1, failed.stdout + failed.stderr
    assert not (tmp_path / "out").exists()


CUT = """
    import pytest

    CUT_SKIP_REASONS = ("no planted stream beside tools",)


    def test_cut():
        pytest.skip("no planted stream beside tools")


    def test_listed():
        pytest.skip("listed for the file")
    """


def test_the_reasons_file_and_the_whole_tree_reach_the_plugin(env, tmp_path):
    plant(tmp_path, test_cut=CUT)
    (tmp_path / "reasons.txt").write_text("listed for the file\n")
    args = ("--cwd", "root", "--path", "root", "--out", "out")
    passed(run_test(env, tmp_path, *args, "--skip-reasons", "reasons.txt", "--", "test_cut.py"))
    assert (tmp_path / "out").read_text() == (
        "pass\n"
        "test_cut.py::test_cut\tskipped\tno planted stream beside tools\n"
        "test_cut.py::test_listed\tskipped\tlisted for the file\n")
    (tmp_path / "out").unlink()
    unlisted = run_test(env, tmp_path, *args, "--", "test_cut.py")
    assert unlisted.returncode == 1 and "'listed for the file'" in unlisted.stdout, unlisted.stdout
    whole = run_test(env, tmp_path, *args, "--skip-reasons", "reasons.txt", "--whole-tree", "--", "test_cut.py")
    assert whole.returncode == 1 and "'no planted stream beside tools'" in whole.stdout, whole.stdout
    assert not (tmp_path / "out").exists()


LISTS = """
    import os
    from pathlib import Path

    TREE = Path(__file__).parent


    def test_walks_what_is_laid():
        list(os.walk(TREE / "laid"))


    def test_lists_a_folder_named_like_a_laid_one():
        os.listdir(TREE / "laid2")


    def test_globs_a_folder_that_is_not_there():
        list((TREE / "none").glob("*.py"))


    def test_walks_a_folder_laid_in_part():
        list(os.walk(TREE / "part"))


    def test_walks_what_a_scan_leaves_out():
        list(os.walk(TREE / "scan"))


    def test_walks_where_a_pattern_lays_files():
        list(os.walk(TREE / "pattern"))
    """
LAYS = "folder laid\nfolder part\npart part/sub\nscan scan\nleft scan\tscan/left\npattern pattern/*.txt\n"


@pytest.mark.parametrize("xdist", [(), ("-n", "2")], ids=["plain", "xdist"])
def test_a_listing_of_an_undeclared_folder_is_told_on_stderr_and_fails_the_action(env, tmp_path, xdist):
    """So is each listing of a folder that the declarations do not lay whole."""
    plant(tmp_path, test_lists=LISTS, laid__sub__b_txt="", laid2__a_txt="", part__sub__c_txt="", scan__left__d_txt="",
          pattern__e_txt="")
    (tmp_path / "lays.txt").write_text(LAYS)
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--tree", "root", "lays.txt", "--",
                   *xdist, "test_lists.py")
    told = {line.rpartition("::")[2] for line in ran.stderr.splitlines() if line.startswith("listed_folders: ")}
    assert told == {"test_lists_a_folder_named_like_a_laid_one)", "test_globs_a_folder_that_is_not_there)",
                    "test_walks_a_folder_laid_in_part)", "test_walks_what_a_scan_leaves_out)",
                    "test_walks_where_a_pattern_lays_files)"}, ran.stderr
    assert (ran.returncode, (tmp_path / "out").exists()) == (1, False)


def script_target(env, tmp_path, script, *args):
    """script_case.py's one case over the planted script, through run_test.py from the root as a script target."""
    root = tmp_path / "root"
    (root / "buck2" / "python").mkdir(parents=True, exist_ok=True)
    shutil.copy(PYDIR / "script_case.py", root / "buck2" / "python" / "script_case.py")
    return run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--env",
                    "OSSV_SCRIPT=%s" % script, "OSSV_SCRIPT_ARGS=%s" % json.dumps(list(args)), "--",
                    "buck2/python/script_case.py")


SCRIPT_PASSED = "pass\nbuck2/python/script_case.py::ScriptCase::test_runs_as_its_own_script\tpassed\n"


def test_the_script_case_passes_a_script_that_exits_0_with_its_arguments(env, tmp_path):
    plant(tmp_path, tools__s__check="""
        import sys

        sys.exit(0 if sys.argv[1:] == ["--mode", "a b"] else 3)
        """)
    passed(script_target(env, tmp_path, "tools/s/check.py", "--mode", "a b"))
    assert (tmp_path / "out").read_text() == SCRIPT_PASSED


@pytest.mark.parametrize("ending, status", [("sys.exit(1)", 1), ("sys.exit(2)", 2),
                                            ("os.kill(os.getpid(), signal.SIGKILL)", -signal.SIGKILL)],
                         ids=["exit 1", "exit 2", "a signal"])
def test_the_script_case_fails_a_script_that_exits_nonzero_or_by_a_signal_naming_the_status(env, tmp_path, ending,
                                                                                            status):
    plant(tmp_path, tools__s__check="""
        import os
        import signal
        import sys

        print("the planted script's own words", flush=True)
        %s
        """ % ending)
    ran = script_target(env, tmp_path, "tools/s/check.py")
    assert ran.returncode == 1, ran.stdout + ran.stderr
    assert "tools/s/check.py exited with status %d:" % status in ran.stdout, ran.stdout
    assert "the planted script's own words" in ran.stdout
    assert not (tmp_path / "out").exists()


UNITTEST_FILE = """
    import unittest


    def test_x(w):
        pass


    class T(unittest.TestCase):
        def test_y(self):
            pass
    """


def run_beside(env, tmp_path, *args, body):
    """An action of the unittest file test_unit.py of body beside a script that passes, with args for run_test.py."""
    root = plant(tmp_path, test_unit=body, tools__s__check="import sys\n\nsys.exit(0)\n")
    (root / "buck2" / "python").mkdir(parents=True, exist_ok=True)
    shutil.copy(PYDIR / "script_case.py", root / "buck2" / "python" / "script_case.py")
    return run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--env",
                    "OSSV_SCRIPT=tools/s/check.py", "OSSV_SCRIPT_ARGS=[]", *args, "--", *UNITTEST_OPTIONS,
                    "buck2/python/script_case.py", "test_unit.py")


@pytest.mark.parametrize("args, body, says", [
    ((), "VALUE = 1\n", ""),
    (("--without", "test_unit.py::T"), UNITTEST_FILE,
     "select_cases: this run keeps none of the 1 cases of "),
    (("--part", "-", "c"), UNITTEST_FILE, "select_cases: this run keeps none of the 1 cases of ")],
    ids=["a file of no test", "each case left out", "a part of no case"])
def test_a_script_case_that_passes_hides_no_file_whose_cases_do_not_run(env, tmp_path, args, body, says):
    ran = run_beside(env, tmp_path, *args, body=body)
    assert ran.returncode == 1 and "the session collected no test of its file" in ran.stdout, ran.stdout + ran.stderr
    assert says in ran.stdout and ("select_cases:" in ran.stdout) == bool(says), ran.stdout
    assert not (tmp_path / "out").exists()


SLEEPS = """
    import os
    import subprocess
    import time

    import pytest


    @pytest.mark.xdist_group("alone")
    def test_sleeps():
        child = subprocess.Popen(["sleep", "300"])
        with open(os.environ["PIDS"], "w") as f:
            f.write("%d %d" % (os.getpid(), child.pid))
        time.sleep(300)
    """


def ended(pid):
    """Whether the process pid has ended, a zombie that no parent has reaped yet included."""
    try:
        with open("/proc/%d/stat" % pid) as f:
            return f.read().rsplit(")", 1)[1].split()[0] == "Z"
    except (FileNotFoundError, ProcessLookupError):
        return True


@pytest.mark.parametrize("xdist", [[], ["-n", "2", "--dist", "loadgroup"]], ids=["plain", "xdist"])
def test_the_timeout_ends_the_test_and_its_child_names_what_ran_and_writes_nothing(env, tmp_path, xdist):
    plant(tmp_path, test_sleeps=SLEEPS + "\n\n    def test_passes():\n        pass\n")
    pids = tmp_path / "pids"
    started = time.monotonic()
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--timeout", "20",
                   "--env", "PIDS=%s" % pids, "--", *xdist, "test_sleeps.py")
    assert time.monotonic() - started < 60
    assert ran.returncode == 1 and re.search(
        r"^run_test\.py: test_sleeps\.py timed out after 20 s; its process group was ended\.\n"
        r"  test_sleeps\.py::test_sleeps had run for (1?[0-9]|20) s\nA case ", ran.stderr, re.M), ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()
    deadline = time.monotonic() + 10
    for pid in map(int, pids.read_text().split()):
        while not ended(pid) and time.monotonic() < deadline:
            time.sleep(0.1)
        assert ended(pid), pid


def git(repo, *argv, input=None):
    return subprocess.run(["git", "-C", str(repo), *argv], input=input, check=True, capture_output=True,
                          env=GIT_ENV).stdout


def committed(repo, files):
    """A repository at repo with one commit of files, and that commit's id."""
    repo.mkdir(parents=True)
    git(repo, "init", "-q")
    for name, text in files.items():
        (repo / name).write_text(text)
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "planted")
    return git(repo, "rev-parse", "HEAD").decode().strip()


def held(repo, commit):
    """Each object of commit's tree, by id: its type and content."""
    ids = [line.split()[0] for line in git(repo, "rev-list", "--objects", commit).decode().splitlines()]
    out = git(repo, "cat-file", "--batch", input="".join(i + "\n" for i in sorted(ids)).encode())
    objects, at = {}, 0
    while at < len(out):
        end = out.index(b"\n", at)
        oid, kind, size = out[at:end].decode().split(" ")
        objects[oid] = (kind, out[end + 1:end + 1 + int(size)])
        at = end + 1 + int(size) + 1
    return objects


def archive(path, objects):
    """The archive of objects at path, and its SHA-256."""
    data = b"".join(b"%s %s %d\n" % (oid.encode(), kind.encode(), len(content)) + content
                    for oid, (kind, content) in sorted(objects.items()))
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


LAID = """
    import os
    import subprocess


    def git(*argv):
        return subprocess.run(["git", "--git-dir", os.environ["LAID"], *argv], capture_output=True, text=True,
                              check=True).stdout.strip()


    def test_head_and_the_tag_answer():
        assert git("log", "-1", "--format=%H", "HEAD") == os.environ["COMMIT"]
        assert git("rev-parse", "v1") == os.environ["COMMIT"]
    """


def test_an_archive_of_the_run_is_laid_with_its_refs_before_the_test(env, tmp_path):
    commit = committed(tmp_path / "repo", {"a.txt": "one\n"})
    archive(tmp_path / "history.bin", held(tmp_path / "repo", commit))
    (tmp_path / "refs.txt").write_text("refs/tags/v1 %s\nHEAD %s\n" % (commit, commit))
    plant(tmp_path, test_laid=LAID)
    passed(run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out",
                    "--objects", "-", "history.bin", "laid", "--refs", "refs.txt",
                    "--env", "LAID=%s" % (tmp_path / "laid"), "COMMIT=%s" % commit, "--", "test_laid.py"))


MARKS = """
    import os


    def test_marks():
        open(os.environ["MARK"], "w").close()
    """


def test_an_archive_with_a_blob_of_another_tree_fails_naming_it_before_the_test(env, tmp_path):
    commit = committed(tmp_path / "repo", {"a.txt": "one\n"})
    other = committed(tmp_path / "other", {"a.txt": "another tree\n"})
    objects = held(tmp_path / "repo", commit)
    blob = git(tmp_path / "repo", "rev-parse", commit + ":a.txt").decode().strip()
    objects[blob] = held(tmp_path / "other", other)[git(tmp_path / "other", "rev-parse", other + ":a.txt")
                                                    .decode().strip()]
    sha256 = archive(tmp_path / "set.bin", objects)
    plant(tmp_path, test_marks=MARKS)
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--objects", sha256, "set.bin",
                   "outside", "--env", "MARK=%s" % (tmp_path / "mark"), "--", "test_marks.py")
    assert ran.returncode == 1 and blob in ran.stdout + ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists() and not (tmp_path / "mark").exists()
    assert not (tmp_path / "outside" / "commits.tsv").exists()


INPUTS = """
    import os


    def test_dump():
        with open("run-inputs/base_oft/tools/check.py") as check, open("run-inputs/tree_modes") as modes, \\
                open(os.environ["DUMP"], "w") as f:
            f.write(check.read() + modes.read())
    """


def test_an_archive_input_and_a_file_input_lie_where_the_case_reads_them(env, tmp_path):
    plant(tmp_path, test_inputs=INPUTS)
    tar_of(tmp_path / "base.tar", {"tools/check.py": (0o644, b"the base's\n")})
    (tmp_path / "modes").write_text("100755 a/x.txt\n")
    dump = tmp_path / "dump"
    passed(run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--env", "DUMP=%s" % dump,
                    "--run-input", "base", "base.tar", "root/run-inputs/base_oft",
                    "--run-input", "modes", "modes", "root/run-inputs/tree_modes", "--", "test_inputs.py"))
    assert dump.read_text() == "the base's\n100755 a/x.txt\n"


ENDS_THE_RUN = """
    import pytest


    def test_1():
        %s


    def test_2():
        %s


    def test_3():
        assert False
    """


@pytest.mark.parametrize("cases", [("pytest.exit('no', returncode=0)", "pass"), ("pass", "pytest.exit('no', 0)")],
                         ids=["the first case", "a later case"])
def test_a_case_that_ends_the_run_with_status_0_fails_the_action(env, tmp_path, cases):
    plant(tmp_path, test_ends=ENDS_THE_RUN % cases)
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--", "test_ends.py")
    assert ran.returncode == 1 and "a case ended the run with status 0" in ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()


@pytest.mark.parametrize("hook", [
    "def pytest_sessionfinish(session):\n    session.exitstatus = 0\n",
    "import pytest\n\n\ndef pytest_sessionfinish():\n    pytest.exit('no', returncode=0)\n",
    "import pytest\n\n\ndef pytest_terminal_summary():\n    pytest.exit('no', returncode=0)\n"],
    ids=["its exit status", "an end as the session ends", "an end in the summary"])
def test_a_conftest_that_ends_a_red_run_with_status_0_fails_the_action(env, tmp_path, hook):
    plant(tmp_path, conftest=hook, test_red="def test_1():\n    assert False\n")
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--", "test_red.py")
    assert ran.returncode == 1 and "test_red.py::test_1 failed" in ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()


@pytest.mark.parametrize("workers", [(), ("-n", "2")], ids=["one process", "two workers"])
@pytest.mark.parametrize("files, said", [
    ({"test_red": "import no_such_module\n\n\ndef test_1():\n    pass\n"}, "test_red.py failed"),
    ({"test_red": "def helper():\n    pass\n"}, "no case ran or skipped"),
    ({"test_red": "def test_1():\n    pass\n", "broken": "def pytest_runtest_logreport():\n    raise ValueError\n"},
     "where pytest gave it 3")], ids=["a file that fails to load", "no case", "an internal error"])
def test_a_conftest_s_status_0_does_not_pass_a_run_that_pytest_failed(env, tmp_path, workers, files, said):
    hook = "def pytest_sessionfinish(session):\n    session.exitstatus = 0\n\n\n"
    plant(tmp_path, conftest=hook + files.get("broken", ""), test_red=files["test_red"])
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--", *workers, "test_red.py")
    assert ran.returncode == 1 and said in ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()


def test_a_conftest_by_which_pytest_only_collects_fails_the_action(env, tmp_path):
    plant(tmp_path, conftest="def pytest_configure(config):\n    config.option.collectonly = True\n",
          test_red="def test_1():\n    assert False\n")
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--", "test_red.py")
    assert ran.returncode == 1 and "no case ran or skipped" in ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()


def tar_of(path, members):
    """A tar archive at path of members {name: (mode, bytes), or a link's target}, with time 0 and owner 0, as
    run_inputs.py writes one."""
    import io
    import tarfile
    with tarfile.open(path, "w", format=tarfile.PAX_FORMAT) as t:
        for name, member in sorted(members.items()):
            info = tarfile.TarInfo(name)
            if isinstance(member, str):
                info.type, info.linkname, member = tarfile.SYMTYPE, member, (0o777, b"")
            info.mode, info.size, info.mtime = member[0], len(member[1]), 0
            t.addfile(info, io.BytesIO(member[1]))


@pytest.mark.parametrize("name, member", [("../escaped", (0o644, b"x\n")),
                                          ("tools/check.py", "../../../test_marks.py")], ids=["a file", "a link"])
def test_an_archive_member_outside_its_folder_fails_before_the_test(env, tmp_path, name, member):
    plant(tmp_path, test_marks=MARKS)
    tar_of(tmp_path / "base.tar", {name: member})
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--env",
                   "MARK=%s" % (tmp_path / "mark"), "--run-input", "tree", "base.tar", "root/run-inputs/tree_oft", "--",
                   "test_marks.py")
    assert ran.returncode == 1 and name in ran.stdout + ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists() and not (tmp_path / "mark").exists()
    assert not (tmp_path / "root" / "escaped").exists()


WORK_TREE = """
    import os
    import subprocess


    def git(*argv):
        return subprocess.run(["git", *argv], capture_output=True, text=True, check=True).stdout.strip()


    def test_the_work_tree_reads_the_history():
        here = os.path.dirname(os.path.abspath(__file__))
        assert git("-C", os.path.join(here, "sub"), "log", "--format=%H", "--", "f.txt") == os.environ["COMMITS"]
        assert git("-C", here, "rev-parse", "--is-bare-repository") == "false"
        assert git("-C", here, "ls-files") == os.environ["FILES"]
    """


def two_commits(tmp_path):
    """A planted repository of two commits that change sub/f.txt, their objects, and the commits, newest first."""
    repo = tmp_path / "repo"
    repo.mkdir()
    git(repo, "init", "-q")
    (repo / "sub").mkdir()
    commits = []
    for text in ("one\n", "two\n"):
        (repo / "sub" / "f.txt").write_text(text)
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", text)
        commits.insert(0, git(repo, "rev-parse", "HEAD").decode().strip())
    return repo, commits


ANCHOR_MODULE = """
    import os


    class RemakeTheAnchor(Exception):
        pass


    def tree_rows(root):
        return sorted(os.listdir(root))


    def stop_if_uncovered(dest, record, rows):
        with open(record) as f:
            if f.read() == "stop\\n":
                raise RemakeTheAnchor("remake the anchor: %s has history before the anchor" % rows[0])
    """


def test_a_work_tree_whose_index_git_cannot_read_from_head_stops_the_run(env, tmp_path):
    """Its `git ls-files` would answer nothing, so that a test over its answer looked at no file and passed."""
    repo, commits = two_commits(tmp_path)
    archive(tmp_path / "anchor.bin", held(repo, commits[1]))
    archive(tmp_path / "run.bin", held(repo, commits[0]))
    (tmp_path / "refs.txt").write_text("refs/tags/v1 %s\n" % commits[0])
    (tmp_path / "record").write_text("covers\n")
    plant(tmp_path, test_tree="def test_1():\n    pass\n", history_inputs=ANCHOR_MODULE)
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--objects", "-", "run.bin",
                   "laid", "--refs", "refs.txt", "--anchor", "anchor.bin", "record", "root/history_inputs.py",
                   "--work-tree", "root", "--", "test_tree.py")
    assert ran.returncode == 1 and "read-tree HEAD: fatal: " in ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()


def test_an_object_that_the_anchor_and_the_run_part_give_differently_is_refused(env, tmp_path):
    repo, commits = two_commits(tmp_path)
    objects = held(repo, commits[0])
    archive(tmp_path / "run.bin", objects)
    blob = git(repo, "rev-parse", commits[0] + ":sub/f.txt").decode().strip()
    archive(tmp_path / "anchor.bin", {blob: ("blob", b"not two\n")})
    (tmp_path / "refs.txt").write_text("HEAD %s\n" % commits[0])
    (tmp_path / "record").write_text("covers\n")
    plant(tmp_path, test_tree=WORK_TREE, history_inputs=ANCHOR_MODULE)
    ran = run_test(env, tmp_path, "--cwd", "root", "--path", "root", "--out", "out", "--objects", "-", "run.bin",
                   "laid", "--refs", "refs.txt", "--anchor", "anchor.bin", "record", "root/history_inputs.py",
                   "--", "test_tree.py")
    assert ran.returncode == 1 and blob in ran.stdout + ran.stderr, ran.stdout + ran.stderr
    assert not (tmp_path / "out").exists()


# A set of the tree's files as the build service lays them: an executable, an empty file and a name past the 100 bytes
# of a ustar header.
SET = {"a/one.yaml": (0o644, b"name: one\n"), "a/b/empty.tsv": (0o644, b""), "a/run.sh": (0o755, b"#!/bin/sh\n"),
       "deep/%s/long.txt" % ("d" * 120): (0o644, b"a member past ustar's name\n")}

TREE_TEST = """
    def test_tree():
        pass
    """


def lay(root, files):
    """files, {path: (mode, bytes)}, under root without their owner's write bit, as the build service lays them."""
    for rel, (mode, data) in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        path.chmod(mode & 0o555)


def pack(tmp_path, root, paths, name):
    """pack.py's archive of paths under root at tmp_path/name, with run_inputs.py as its archiver."""
    listed = tmp_path / (name + ".paths")
    listed.write_text("".join(p + "\n" for p in paths))
    made = subprocess.run([sys.executable, "-I", "-B", str(PACK), "--archiver", str(ARCHIVER), "--root", str(root),
                           "--list", str(listed), "--out", str(tmp_path / name)], capture_output=True, text=True)
    assert made.returncode == 0, made.stderr
    return tmp_path / name


def tree_state(root):
    """({path: (mode, bytes)} of each file under root, each folder under it)."""
    files, folders = {}, set()
    for folder, names, leaves in os.walk(root):
        folders.update(os.path.relpath(os.path.join(folder, n), root) for n in names)
        for leaf in leaves:
            path = os.path.join(folder, leaf)
            with open(path, "rb") as f:
                files[os.path.relpath(path, root)] = (stat.S_IMODE(os.lstat(path).st_mode), f.read())
    return files, folders


def laid_tree(env, start, files, packs=()):
    """The state of start/root after run_test.py over it, files laid and packs given, at the end of a test that
    passes."""
    root = plant(start, test_tree=TREE_TEST)
    lay(root, files)
    passed(run_test(env, start, "--cwd", "root", "--path", "root", "--out", "out", "--tree", "root", os.devnull,
                    *(["--pack", *map(str, packs)] if packs else []), "--", "test_tree.py"))
    return tree_state(root)


@pytest.mark.skipif(not ARCHIVER.exists(), reason=CUT_SKIP_REASONS[0])
def test_a_pack_unpacks_to_the_tree_that_laying_its_files_gives_and_a_pack_short_of_one_file_or_mode_does_not(env,
                                                                                                               tmp_path):
    source = tmp_path / "source"
    lay(source, SET)
    laid = laid_tree(env, tmp_path / "laid", SET)
    assert {p: m for p, (m, _) in laid[0].items() if p in SET} == {p: m | 0o200 for p, (m, _) in SET.items()}
    whole = pack(tmp_path, source, sorted(SET), "whole.tar")
    assert laid_tree(env, tmp_path / "packed", {}, [whole]) == laid
    assert all((tmp_path / "packed" / "root" / p).stat().st_mtime >= whole.stat().st_mtime for p in SET)
    missing = sorted(SET)[0]
    short = laid_tree(env, tmp_path / "short", {}, [pack(tmp_path, source, sorted(SET)[1:], "short.tar")])
    assert short != laid and short[0] == {p: v for p, v in laid[0].items() if p != missing}
    (source / "a" / "run.sh").chmod(0o444)
    moded = laid_tree(env, tmp_path / "moded", {}, [pack(tmp_path, source, sorted(SET), "moded.tar")])
    assert [p for p in laid[0] if moded[0][p] != laid[0][p]] == ["a/run.sh"]
    assert moded[0]["a/run.sh"] == (0o644, b"#!/bin/sh\n")


@pytest.mark.skipif(not ARCHIVER.exists(), reason=CUT_SKIP_REASONS[0])
def test_a_file_that_the_tree_or_an_earlier_pack_holds_is_kept_so_a_facts_stand_in_never_replaces_a_real_file(
        env, tmp_path):
    real, stand_ins = tmp_path / "real", tmp_path / "stand-ins"
    lay(real, {"q/dune": (0o644, b"(dirs)\n")})
    lay(stand_ins, {"p/Proof.v": (0o644, b""), "q/dune": (0o644, b""), "r/Proof.v": (0o644, b"")})
    packs = [pack(tmp_path, real, ["q/dune"], "pattern.tar"),
             pack(tmp_path, stand_ins, ["p/Proof.v", "q/dune", "r/Proof.v"], "facts.tar")]
    files, _ = laid_tree(env, tmp_path / "run", {"p/Proof.v": (0o644, b"Qed.\n")}, packs)
    assert {p: files[p] for p in ("p/Proof.v", "q/dune", "r/Proof.v")} == {
        "p/Proof.v": (0o644, b"Qed.\n"), "q/dune": (0o644, b"(dirs)\n"), "r/Proof.v": (0o644, b"")}


def test_a_pack_without_a_tree_is_a_usage_error_and_one_that_tar_cannot_unpack_fails_before_the_test(env, tmp_path):
    plant(tmp_path, test_marks=MARKS)
    (tmp_path / "broken.tar").write_bytes(b"no archive\n")
    args = ("--cwd", "root", "--path", "root", "--out", "out", "--env", "MARK=%s" % (tmp_path / "mark"))
    ran = run_test(env, tmp_path, *args, "--pack", "broken.tar", "--", "test_marks.py")
    assert ran.returncode == 2 and "--pack goes with --tree" in ran.stderr, ran.stderr
    ran = run_test(env, tmp_path, *args, "--tree", "root", os.devnull, "--pack", "broken.tar", "--", "test_marks.py")
    assert ran.returncode == 1 and "--pack %s: tar exits" % (tmp_path / "broken.tar") in ran.stderr, ran.stderr
    assert not (tmp_path / "out").exists() and not (tmp_path / "mark").exists()
