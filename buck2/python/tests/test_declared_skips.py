"""Tests of buck2/python/declared_skips.py, the plugin that fails a skip whose reason its test file does not declare,
over test files that pytester plants, each run in a pytest process of its own, plainly and under pytest-xdist, whose
controller collects no test and does not take a worker's exit status."""

import re
import textwrap
from pathlib import Path

import pytest

PLUGINS = Path(__file__).resolve().parent.parent
OTHER = "a reason that the planted skip does not give"

# Each skip that pytest reports: the planted file's tests with REASON in place of the reason, the node that the
# failure names and the reason that pytest reports. pytest's unittest plugin gives an expectedFailure the empty reason.
CASES = {
    "pytest.skip": ("""
        def test_one():
            pytest.skip(REASON)
        """, "test_case.py::test_one", "no planted tool here"),
    "skipTest in a TestCase": ("""
        class T(unittest.TestCase):
            def test_one(self):
                self.skipTest(REASON)
        """, "test_case.py::T::test_one", "no planted service here"),
    "SkipTest in setUpClass": ("""
        class T(unittest.TestCase):
            @classmethod
            def setUpClass(cls):
                raise unittest.SkipTest(REASON)

            def test_one(self):
                pass
        """, "test_case.py::T::test_one", "no planted class fixture here"),
    "SkipTest in setUpModule": ("""
        def setUpModule():
            raise unittest.SkipTest(REASON)


        class T(unittest.TestCase):
            def test_one(self):
                pass
        """, "test_case.py::T::test_one", "no planted module fixture here"),
    "module-level skip": ("""
        pytest.skip(REASON, allow_module_level=True)


        def test_one():
            pass
        """, "test_case.py", "no planted tree here"),
    "module-level unittest.SkipTest": ("""
        raise unittest.SkipTest(REASON)
        """, "test_case.py", "no planted module here"),
    "skipped unittest subtest": ("""
        class T(unittest.TestCase):
            def test_one(self):
                with self.subTest("one"):
                    self.skipTest(REASON)
        """, "test_case.py::T::test_one", "no planted subtest input here"),
    "skipped pytest subtest": ("""
        def test_one(subtests):
            with subtests.test("one"):
                pytest.skip(REASON)
        """, "test_case.py::test_one", "no planted subtest input here"),
    "skip mark": ("""
        @pytest.mark.skip(reason=REASON)
        def test_one():
            pass
        """, "test_case.py::test_one", "marked as not here"),
    "unittest.skip on a class": ("""
        @unittest.skip(REASON)
        class T(unittest.TestCase):
            def test_one(self):
                pass
        """, "test_case.py::T::test_one", "the whole class is not here"),
    "xfail mark": ("""
        @pytest.mark.xfail(reason=REASON)
        def test_one():
            assert False
        """, "test_case.py::test_one", "fails until the planted fix"),
    "xfail mark on a test that passes": ("""
        @pytest.mark.xfail(reason=REASON)
        def test_one():
            pass
        """, "test_case.py::test_one", "fails until the planted fix"),
    "expectedFailure": ("""
        class T(unittest.TestCase):
            @unittest.expectedFailure
            def test_one(self):
                self.fail("expected")
        """, "test_case.py::T::test_one", ""),
    "importorskip": ("""
        pytest.importorskip("ossv_no_such_module")


        def test_one():
            pass
        """, "test_case.py", "could not import 'ossv_no_such_module': No module named 'ossv_no_such_module'"),
}


@pytest.fixture(params=[(), ("-n", "2")], ids=["plain", "xdist"])
def run(request, pytester, monkeypatch):
    monkeypatch.setenv("PYTHONPATH", str(PLUGINS))

    def go(*args, plugin="declared_skips"):
        return pytester.runpytest_subprocess("-p", "no:cacheprovider", "-p", plugin, "-rA", *request.param, *args)
    return go


def plant(pytester, body, reasons=None, cut=None, reason=None, no_action=None, container=None):
    """test_case.py: body, with the word REASON replaced by reason, under its declarations."""
    head = "import unittest\n\nimport pytest\n\n"
    for name, given in (("SKIP_REASONS", reasons), ("CUT_SKIP_REASONS", cut), ("NO_ACTION_SKIP_REASONS", no_action),
                        ("TEST_CONTAINER_CASES", container)):
        if given is not None:
            head += "%s = %r\n" % (name, tuple(given))
    body = dedented(body)
    if reason is not None:
        body = re.sub(r"\bREASON\b", lambda _: repr(reason), body)
    pytester.makepyfile(test_case=head + "\n\n" + body)


def dedented(text):
    return textwrap.dedent(text).lstrip("\n")


def assert_names(result, node, reason):
    """One line of the run's output names the node and the reason."""
    out = result.stdout.str()
    assert result.ret != 0, out
    assert any(node in line and repr(reason) in line for line in result.outlines), out


def near(reason):
    """Reasons that begin as reason does: its text less the last word, and with a word more."""
    return tuple(r for r in (reason.rpartition(" ")[0], reason + " either") if r != reason)


@pytest.mark.parametrize("case", CASES)
def test_a_declared_reason_passes(run, pytester, case):
    body, _, reason = CASES[case]
    plant(pytester, body, reasons=(OTHER, reason), reason=reason, no_action=near(reason))
    result = run()
    assert result.ret == 0, result.stdout.str()


@pytest.mark.parametrize("case", CASES)
def test_an_undeclared_reason_fails_naming_the_node_and_the_reason(run, pytester, case):
    body, node, reason = CASES[case]
    plant(pytester, body, reasons=(OTHER, *near(reason)), cut=near(reason), reason=reason)
    assert_names(run(), node, reason)


def test_a_file_with_no_test_fails(run, pytester):
    plant(pytester, "VALUE = 1\n", reasons=(OTHER,))
    result = run()
    assert result.ret == pytest.ExitCode.TESTS_FAILED, result.stdout.str()
    result.stdout.fnmatch_lines(["*collected no test*"])


# Ways in which a case skips for a reason of the container job that container_cases.py's --check, which reads the file's
# syntax, does not see: each body, its case and the reason, one of the three.
UNSEEN = {
    "usefixtures": ("""
        @pytest.fixture
        def container():
            pytest.skip(REASON)


        @pytest.mark.usefixtures("container")
        def test_one():
            pass
        """, "test_one", "needs a container runtime, `ptrace` or a namespace, which no action has"),
    "setup_function": ("""
        def setup_function(function):
            pytest.skip(REASON)


        def test_one():
            pass
        """, "test_one", "needs root and cgroup v2, which no action has"),
    "the reason by its place in SKIP_REASONS": ("""
        class T(unittest.TestCase):
            def test_one(self):
                self.skipTest(SKIP_REASONS[0])
        """, "T::test_one",
        "needs a git checkout of the whole tree and same-filesystem hard links, which no action has"),
}


@pytest.mark.parametrize("way", UNSEEN)
def test_a_reason_of_the_container_job_passes_for_a_case_that_its_file_names_alone(run, pytester, way):
    body, case, reason = UNSEEN[way]
    plant(pytester, body, reasons=(reason, OTHER), reason=reason, container=(case + "_more", "test_other"))
    result = run()
    assert_names(result, "test_case.py::" + case, reason)
    result.stdout.fnmatch_lines(["*TEST_CONTAINER_CASES*"])
    plant(pytester, body, reasons=(reason, OTHER), reason=reason, container=(case,))
    result = run()
    assert result.ret == 0, result.stdout.str()


def test_a_whole_file_skipped_at_its_collection_for_a_reason_of_the_container_job_fails(run, pytester):
    body, _, _ = CASES["module-level skip"]
    reason = UNSEEN["usefixtures"][2]
    plant(pytester, body, reasons=(reason,), reason=reason, container=("test_one",))
    assert_names(run(), "test_case.py", reason)


def test_a_copy_without_the_check_of_the_reasons_passes_the_first_undeclared_case(run, pytester):
    source = (PLUGINS / "declared_skips.py").read_text()
    (pytester.path / "declared_skips_unchecked.py").write_text(source + "\n\ndef refusal(*args):\n    return None\n")
    body, node, reason = CASES["pytest.skip"]
    plant(pytester, body, reasons=(OTHER,), reason=reason)
    assert_names(run(), node, reason)
    unchecked = run(plugin="declared_skips_unchecked")
    assert unchecked.ret == 0, unchecked.stdout.str()
