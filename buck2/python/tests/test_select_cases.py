"""Tests of buck2/python/select_cases.py over test files that pytester plants, each run in a pytest process of its
own, plainly and under pytest-xdist, whose workers each collect for themselves: the items that --ossv-part,
--ossv-only and --ossv-without keep, an inherited one placed by its own id."""

import sys
from pathlib import Path

import pytest

PLUGINS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PLUGINS))
from case_key import case_key  # noqa: E402

IMAGE = """
import unittest


class Image(unittest.TestCase):
    def test_a(self):
        pass

    def test_b(self):
        pass


class ImageTwo(unittest.TestCase):
    def test_c(self):
        pass


class Inherited(Image):
    pass


class Other(unittest.TestCase):
    def test_d(self):
        pass


def test_e():
    pass
"""
LATER = IMAGE.replace("    def test_b(self):", "    def test_later(self):\n        pass\n\n    def test_b(self):")
PARAMS = """
import pytest


def test_first():
    pass


@pytest.mark.parametrize("k", ["K1", "K2"])
def test_known(k):
    pass


@pytest.mark.parametrize("s", ["s1", "s2", "s3"])
def test_step(s):
    pass
"""


@pytest.fixture(params=[(), ("-n", "2")], ids=["plain", "xdist"])
def run(request, pytester, monkeypatch):
    """The result of a run with the arguments, under the two plugins that decide the exit status of a run of no test."""
    monkeypatch.setenv("PYTHONPATH", str(PLUGINS))

    def go(*args):
        return pytester.runpytest_subprocess("-p", "no:cacheprovider", "-p", "declared_skips", "-p", "select_cases",
                                             "-rA", *request.param, *args)
    return go


@pytest.fixture
def ran(run):
    """The node ids that a run with the arguments passes, sorted."""
    def go(*args):
        result = run(*args)
        assert result.ret == 0, result.stdout.str()
        return sorted(line.split()[1] for line in result.outlines if line.startswith("PASSED "))
    return go


@pytest.mark.parametrize("text", [IMAGE, LATER], ids=["planted", "a test added later"])
def test_the_image_class_and_the_other_parts_run_each_test_once(ran, pytester, text):
    pytester.makepyfile(test_img=text)
    later = ["test_img.py::Image::test_later"] if text is LATER else []
    inherited_later = ["test_img.py::Inherited::test_later"] if text is LATER else []
    assert ran("--ossv-only", "test_img.py::Image", "test_img.py") == sorted(
        ["test_img.py::Image::test_a", "test_img.py::Image::test_b", *later])
    assert ran("--ossv-without", "test_img.py::Image", "--ossv-part", "-", "test_img.py::P", "test_img.py") == sorted(
        ["test_img.py::ImageTwo::test_c", "test_img.py::Inherited::test_a", "test_img.py::Inherited::test_b",
         "test_img.py::Other::test_d", *inherited_later])
    assert ran("--ossv-without", "test_img.py::Image", "--ossv-part", "test_img.py::P", "-", "test_img.py") == [
        "test_img.py::test_e"]


def test_parts_bounded_by_case_keys_run_each_parametrized_case_once(ran, pytester):
    pytester.makepyfile(test_params=PARAMS)
    ids = (["test_params.py::test_first"] + ["test_params.py::test_known[%s]" % k for k in ("K1", "K2")]
           + ["test_params.py::test_step[%s]" % s for s in ("s1", "s2", "s3")])
    keys = sorted(map(case_key, ids))
    # the third part's bounds are both hashed ids of test_step, as gen.py names a cut inside one function
    bounds = ["-", keys[2], keys[3], keys[4], "-"]
    seen = []
    for lo, hi in zip(bounds, bounds[1:]):
        want = sorted(i for i in ids if (lo == "-" or case_key(i) >= lo) and (hi == "-" or case_key(i) < hi))
        assert want
        assert ran("--ossv-part", lo, hi, "test_params.py") == want
        seen += want
    assert sorted(seen) == sorted(ids)
