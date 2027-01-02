"""The trace that the unit check's driver writes from Buck2's flags outputs, read back by oft check's own reader."""
import importlib.util
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
sys.path.insert(0, os.path.join(REPO, "tools"))

from oft import check  # noqa: E402


def driver():
    spec = importlib.util.spec_from_file_location("unit_check", os.path.join(os.path.dirname(HERE), "unit_check.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Trace(unittest.TestCase):
    def test_traced_compiles_of_the_written_trace_are_the_planted_argvs(self):
        argvs = [
            ["-q", "-w", "-deprecated-native-compiler-option", "-native-compiler", "ondemand", "-boot", "-R",
             "tree/home/opam/.opam/4.14/lib/coq/theories", "Corelib", "-R", "src/X", "X",
             "proofs/p/h/plain_halts/Proof.v"],
            ["-type-in-type", "-Q", "a folder with spaces", "Y", "projects/p/h/proofs/lib/Ünï(code).v"],
            [],
        ]
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "trace.csexp")
            driver().write_trace(path, argvs)
            self.assertEqual(check.traced_compiles(path), argvs)


if __name__ == "__main__":
    unittest.main()
