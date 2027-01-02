"""The facts action's program, unit_facts.py: what its writer writes against yamlio.dump."""
import importlib.util
import os
import sys
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
sys.path.insert(0, os.path.join(REPO, "tools"))

from oft import yamlio  # noqa: E402

FIXTURES = "tools/oft/tests/fixtures/tree/projects"
TEST_DATA = ("../unit_facts.py", "/tools/oft/tests/fixtures/tree/projects/json/fuzzer-parse_bjdata/harness.yaml",
             "/tools/oft/tests/fixtures/tree/projects/zlib/api-driver/harness.yaml",
             "/tools/oft/tests/fixtures/tree/projects/zlib/checksum_fuzzer/harness.yaml")
TEST_NAMED = ("/tools", "/tools/oft/tests/fixtures/tree/projects")
HARNESSES = [os.path.join(REPO, FIXTURES, unit, "harness.yaml")
             for unit in ("json/fuzzer-parse_bjdata", "zlib/api-driver", "zlib/checksum_fuzzer")]


def written(data):
    """data as unit_facts.py's writer writes it."""
    spec = importlib.util.spec_from_file_location("unit_facts", os.path.join(os.path.dirname(HERE), "unit_facts.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    with mock.patch.object(yamlio, "_Dumper", module.Dumper):
        return yamlio.dump(data)


class Writer(unittest.TestCase):
    def test_the_harness_files_of_three_units_are_written_as_yamlio_dump_writes_them(self):
        """Each harness.yaml as data, twice, since the facts can hold one value at two places, where a writer may put an
        alias; and its whole text, since no value in a harness.yaml is a text of several lines."""
        for path in HARNESSES:
            with self.subTest(harness=path), open(path, encoding="utf-8") as f:
                text = f.read()
                harness = yamlio.load(text)
                data = {"harness": harness, "again": harness, "text": text}
                self.assertEqual(written(data), yamlio.dump(data))

    def test_a_sign_beyond_u_ffff_is_written_as_an_escape_and_reads_back_as_the_same_text(self):
        data = {"text": "one line\nand \U0001F600\n"}
        self.assertIn("\\U0001F600", written(data))
        self.assertEqual(yamlio.load(written(data)), data)


if __name__ == "__main__":
    unittest.main()
