"""The findings ledger judges the history supplied as its run input."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from oft import ledger
from oft.tests.helpers import REPO

READS_RUN_INPUTS = True
# oft.ledger's imports read both when they load.
TEST_DATA = ("/tools/oft/phrasebook.yaml", "/tools/oft/schemas/third-party-proofs.yaml")


def git(repo, *args, input=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
    return subprocess.run(["git", "-c", "maintenance.auto=false", "-c", "gc.auto=0", "-C", str(repo), *args],
                          input=input, capture_output=True, check=True, env=env).stdout


def original_ids(stream, marks):
    originals, mark, committing = {}, None, False
    pos = 0
    while pos < len(stream):
        end = stream.index(b"\n", pos)
        line, pos = stream[pos:end], end + 1
        if line.startswith(b"data "):
            pos += int(line[5:])
        elif line.startswith(b"commit "):
            committing, mark = True, None
        elif line in (b"blob", b"done") or line.startswith((b"reset ", b"tag ")):
            committing = False
        elif committing and line.startswith(b"mark "):
            mark = line[5:].decode()
        elif committing and line.startswith(b"original-oid "):
            originals[mark] = line[13:].decode()
    return {oid: originals[mark] for mark, oid in (row.split() for row in marks.splitlines()) if mark in originals}


def check(stream):
    header = re.match(rb"# ([0-9]+) commits\n", stream)
    if header is None:
        raise AssertionError("findings_commits is no list of commits")
    if int(header[1]) == 0:
        if stream != header[0]:
            raise AssertionError("findings_commits declares 0 commits but holds more bytes")
        print("0 findings")
        return []
    with tempfile.TemporaryDirectory(prefix="findings-ledger-") as raw:
        root = Path(raw)
        git(root, "init", "-q")
        git(root, "fast-import", "--quiet", "--export-marks=" + str(root / "marks"), input=stream)
        found = [str(f) for f in ledger.run(str(root), "refs/ossv/base", "refs/ossv/head")]
        ids = original_ids(stream, (root / "marks").read_text())
    ids.update({new[:10]: old[:10] for new, old in list(ids.items())})
    return [re.sub(r"\b[0-9a-f]{10,40}\b", lambda m: ids.get(m[0], m[0]), row) for row in found]


class Stream(unittest.TestCase):
    def test_a_list_of_no_commit_is_clean_and_bytes_of_another_form_are_refused(self):
        self.assertEqual(check(b"# 0 commits\n"), [])
        for stream in (b"", b"blob\n", b"# 0 commits\nblob\n"):
            with self.subTest(stream), self.assertRaisesRegex(AssertionError, "^findings_commits"):
                check(stream)


class Ledger(unittest.TestCase):
    def test_each_record_keeps_its_anchor(self):
        self.assertEqual(check((Path(REPO) / "run-inputs/findings_commits").read_bytes()), [])
