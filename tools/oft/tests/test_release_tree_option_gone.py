"""`oft release-tree` takes no option for held archives (Dispatch issue OSSV-858, R5).

`--publish-archives-with-held <project>/<harness>` (internal #3293) made the cut list a held fuzz target in its
project's project.yaml, while a zlib fuzz target was held and its published -bin archive carried the fuzz target's
folder.  The hold ended with internal #3667, so the option and everything that read it are gone.  A merge
that brings the option back, for example a resolution of a conflict in tools/oft/__main__.py that takes an older side,
makes this test fail.  The test is in a file of its own so that a resolution that takes another change's side of
test_release_tree.py still runs it."""
import contextlib
import io
import tempfile
import unittest

from oft import __main__ as cli

OPTION = "--publish-archives-with-held"


class ReleaseTreeTakesNoHeldArchivesOption(unittest.TestCase):
    def test_the_parser_refuses_the_option_as_an_unrecognized_argument(self):
        """The command line parser refuses the option with its usage status, 2, and its message names the option as an
        argument it does not recognize.  --root is an empty directory, so that a parser that accepted the option would
        run the cut there and not in a checkout."""
        err = io.StringIO()
        with tempfile.TemporaryDirectory() as empty, contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as refused:
            cli.main(["--root", empty, "release-tree", OPTION, "p/h"])
        self.assertEqual(refused.exception.code, 2)
        self.assertIn("unrecognized arguments: " + OPTION, err.getvalue())


if __name__ == "__main__":
    unittest.main()
