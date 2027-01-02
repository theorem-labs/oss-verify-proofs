"""The one pytest case of a script target's action: it runs the file that OSSV_SCRIPT names as its own script, with
the arguments of the JSON list OSSV_SCRIPT_ARGS, both relative to the root of the action's tree, from which run_test.py
starts it (its --cwd). The script's exit status is the verdict, so the action stays a pytest action under the skip
plugin. The case is a unittest class: pytest collects it under every row's options, even those that collect no plain
function or class."""

import json
import os
import subprocess
import sys
import unittest

import pytest


class ScriptCase(unittest.TestCase):
    def test_runs_as_its_own_script(self):
        script = os.environ["OSSV_SCRIPT"]
        run = subprocess.run([sys.executable, "-B", script, *json.loads(os.environ["OSSV_SCRIPT_ARGS"])],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        if run.returncode:
            pytest.fail("%s exited with status %d:\n%s" % (script, run.returncode, run.stdout), pytrace=False)
