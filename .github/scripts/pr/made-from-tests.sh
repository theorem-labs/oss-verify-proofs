set -euo pipefail
if [ "$KIND" = contributor ]; then
  echo "KIND=contributor: the tests of dev/licence/ are code of this change, which this job does not run"
  exit 0
fi
if [ ! -f head/dev/licence/made_from.py ]; then
  echo "no dev/licence/made_from.py in this checkout: no tests of dev/licence/ to run"
  exit 0
fi
# as the records step: no code of the change runs while head/.git/config holds a git credential
rc=0
git -C head config --local --get-regexp '^http\..*\.extraheader$' > /dev/null || rc=$?
case "$rc" in
  1) ;;
  0) echo "::error::head/.git/config holds an http extraheader, a git credential: this job runs no code of the change while it is there"; exit 1 ;;
  *) echo "::error::git config cannot read head/.git/config (exit $rc), so this job runs no code of the change"; exit 1 ;;
esac
rc=0
# as the records step: the tests run with no command file of the runner in their environment, and their bytecode goes
# under the step's PYTHONPYCACHEPREFIX, out of the tree (pr.yml's workflow env says why)
out=$(cd head && env -u GITHUB_OUTPUT -u GITHUB_ENV -u GITHUB_PATH -u GITHUB_STATE -u GITHUB_STEP_SUMMARY \
  timeout 900 python3 -m unittest discover -s dev/licence -t dev/licence -v 2>&1) || rc=$?
# What the tests wrote, on stdout and stderr alike.  The runner reads no workflow command between these
# two lines, and the token is this block's alone.
if [ -n "$out" ]; then
  token=$(od -An -tx1 -N16 /dev/urandom | tr -d ' \n')
  echo "::stop-commands::$token"
  printf '%s\n' "$out"
  echo "::$token::"
fi
# Each failed test's id in the job's summary, with the command that runs it alone, read out of what unittest printed: the
# tests ran without the summary's path.  A failure with no id is named by its class or its file.  A run that was stopped
# printed no report of its failures: its lines of each test name those that failed and the one it was in, the last.
# A run that named nothing is named by its folder.  Nothing here changes the step's verdict.
summarise() {
  python3 -I - "$(git -C head ls-files -- dev/stream/docs/ci-jobs.md)" 3<<< "$out" <<'PY'
import os
import re
import sys

with open(3, encoding="utf-8", errors="replace") as f:
    printed = f.read()
failed = {}
reported = re.findall(r"^(?:={70}\n(?:FAIL|ERROR)|UNEXPECTED SUCCESS): (\w+) \(([\w.]+)\)", printed, re.M)
if not reported:
    # from each test's or subtest's id to the next: its docstring, what it wrote, and last its outcome if it ended; an
    # id ends in the test's name, or is of a class's or a module's fixture, and other words that a test writes do not
    tests = [t for t in re.finditer(r"^ *(\w+) \(([\w.]+)\)", printed, re.M)
             if t[2].endswith("." + t[1]) or re.fullmatch("(setUp|tearDown)(Class|Module)", t[1])]
    for test, end in zip(tests, [t.start() for t in tests[1:]] + [None]):
        said = printed[test.end():end].rstrip()
        bad = re.search(r"(FAIL|ERROR|unexpected success)\Z", said)
        good = re.search(r"(ok|expected failure|skipped .*)(\n+-{70}\nRan [\s\S]*)?\Z", said)
        if bad or end is None and not good:
            reported.append(test.groups())
for what, ident in reported:
    if ident.startswith("unittest.loader._FailedTest."):
        what, ident = "module", what
    module = what in ("module", "setUpModule", "tearDownModule")
    failed["dev/licence/%s.py" % ident if module else ident] = "PYTHONPATH=dev/licence python3 -m unittest " + ident
if not failed:
    failed["dev/licence"] = "python3 -m unittest discover -s dev/licence -t dev/licence"
job = os.environ.get("GITHUB_JOB", "?")
lines = ["### %d failed test%s in `%s`" % (len(failed), "" if len(failed) == 1 else "s", job), ""]
# GitHub drops a step's summary of more than 1 MiB
for name in list(failed)[:100]:
    lines += ["- `%s`" % name, "  `%s`" % failed[name]]
if len(failed) > 100:
    lines.append("- %d more, each named in the job's log" % (len(failed) - 100))
if sys.argv[1]:     # a released tree has no such file
    lines += ["", "What the job sets up first: `%s`, row `%s`." % (sys.argv[1], job)]
try:
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
except OSError as e:
    print("the job's summary could not be written: %s" % e)
PY
}
[ "$rc" = 0 ] || [ -z "${GITHUB_STEP_SUMMARY:-}" ] || summarise || true
case "$rc" in
  0) echo "the tests of dev/licence/ passed" ;;
  5) echo "::error::the tests of dev/licence/ exited 5: no test ran, so nothing is passed"; exit 1 ;;
  124) echo "::error::the tests of dev/licence/ did not finish within 900 s and were stopped, so nothing is passed"; exit 1 ;;
  *) echo "::error::the tests of dev/licence/ exited $rc: a test failed, or the tests did not finish"; exit 1 ;;
esac
