"""The parts of a lint of the whole tree, and their groups of projects: one source for the two jobs of pr.yml that lint
the whole tree in parts (Dispatch issue OSSV-1029).  whole_tree_lint runs test_lint.Clean.test_this_repository_is_clean
on the part its leg names (test_lint.lint_part, which imports this module); the lint job, in a pull request or a merge
queue group whose lint reads every file, runs `oft lint` on the part its leg names (.github/scripts/pr/lint.sh, which
runs the base's copy of this file by its path:
`PYTHONPATH=base/tools python base/tools/oft/tests/lint_part.py ROOT K/N`).

The parts: CROSS, lint's cross-project mode (`oft lint --cross-project`, lint.run(cross=True)), and K/N (project_part),
the per-project mode over group K (from 0) of N of the tree's subjects (project_groups).  CROSS and 0/N to N-1/N lint
the tree between them, each finding once (test_lint.Clean.test_the_parts_find_what_the_whole_run_finds, and
test_lint.LintJobParts, which runs them through oft's command line with the lint job's flags).

Run by its path, `lint_part.py ROOT K/N` writes the projects of that group, each followed by a NUL byte (nothing for an
empty group), to standard output, and exits 0; a PART that is no K/N, or any other count of arguments, is refused with
one line on standard error and exit 2.  PYTHONPATH selects the run's oft, the base's or the head's. The script removes
its own folder from sys.path and writes no bytecode, so a run leaves the tools' checkout as it is.

It lives under tests/, as parallel.py and outcome_record.py do, so that it is in no part's key: keys.NOT_THE_CHECKER
leaves out oft/tests/ whole, where a new file of oft/ci/ would be the checker and re-key every unit (rule D11).  And the
gates' proof split hashes no file under tests/ (oft_files reads the package directory's own files alone)."""
import collections
import re
import sys

if __name__ == "__main__":
    sys.dont_write_bytecode = True
    if not sys.flags.safe_path:   # under -P, Python put no folder of the script first (as outcome_record.py reads it)
        sys.path.pop(0)

from oft import lint  # noqa: E402

# the cross-project part, and the form of a project part: K/N, group K (from 0) of N, in ASCII digits with no sign,
# space or leading zero
CROSS = "cross"
PROJECT_PART = re.compile(r"(0|[1-9][0-9]*)/([1-9][0-9]*)")


def project_part(part):
    """(K, N) of the project part "K/N" (PROJECT_PART), group K of N.  Refused (a ValueError) for any other text and
    for a K that is not below N."""
    m = PROJECT_PART.fullmatch(part)
    if m is None or int(m.group(1)) >= int(m.group(2)):
        raise ValueError("%r is no part of the whole-tree lint: %s, or K/N with 0 <= K < N" % (part, CROSS))
    return int(m.group(1)), int(m.group(2))


def project_groups(root, n):
    """The subjects of the tree at root (the projects lint.project_of gives the files walk lists and those a sparse
    checkout leaves out, as lint.subjects reads them) in n groups, each subject in exactly one: by the count of its own
    files, the most first and by name on a tie, each goes to the group that holds the fewest files so far, the first of
    them on a tie.  A group may be empty."""
    files = collections.Counter(map(lint.project_of, set(lint.walk(root)) | lint.left_out(root)))
    files.pop(None, None)   # the files of no project: the keys left are lint.subjects'
    groups, held = [[] for _ in range(n)], [0] * n
    for p in sorted(files, key=lambda p: (-files[p], p)):
        i = held.index(min(held))   # the first of the lightest, as parallel.deal takes a leg
        groups[i].append(p)
        held[i] += files[p]
    return groups


def main(argv):
    if len(argv) != 2:
        print("usage: lint_part.py ROOT K/N", file=sys.stderr)
        return 2
    root, part = argv
    try:
        k, n = project_part(part)
    except ValueError as e:
        print("lint_part.py: %s" % e, file=sys.stderr)
        return 2
    sys.stdout.buffer.write(b"".join(p.encode("utf-8") + b"\0" for p in project_groups(root, n)[k]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
