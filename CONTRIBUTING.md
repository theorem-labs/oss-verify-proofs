# Contributing

Proofs go in `projects/<project>/<harness>/proofs/<statement>/` and
counterexamples in `projects/<project>/<harness>/counterexamples/<statement>/`
([docs/proving.md](docs/proving.md)); what a proof must meet to enter a
release, and how a maintainer checks it, is in
[docs/adding-a-proof.md](docs/adding-a-proof.md). An agent that adds a proof
follows [the adding-a-proof skill](.claude/skills/adding-a-proof/SKILL.md).
Its licence step holds for every proof: a file made from a proof library here
keeps the licence lines of its case (requirement 7 of docs/adding-a-proof.md).

A maintainer reviews the whole change. A defect that a user, an operator, a
later run, a release gate or a proof job would meet is a failure. Each
behaviour that it changes has a test that fails without the change. It breaks
no outcome of its issue, does nothing the issue rules out, and does no work
plainly outside the issue's goal. The pull request body is the author's
account of the change, not a contract: a body that is out of date or incomplete
is a note in the summary, never a failure. Name each failure with the file and
the line, and say what happens. Name every failure that you find in one
review, not only the first ones. Each comment, docstring or document line that
the change makes false is reported in the same review, as an edit and not as
a failure. A defect that a line the change touches had before the change is a
note in the summary, in the same review. A review that requests changes lists
all of its failures.

Run `./oft generate --skip-shared` and commit what it renders with your change,
since a new proof changes your fuzz target's page. Each release renders the
shared pages and the index, so your pull request carries none of them.
Before you open the pull request, run the lint of step 3 of
[docs/adding-a-proof.md](docs/adding-a-proof.md#steps), with the kind that CI
gives the pull request (step 3 says which kind); step 3 also says where the
check that counts runs. Lint's `provenance-path` rule runs in every kind of
run, a contributor's included: it refuses a provenance line of a proof file
(a line in its first 10 lines with `copied from`, `relocated from`,
`ported from` or `made from`, in any case, and a path as the next word, or a
line that holds
`by derive_y.py`) whose path the repository does not hold, except a line that
requirement 7 of docs/adding-a-proof.md exempts. In every lint whose kind is
not `contributor`, such as the lint job of a pull request that is not a
contributor's, the merge queue and a whole-tree lint (`./oft lint`), and not
in the lint job of a contributor's pull request, because the maintainer writes
the build record before the merge, lint's `sources` rule refuses a build
record with a `proofs:` block whose `proofs.sources` does not name each other
fuzz target whose proofs folder a proof file of its fuzz target names
(requirement 7 says when a file names one). In theorem-labs/oss-verify-proofs
no job of CI finds a missing name on a contributor's pull request, so the
maintainer who writes the record runs `./oft lint` over the whole tree before
the merge. Corrections to
a harness summary, a check or a reason are welcome as issues. Your own work is
under the MIT licence, with a DCO sign-off (`git commit -s`). A pull request
from outside may touch only a harness's `proofs/` and `counterexamples/`
folders (under `projects/<project>/<harness>/`), `docs/` and the rendered files
that follow from them. New projects are enrolled in
[theorem-labs/oss-verify](https://github.com/theorem-labs/oss-verify), not here.

## What `tools/oft/` takes

`tools/oft/` takes fixes and finished work, and no new command or new work.
Finished work is a pull request that was open before 2026-11-15 06:34Z. Any
later pull request into `tools/oft/` is new work, unless it is a fix, a pull
request on a `cicd/` branch that changes `tools/oft/migration-pin.yaml` and no
other file, or OSSV-771's pull request (#2900), which carries parts 1, 2, 4
and 8 of #2648 (open since 2026-11-13), or OSSV-768's change, which adds
zlib's statement kinds and its table of third-party proof files to
`tools/oft/` and `theories/`, or a change of OSSV-1393 that the stages of its
Buck2 build need in `tools/oft/`: the entries of `tools/oft/lint.py`'s
lint-only lists for the files of that build, the build files of test folders
under `tools/oft/tests/`, the declarations of their test files (the
module-level literals, such as `TEST_DATA` and `SKIP_REASONS`, that
`buck2/python/gen.py` reads), and each other change that a stage needs there,
such as the cut of marked blocks in `tools/oft/release_tree.py`. A new test
file under `tools/oft/tests/` declares what its tests read beyond its imports
and each reason that they skip for, and its folder's build file is written
again with `python3 -I buck2/python/gen.py` (`tools/oft/README.md`, "Tests").
A pull request that adds an internal value of the rule `private-data` or
`cluster-word` adds it to `tools/publish/lint-internal-values.tsv`, not to
`tools/oft/lint.py`, because the release cut copies `tools/oft/lint.py` to
public `main`.

A file that the release cut copies, anything under `tools/oft/` with its tests
and docstrings included, names no commit id of the internal repository's
history, its `main`'s included. No public ref reaches such a commit, so the
release checks `verify`, `commits` and `leak` each refuse its id.
Name the commit in the pull request body or in the issue instead.
