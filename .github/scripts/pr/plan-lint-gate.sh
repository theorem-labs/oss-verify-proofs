set -euo pipefail
# Only the base decides whether the new checkouts can be used, by the interface this script needs of its guard, named
# here. A release keeps these scripts but has no internal publish tools; it keeps today's inputs too. A present guard
# that fails, implements another interface or answers anything but true is never a successful full fallback.
guard=base/tools/publish/checkout_inputs.py
if [ -e "$guard" ]; then
  narrow=$(python3 "$guard" --narrowing checkout-inputs/1)
  [ "$narrow" = true ] || { echo "::error::$guard --narrowing checkout-inputs/1 answered '$narrow', not true"; exit 1; }
  echo "checkout_filter=blob:none" >> "$GITHUB_OUTPUT"
  for job in check controls made_from enroll_publish_tests; do
    # The K/N legs take the head's added reads too, so a change that adds a read of an enroll or publish test sees it
    # in its own run: the union of the base's set and the head's, which the base reads from head/'s commit without
    # running it, and to which no head adds a ! line.
    more=(); [ "$job" != enroll_publish_tests ] || more=(--head head)
    { echo "checkout_${job}<<CHECKOUT_INPUTS"
      python3 base/tools/publish/pr_checkout.py patterns "$job" "${more[@]}"
      echo CHECKOUT_INPUTS; } >> "$GITHUB_OUTPUT"
  done
else
  echo "checkout_filter=" >> "$GITHUB_OUTPUT"
fi
answer=false
# whether the lint step takes --changed-only, against the base, and whether a path that differs from the base
# (the base step's changed.txt) has lint read every file
if [ "$ROUTED" = true ] && [ "$PLANNED_TOOLS" != head ] \
    && grep -q -- '"--changed-only"' base/tools/oft/__main__.py \
    && PYTHONPATH=base/tools python -c '
import sys
from oft import lint
changed = open(sys.argv[1], encoding="utf-8", errors="surrogateescape").read().split("\n")
every = [rel for rel in changed if rel and lint.read_by_every_verdict(rel)]
if every:
    print("a verdict on another file may read %s: lint reads every file" % every[0])
sys.exit(1 if every else 0)' "$RUNNER_TEMP/changed.txt"; then
  answer=true
fi
echo "lint_changed_only=$answer" >> "$GITHUB_OUTPUT"
echo "lint reads only the changed files: $answer"
# Whether the lint job checks out the tree without the proof libraries (4.56 GB of the 4.66 GB this job's
# own checkout leaves out, the checkout step above): only for a pull request or a merge queue group whose lint reads
# only the changed files, only when the base's tools judge the names of the files such a checkout leaves out
# (lint.check_paths takes `unread`), only when the change deletes or renames no proof file, and only when
# it edits no line that a verdict of the provenance-path rule on another file can read, in a proof file that
# the base holds.  A deletion or a rename of a proof .v file takes the whole tree, because the
# provenance-path rule of lint reads the provenance lines of every proof file for such a change (Dispatch
# issue OSSV-289): a line of a left-out file can name the path that went away, and lint judges the lines of
# no left-out file.  Such an edit takes the whole tree for the same reason.  The rule reads a line that a copy
# carries from a file in that file, with the file's own provenance lines and the source statements of its
# leading comments, so the line of a left-out copy can fail.  Which lines can change such a verdict is
# lint.head_altered_proof_files's to say (its docstring).  One Python child of the base's tools answers the
# clauses that follow the event's.  The base's lint.deleted_proof_files names the deleted files, from the
# paths that differ from the base (the base step's changed.txt, whose --no-renames diff lists a rename as its
# old path and its new one) and the head commit's tree, which that child lists from this job's checkout
# (filter: blob:none keeps every tree), and only when the base's lint has that function.  The base's
# lint.head_altered_proof_files names the files with such a line: it compares each changed proof file's
# lines that can change such a verdict, as the base (BASE, the commit lint compares with) holds them, with
# HEAD's in this job's checkout, and fetches the blobs it needs in one request.  Base tools without one of
# these functions keep the answer of the clauses before it, so each clause works from the first pull request
# after the one that adds it merges.  A failure of the listing or of a function gives the whole tree too,
# which costs time and misses nothing.  The lint job then checks out every left-out file that differs from
# the base, so lint reads the bytes of every changed file, and an unchanged file keeps the verdict its bytes
# had there.
# A merge queue group takes this checkout by decision 3 of Dispatch issue OSSV-1029 under every clause above, the
# deletion clause and the head-edit clause too, so a group's lint takes the whole tree wherever a pull request's
# would.  The decision holds only while the whole_tree_lint job runs in every merge queue group and required judges
# it: that job reads every file's bytes with the change's own tools, the rules main has after the merge, so nothing
# reaches main that a whole-tree lint did not read.  For the same change, lint's step took 41 s in this checkout and
# 189 s in the whole tree (lint jobs 141550913445 and 140052902239).  A group or a pull request whose lint reads
# every file lints in four parts (lint_parts, at the end).  A push to main keeps the whole tree: its lint can take
# --changed-only too, and the whole checkout lets the provenance-path rule read every proof file when a change needs
# it.  What the deletion clause costs, measured on 2026-11-17 (Dispatch issue OSSV-744): the lint job of a change that
# deletes one proof file took 92 s without the whole tree and 342 s with it (lint jobs 134183632699 and 134184102121),
# and one that renames 230 took 143 s and 298 s (lint jobs 134182581153 and 134182706429).
# The whole-tree checkout took 108 s and 89 s (the restore of main's object store and the checkout) on the
# 4-core runner (the lint job's runs-on), against 23 s and 25 s for the checkout without the proof libraries
# on the standard runner.  From 2026-11-17 to 2026-11-24, 2 of the 248 pull requests merged into main
# deleted or renamed a proof .v file.
# What the head-edit clause costs, measured on 2026-11-27 (Dispatch issue OSSV-289): the lint job of a change
# that adds one `Modified by` line to the first 10 lines of a proof file took 347 s with the whole tree and
# one that adds one proof file took 94 s without it (lint jobs 140407916950 and 140408029692): the restore
# and the whole checkout took 100 s and the lint step 164 s, against 22 s and 38 s.  From 2026-11-20 to
# 2026-11-27, at most 13 of the 254 commits merged into main changed a line of lines 1 to 11 of a proof .v
# file that their parent held (a hunk of `git diff -U0` that starts at line 11 or before).  That count is of
# lines 1 to 11 alone: the clause also compares the source statements of the leading comments and each
# later `by derive_y.py` line, which it does not count.
left_out=false
if [ "$answer" = true ] && [[ "${GITHUB_EVENT_NAME:-}" =~ ^(pull_request|merge_group)$ ]] \
    && PYTHONPATH=base/tools python -c '
import inspect, subprocess, sys
from oft import lint
if "unread" not in inspect.signature(lint.check_paths).parameters:
    sys.exit(1)
if not hasattr(lint, "deleted_proof_files"):
    sys.exit(0)
changed = open(sys.argv[1], encoding="utf-8", errors="surrogateescape").read().split("\n")
listed = subprocess.run(["git", "-c", "core.quotePath=false", "-C", "head", "ls-tree", "-r", "--name-only", "HEAD"],
                        stdout=subprocess.PIPE, check=True).stdout
held = set(listed.decode("utf-8", "surrogateescape").split("\n"))
gone = lint.deleted_proof_files(changed, held)
if gone:
    print("this change deletes or renames %d proof file(s), %s among them: lint checks out the whole tree"
          % (len(gone), gone[0]))
    sys.exit(1)
if not hasattr(lint, "head_altered_proof_files"):
    sys.exit(0)
altered = lint.head_altered_proof_files("head", changed, sys.argv[2])
if altered:
    print("this change edits a line that provenance-path reads in %d proof file(s) that %s holds, %s among them: "
          "lint checks out the whole tree" % (len(altered), sys.argv[2], altered[0]))
    sys.exit(1)' "$RUNNER_TEMP/changed.txt" "${BASE:-}"; then
  left_out=true
fi
echo "lint_files_left_out=$left_out" >> "$GITHUB_OUTPUT"
echo "lint checks out the tree without the proof libraries: $left_out"
# The parts the lint job lints in, one a leg of its matrix (`part`, which lint.sh reads as LINT_PART): in a pull
# request or a merge queue group whose lint reads every file (both answers above false: the whole tree, on 16 cores),
# the four parts that the whole_tree_lint job lints the whole tree in, `cross` (lint's cross-project mode) and K/3
# (its per-project mode over group K of 3 of the tree's projects, tools/oft/tests/lint_part.py), which together find
# what the whole lint finds, each finding once; else one leg, `all`, the one lint of before, as on a push to main.
# In run 48655769055 the one leg of such a group took 255 s, the lint step 168 s of them (tools/oft/README.md, "lint:
# each check's own result", THE PARTS, says what the parts cost and save).  A pull request takes the parts too, by
# comments d3b4dbc8 and c682f984 on Dispatch issue OSSV-1029: in run 48997931738, on the pool's 16-CPU set, the one
# leg `all` took 300 s, over a job's 225 s, and each of the four parts 211 to 222 s.  A base whose copy of this script
# writes no lint_parts gives one leg too: the matrix falls back to `all` (Dispatch issue OSSV-1029).  The matrix is the
# internal repository's alone, in a marked block of pr.yml, so the public repository's lint job has one leg, whatever
# this step names: the release gate's J3 refuses a matrix whose legs are an expression (tools/publish/plan.py,
# public_ci_limits).
parts='["all"]'
if [[ "${GITHUB_EVENT_NAME:-}" =~ ^(pull_request|merge_group)$ ]] && [ "$answer" = false ] \
    && [ "$left_out" = false ]; then
  parts='["cross","0/3","1/3","2/3"]'
  echo "a pull request or a merge queue group whose lint reads every file: four parts, $parts, for a lint job" \
    "whose matrix takes them"
else
  echo "the lint job lints in one leg: $parts"
fi
echo "lint_parts=$parts" >> "$GITHUB_OUTPUT"
