---
name: adding-a-proof
description: Use when adding, porting or changing a proof, a proof library (lib/) or a counterexample in this repository, and before opening its pull request; above all when files are copied or adapted from proofs already here.
---

# Adding a proof

A proof enters the repository when its pull request meets every requirement in
[docs/adding-a-proof.md](../../../docs/adding-a-proof.md). Do these steps in order.

## 1. Put the proof in place

Do step 1 of [docs/adding-a-proof.md](../../../docs/adding-a-proof.md). It says where each file goes, how to name its
module, and which files you may change. For a counterexample that shows a memory-safety bug in a library, follow
[SECURITY.md](../../../SECURITY.md) first.

## 2. Remove the files that the proof does not use

Follow the `Require` lines from each `Proof.v` or `Refutation.v`. Delete each `.v` file that you added and that
nothing requires. Requirement 8 and step 2 of [docs/adding-a-proof.md](../../../docs/adding-a-proof.md) say which
files stay.

## 3. Give every file its licence lines

Read requirement 7 of [docs/adding-a-proof.md](../../../docs/adding-a-proof.md) whole first. It gives the forms of the
licence lines, the four cases, the rules for files made from other files, and what the checks do with licence lines and
provenance lines.
A review sends back a pull request that skips this step. Then:

1. Go through your `.v` files one at a time.
2. Split the copied code first (the second bullet of "Files made from other files, and code that you write").
3. Give each file the licence lines of its case (the table at the start of requirement 7). The paragraph after the
   rules says which cases are yours to apply.
4. Give each changed file of case 1, 2 or 3 its own `Modified by` line, as that paragraph says.
5. Make each provenance line (`copied from`, `relocated from`, `ported from` or `made from`, in any case, and a path as
   the next word, in a file's first 10 lines, or a line that holds `by derive_y.py`) name a path that the repository
   holds. A line that does not hold `by derive_y.py` may instead pin its source by a commit. `oft lint`'s
   `provenance-path` rule refuses such a line whose path the repository does not hold, in every kind of run, a
   contributor's included. When a file names another fuzz target's proofs folder, that fuzz target goes in the build
   record's `proofs.sources` (in a pull request from outside, the maintainer adds it): in every lint whose kind is not
   `contributor` (for example the lint job of a pull request that is not a contributor's, the merge queue and a
   whole-tree lint), and not in the lint job of a contributor's pull request, the `sources` rule refuses a record that
   misses it. In theorem-labs/oss-verify-proofs the `whole_tree_lint` job lints every pull request that is not a draft,
   a contributor's included, so there a missing name fails that job until the maintainer adds it. Requirement 7 says
   when a file names a fuzz target, which provenance lines are exempt, and where the whole rules are.

## 4. Check, then open the pull request

Do step 3 of [docs/adding-a-proof.md](../../../docs/adding-a-proof.md). It says what to commit, how to lint, and where
the `oft check` that counts for a pull request runs. Requirement 3 says which images count.

In Theorem Labs' internal repository, also run the name scan before you push, as the lint job runs it: the job's
step `.github/scripts/pr/lint-binscan.sh` of `main`, with the scanner `dev/stream/bin/ossv-binscan` of `main`, the
table of reviewed exceptions beside it, and `main`'s `tools/oft/`, whose release cut (`release_tree.plan`) chooses the
files to scan. All of them come from `origin/main`, not from your branch, so the scan is the one that CI gets: the lint
job runs `main`'s copy of the step, and the step's first lines say for which events it scans. It reads every
file whose bytes in the release your change adds or changes, and leaves out the files of a project that the release
holds whole (`release: private` in its `project.yaml`, or a finding; a `left out:` line names each such project). A
change that takes `release: private` off a project makes its files public, and the scan reads them. The public
repository has no `dev/stream/` folder and no such scan.
If `origin/main` changed a project's `release:` line after your branch point, run `git fetch origin main` and
`git merge origin/main` first, so that the command reads what CI reads.
Run this from the top of your checkout, after your commits, with a `python3` that has PyYAML (as `./oft` needs).
`GITHUB_EVENT_NAME=merge_group` makes the step scan as the step of a merge queue group scans. The step's 180 s
cap is the CI step's own; `BINSCAN_SECONDS=3600` gives your run a longer one, since choosing the files can take longer
on your machine than on a CI runner.

```bash
git fetch origin main
s=$(mktemp -d)
mkdir "$s/base" "$s/bin"
git archive origin/main -- .github/scripts/pr/lint-binscan.sh 'dev/stream/bin/ossv-binscan*' tools/oft | tar -x -C "$s/base"
git -c advice.detachedHead=false clone --quiet --shared --sparse "$PWD" "$s/head"
sparse=$(python3 -c 'import ast, re, sys
m = re.search(r"(?ms)^SPARSE = \((.*?)\)\n", open(sys.argv[1]).read())
print("\n".join(ast.literal_eval("(" + m.group(1) + ")")))' "$s/base/.github/scripts/pr/lint-binscan.sh") &&
  git -C "$s/head" sparse-checkout set --no-cone --stdin <<< "$sparse"
printf '#!/bin/sh\nexec python3 "$@"\n' > "$s/bin/python" && chmod +x "$s/bin/python"
b=$(git merge-base origin/main HEAD)
(cd "$s" && PATH="$s/bin:$PATH" GITHUB_EVENT_NAME=merge_group BINSCAN_SECONDS=3600 GITHUB_WORKSPACE="$s" \
  RUNNER_TEMP="$s" GITHUB_STEP_SUMMARY="$s/summary.md" BASE="$b" bash base/.github/scripts/pr/lint-binscan.sh)
```

Each `FLAGGED` line names a file that holds a name internal to Theorem Labs, and the command then exits 1;
`$s/binscan/hits.tsv` gives each hit with the text around it. Take the name out of the file. If the name must stay, have
the hit reviewed into the table of exceptions on `main` (a pull request that changes it in `dev/stream/bin/`), and scan
again after that pull request merges. An exit status of 3, with an `UNKNOWN` line, means that no scan read the change,
and the line says why.

`$s/head` is a clone of your repository at your `HEAD` commit. It shares your repository's objects, so it copies none
of them, and it checks out only the files that the `SPARSE` patterns of `main`'s lint-binscan.sh name, which the block
reads out of the copy in `$s/base`: the files the script's release plan reads, every file but those of the proof
libraries, of which it keeps each `lib/dune` and `lib/Instances/`. The scan reads that commit, not changes you have not
committed. It runs in a clone because the scan adds a worktree of `head`, sets that worktree's sparse checkout, removes
it and prunes `head`'s worktree records, which changes that repository's config (`extensions.worktreeConfig`) and drops
the record of any other worktree whose folder is missing. Delete the folder when you are done: `rm -rf "$s"` removes
the clone with it (git writes the scan's objects read-only, so `rm -r` alone asks about each).

Then do step 4 to open the pull request.
