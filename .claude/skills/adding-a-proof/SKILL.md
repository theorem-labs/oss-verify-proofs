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

Read requirement 7 of [docs/adding-a-proof.md](../../../docs/adding-a-proof.md) whole, and do as it says. Ask nobody
which licence lines a file gets, and do not search the repository for similar text. Where requirement 7 leaves a step to
a maintainer, name that step in your pull request.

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
Run this from the top of your workspace with a `python3` that has PyYAML.
In a Jujutsu workspace, including one with `.git`, the scan snapshots `@` to include uncommitted edits.
In a plain Git checkout, commit your edits first so that Git's `HEAD` includes them.

```bash
bash dev/stream/ci/name-scan.sh
```

Each `FLAGGED` line names a file that holds a name internal to Theorem Labs, and the command then exits 1.
`binscan/hits.tsv` under the printed output directory gives each hit with the text around it. If the name must stay, have
the hit reviewed into the table of exceptions on `main` (a pull request that changes it in `dev/stream/bin/`), and scan
again after that pull request merges. An exit status of 3, with an `UNKNOWN` line, means that no scan read the change,
and the line says why.
For a new file over Jujutsu's default 1 MiB limit, run `jj file track --include-ignored <path>` to include it or
move it out of the workspace before scanning.

The scan uses a scratch Git tree backed by the workspace's Git objects. A blobless store fetches the missing files
of the head and base sparse checkouts in batches. The lint step's own patterns select the files for both checkouts.
After reading the results, remove the printed output directory with `rm -rf --` followed by that exact path.

Then do step 4 to open the pull request.
