#!/bin/bash
# tools/oft/ci/check-units.sh: what one CI check job does for a set of harnesses.
# Its callers run it with these tools (TOOLS), never a pull request's:
#   pr.yml             the base branch's
#   weekly.yml         the checked ref's own: the release tag's when
#                      release.yml calls it, the chosen branch's on a manual
#                      run
#   release-check.yml  the checked commit's own: main's, or on a manual run of
#                      another branch, that branch's
# On the host it runs only those tools; the tree's proofs are compiled and its
# counterexamples run only in the containers below, with no network.
#
#   WORK      the tree whose statements are checked: for a pull request, a
#             worktree of the base branch with only the pull request's proofs,
#             counterexamples and findings (either layout, layout.py) laid over
#             it, and its generated files rendered again by the base's tools
#             (pr.yml)
#   TOOLS     the tools/ directory to run, as above
#
#   UNITS     the units whose build (statements and proofs) is checked;
#             PROOF_UNITS: those of them with a proof, as a JSON string (the
#             plan job's proof_units through toJSON; "" when none has one, and
#             null, a plan that does not say, is refused);
#             PROJECTS: the projects whose binaries they and the counterexamples
#             run on; CX_UNITS: the units whose counterexamples are run;
#             FINDINGS: the units whose findings are run, including a finding
#             whose harness withholds every published build (each may be empty)
#   ASSETS    a directory for the release assets; it may arrive already holding
#             draft archives, which the workflow's fetch-drafts job checked and
#             this job's read-only token cannot download.  The
#             `[ -e "$ASSETS/$file" ] ||` skip in step 1 is that hand-off and
#             must stay: without it a draft archive is downloaded by its tag from
#             fetch.RELEASES's repository, where a release not yet published
#             fails with `release not found`
#   PYDEPS    tools/oft/requirements.txt's packages for the checker container
#             (pip install --target); the runner image has its own
#   GH_TOKEN  the workflow's own read-only token, for `gh release download` of
#             the published archives not already in ASSETS; needed although
#             that repository is public, since GitHub allows unauthenticated
#             API requests 60 an hour per IP address
#   CPUS      optional: the plan's `cpus` for this job (pack.job_cpus): the
#             fewest CPUs tools/oft/proof-times.tsv gives any unit whose proofs
#             it checks (the job's proof_units),
#             where a unit measured to pass at the runner's full width asks
#             for no limit at all.  The checker container gets that many CPUs;
#             dune and the proof compiles run as many jobs as the container
#             has CPUs.  Unset, 0, or not below this runner's CPUs: every CPU
#
# Every checker container runs with a 2 GiB stack, soft and hard: the unit
# checks of step 3, and the facts run when it runs in the checker image.  That
# is the stack `oft check` asks for (check.py, STACK_NEEDED), and a container
# whose hard limit is lower caps it -- plugin-hostd/fuzz_command's RtSStrcspnMW.v
# overflows Rocq's stack at 1 GiB and compiles at 2 GiB.  Naming it here, soft
# and hard, is what makes the stack a fact rather than the docker daemon's
# default.
#
# Each part of each unit (its build, its counterexamples, its findings) is
# checked in a container of its own, whose /work is a view of that part: the
# paths its content key holds and the unit's binaries, and no other file of
# the tree (python3 -m oft.unitpaths; tools/oft/unitpaths.py says which), each
# mounted read-only.  So a check cannot read another unit's files, and a change
# that its key misses cannot change its result.  The build view of a unit at
# another model (its harness.yaml's model and checker, else its project.yaml's,
# are not release.yaml's: unitmodel.at_another_model, which unitpaths reads from
# WORK's release.yaml, project.yaml and harness.yaml, as keys.py reads them at
# the commit it keys) holds of theories/ only the files that compile at every
# model and theories/dune, as its key does, and its check builds only those.
# Every view of a unit holds the harness.yaml of each other fuzz target of its
# project that may name a model (its bytes hold `semantics` or `images`) as the
# filtered copy that unitpaths writes (--siblings-to: the text less its two
# blocks, unitmodel.strip_model), which is what the key holds of it, so no check
# reads another unit's model (OSSV-775, D6).  `oft check --facts-to` first
# loads the facts of the whole tree and checks its rules, once, in a container
# that mounts the tree read-only; each part's check then reads its unit's
# facts with --facts-from, from a read-only mount of that unit's file alone.
# Nothing a check writes outlives its container but its unit's view directory,
# which is removed before the next view is made: no cache is shared between
# units, and dune's is off.  The one file this script writes into WORK is a
# proof library's lib/dune (step 1b), with these tools, before any view is made.
#
# Every step fails loudly; `oft check` itself fails on a unit it examined
# nothing in, and on a unit with no proof when it is asked for proofs, so a
# unit of UNITS that PROOF_UNITS leaves out is checked with --parts statements.
# Every unit is checked; the script exits with the status of the first check
# that failed.  `oft fetch`, `oft check` and the views run as
# `python3 -m oft.fetch`, `python3 -m oft.check` and `python3 -m oft.unitpaths`,
# which load the checker and none of the other commands' modules
# (tools/oft/keys.py says which files the checker is).
set -euo pipefail
: "${WORK:?}" "${TOOLS:?}" "${ASSETS:?}" "${PYDEPS:?}"
: "${PROOF_UNITS:?PROOF_UNITS is not set: the plan says which units have proofs}"
# the real path: unitpaths refuses a view path under a symbolic link, and a mount follows one
WORK="$(cd -- "$WORK" && pwd -P)"
read -r -a units <<< "${UNITS:-}"
proof_text="$(python3 -c 'import json, sys
v = json.loads(sys.argv[1])
if not isinstance(v, str):
    sys.exit("PROOF_UNITS is %s, not a JSON string: the plan does not say which units have proofs" % json.dumps(v))
print(v)' "$PROOF_UNITS")"
read -r -a proof_units <<< "$proof_text"
read -r -a projects <<< "${PROJECTS:-}"
read -r -a cx_units <<< "${CX_UNITS:-}"
read -r -a finding_units <<< "${FINDINGS:-}"
if [ "${#units[@]}" -eq 0 ] && [ "${#cx_units[@]}" -eq 0 ] && [ "${#finding_units[@]}" -eq 0 ]; then
  echo "no units, counterexamples or findings to check" >&2
  exit 1
fi
for u in "${proof_units[@]}"; do
  [[ " ${units[*]} " == *" $u "* ]] || { echo "PROOF_UNITS names $u, which UNITS does not" >&2; exit 1; }
done
# the projects whose unpatched binaries the findings run on
read -r -a finding_projects <<< "$(printf '%s\n' "${finding_units[@]%%/*}" | sort -u | tr '\n' ' ')"
fetch() { PYTHONPATH="$TOOLS" python3 -m oft.fetch --root "$WORK" "$@"; }
image() {  # the image release.yaml pins, by digest
  python3 -c 'import sys, yaml; print(yaml.safe_load(open(sys.argv[1]))["images"][sys.argv[2]])' \
    "$WORK/release.yaml" "$1"
}

# 1. The binaries: each project's release asset, and the unpatched binaries
#    its findings run on, then `oft fetch`, which checks the archive's SHA-256
#    and every file's before it moves anything into place.
#    A published archive comes from the repository oft fetch downloads pins from
#    (fetch.RELEASES), whichever repository this check runs in: in another one
#    the release of the same name may be a draft, which this job's token cannot see.
mkdir -p -- "$ASSETS"
if [ "${#projects[@]}" -gt 0 ]; then
  fetch --list "${projects[@]}" > "$ASSETS/list.txt"
else
  : > "$ASSETS/list.txt"
fi
if [ "${#finding_units[@]}" -gt 0 ]; then
  fetch --findings --list "${finding_projects[@]}" >> "$ASSETS/list.txt"
fi
[ -s "$ASSETS/list.txt" ] || { echo "no assets listed for published units or findings" >&2; exit 1; }
releases="$(PYTHONPATH="$TOOLS" python3 -c 'from oft import fetch; print("/".join(fetch.RELEASES.split("/")[3:5]))')"
while read -r rel file _; do
  case "$file" in
    *-bin.tar.zst)
      [ -e "$ASSETS/$file" ] || gh release download "$rel" --repo "$releases" --pattern "$file" --dir "$ASSETS" ;;
  esac
done < "$ASSETS/list.txt"
if [ "${#projects[@]}" -gt 0 ]; then
  fetch --source "$ASSETS" "${projects[@]}"
fi
if [ "${#finding_units[@]}" -gt 0 ]; then
  fetch --source "$ASSETS" --findings "${finding_projects[@]}"
fi

# 1b. Each proof library is built by dune with the rule these tools render
#     (`oft check` writes lib/dune itself when the tree's differs: check.py,
#     _lib_targets), whichever tools rendered the tree, as a maintainer's change
#     to the template does.  In a view the unit's proofs folder (either layout,
#     layout.py) is a read-only mount, so that write is made here, on the host,
#     by these tools, before the facts and the views; `oft check` then finds
#     lib/dune as it renders it.  A library or a lib/dune that is not a plain
#     directory or file, or that a symbolic link leads to, is left as it is:
#     `oft check` refuses it.
if [ "${#proof_units[@]}" -gt 0 ]; then
  PYTHONPATH="$TOOLS" python3 - "$WORK" "${proof_units[@]}" <<'PY'
import os, stat, sys
from oft import facts, generate, layout
root = sys.argv[1]
namespace, opam_stem = facts.read_release_names(root)   # the names this tree's release.yaml gives its theories
for unit in sys.argv[2:]:
    p, _, hn = unit.partition("/")
    if not p or not hn or "/" in hn or {p, hn} & {".", ".."}:
        sys.exit("%s: not <project>/<harness>" % unit)
    for rel in (layout.proof_lib_dir(p, hn, layout.NEW), layout.proof_lib_dir(p, hn, layout.OLD)):
        lib = os.path.join(root, rel)
        # every component of the path a directory of its own, none reached through a link (root is a real path)
        if os.path.realpath(lib) != lib or not os.path.isdir(lib):
            continue
        dune, want = os.path.join(lib, "dune"), generate.proof_lib_dune(namespace, opam_stem, p, hn).encode()
        try:
            st = os.lstat(dune)
        except FileNotFoundError:
            st = None
        if st is not None:
            if not stat.S_ISREG(st.st_mode):
                continue
            if st.st_size == len(want):
                with open(dune, "rb") as f:
                    if f.read() == want:
                        continue
        fd = os.open(dune, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o644)
        with os.fdopen(fd, "wb") as f:
            f.write(want)
        print("%s: written as these tools render it, before the view is made" % os.path.join(rel, "dune"))
PY
fi

# 2. The facts of the whole tree and its rules, once, with no network: in
#    release.yaml's checker image when there is a build to check, else in the
#    runner image, so that a job pulls only the images it checks in.  The
#    images are read here, outside any container: release.yaml's, and the
#    checker each unit of step 3 is checked in, its harness's own when its
#    harness.yaml names one, else its project's own when its project.yaml
#    names one, else release.yaml's (python3 -m oft.unitmodel --json, the one
#    reader of a unit's model: tools/oft/unitmodel.py, whose "where" names the
#    file whose blocks are in force).  A harness.yaml or a project.yaml the
#    resolver refuses (one block without the other) fails the job here, naming
#    the file, so no unit is checked, in release.yaml's checker or in any
#    other.  Each distinct checker is pulled once.  The units run with PYDEPS,
#    the packages installed for release.yaml's checker's CPython, so a unit's
#    own checker of another CPython could import no compiled extension of
#    them, and every unit in it would fail as if its proofs did: each such
#    checker's CPython is compared with release.yaml's checker's before any
#    unit runs, and a difference fails the job, naming both checkers, both
#    versions and each file that names the unit's checker.  A job whose units
#    all keep release.yaml's checker runs no such comparison, and no docker
#    call more.
checker="$(image checker)"
if [ "${#cx_units[@]}" -gt 0 ] || [ "${#finding_units[@]}" -gt 0 ]; then runner="$(image runner)"; fi
declare -A unit_checker=() checker_where=()
if [ "${#units[@]}" -gt 0 ]; then
  # one JSON object per unit, in the order given: {"unit", "model", "checker", "own", "where", "from"}
  models="$(PYTHONPATH="$TOOLS" python3 -m oft.unitmodel --root "$WORK" --json "${units[@]}")" || {
    echo "FAIL: python3 -m oft.unitmodel cannot say which checker each of UNITS is checked in (it names the file" \
      "above), so none is checked" >&2
    exit 1
  }
  while IFS=$'\t' read -r u c where; do
    unit_checker[$u]="$c"
    # the files that name each checker, once each: a project.yaml names it for every unit of the project it holds
    case " ${checker_where[$c]:-} " in
      *" $where "*) ;;
      *) checker_where[$c]="${checker_where[$c]:+${checker_where[$c]} }$where" ;;
    esac
  done < <(python3 -c 'import json, sys
for line in sys.stdin:
    m = json.loads(line)
    print("%s\t%s\t%s" % (m["unit"], m["checker"], m["where"]))' <<< "$models")
  for u in "${units[@]}"; do
    [ -n "${unit_checker[$u]:-}" ] || { echo "FAIL $u: python3 -m oft.unitmodel names no checker for it" >&2; exit 1; }
  done
fi
# the views and the facts, beside the tree, on its disk
scratch="$(mktemp -d "$(dirname -- "$WORK")/check-units.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
facts="$scratch/facts" views="$scratch/view" siblings="$scratch/siblings"
mkdir -- "$facts"
read -r -a all_units <<< "$(printf '%s\n' "${units[@]}" "${cx_units[@]}" "${finding_units[@]}" | sort -u | tr '\n' ' ')"
checker_env=(-e PYTHONPATH=/tools:/pydeps -v "$PYDEPS:/pydeps:ro")
runner_env=(-e PYTHONPATH=/tools:/opt/oss-fuzz-theorems/pydeps)
# the 2 GiB stack `oft check` asks for, soft and hard, on every container of the checker image (the header says why)
stack=(--ulimit stack=2147483648:2147483648)
if [ "${#units[@]}" -gt 0 ]; then
  docker pull --quiet "$checker"
  # each unit's own checker that step 3 checks a unit in, its harness's or its project's, once per digest
  own_checkers=()
  while read -r c; do
    [ "$c" = "$checker" ] || own_checkers+=("$c")
  done < <(printf '%s\n' "${unit_checker[@]}" | sort -u)
  if [ "${#own_checkers[@]}" -gt 0 ]; then
    pyver() { docker run --rm --network none "$1" python3 -c 'import sys; print("%d.%d" % sys.version_info[:2])'; }
    for c in "${own_checkers[@]}"; do docker pull --quiet "$c"; done
    want="$(pyver "$checker")" || { echo "FAIL: release.yaml's checker $checker says no CPython version" >&2; exit 1; }
    for c in "${own_checkers[@]}"; do
      got="$(pyver "$c")" || {
        echo "FAIL: the checker $c (${checker_where[$c]}) says no CPython version, so no unit is checked" >&2
        exit 1
      }
      [ "$got" = "$want" ] || {
        echo "FAIL: the checker $c (${checker_where[$c]}) runs CPython $got and release.yaml's checker $checker runs" \
          "CPython $want; the packages every unit is given (PYDEPS) are installed for $want, so none is checked" >&2
        exit 1
      }
    done
  fi
  facts_image=("${stack[@]}" "${checker_env[@]}" "$checker")
else
  docker pull --quiet "$runner"
  facts_image=("${runner_env[@]}" "$runner")
fi
docker run --rm --network none -u "$(id -u):$(id -g)" -e HOME=/tmp -e PYTHONDONTWRITEBYTECODE=1 -e PYTHONSAFEPATH=1 \
  -v "$WORK:/work:ro" -v "$TOOLS:/tools:ro" -v "$facts:/facts" -w /work \
  "${facts_image[@]}" python3 -m oft.check --root /work --facts-to /facts "${all_units[@]}"

# make_view PART UNIT: make the view of UNIT's PART in $views, and set the array
# `view` to the docker arguments that mount it at /work, with UNIT's facts
# file at /facts.  $views itself is the writable /work, where dune writes
# _build; it holds only an empty mount point for each path of the view, so
# docker creates nothing in it, and each path is a read-only mount of the
# tree's own.  The build's dune-project is the one unitpaths writes: the forms
# of the tree's that its key holds.  So is each harness.yaml of another fuzz
# target of the unit's project that may name a model, in every part's view: the
# path stays in unitpaths' list, and its mount is the filtered copy unitpaths
# wrote under $siblings (--siblings-to), the text its key holds, never the
# tree's, which holds that unit's model.  It returns non-zero, with a line on
# stderr, when the view cannot be made; the caller fails that unit and goes on
# (set -e does not apply inside a function called with ||, so each step is
# checked here).
make_view() {
  local part="$1" unit="$2" list rel src started="$EPOCHREALTIME"
  rm -rf -- "$views" "$scratch/dune-project" "$siblings" && mkdir -- "$views" || return
  local dune_project=()
  [ "$part" != build ] || dune_project=(--dune-project-to "$scratch/dune-project")
  list="$(PYTHONPATH="$TOOLS" python3 -m oft.unitpaths --root "$WORK" --part "$part" "${dune_project[@]}" \
    --siblings-to "$siblings" "$unit")" || { echo "FAIL $unit: its $part view could not be made" >&2; return 1; }
  view=(-v "$views:/work")
  while IFS= read -r rel; do
    [ -n "$rel" ] || continue
    if [ -d "$WORK/$rel" ]; then
      mkdir -p -- "$views/$rel" || return
    else
      mkdir -p -- "$(dirname -- "$views/$rel")" && : > "$views/$rel" || return
    fi
    src="$WORK/$rel"
    [ ! -f "$siblings/$rel" ] || src="$siblings/$rel"
    view+=(-v "$src:/work/$rel:ro")
  done <<< "$list"
  if [ "$part" = build ]; then
    : > "$views/dune-project" || return
    view+=(-v "$scratch/dune-project:/work/dune-project:ro")
  fi
  view+=(-v "$facts/$unit.yaml:/facts/$unit.yaml:ro")
  echo "view of $unit $part: $(grep -c . <<< "$list") paths, made in" \
    "$(awk -v a="$started" -v b="$EPOCHREALTIME" 'BEGIN { printf "%.2f", b - a }') s"
}
status=0
failed() { [ "$status" -ne 0 ] || status="$1"; }

# 3. Statements and proofs, each unit in its checker (step 2), with no network,
#    at the 2 GiB stack.
if [ "${#units[@]}" -gt 0 ]; then
  cpuset=()
  if [ -n "${CPUS:-}" ]; then
    [[ "$CPUS" =~ ^[0-9]+$ ]] || { echo "CPUS is not a whole number: '$CPUS'" >&2; exit 1; }
    if [ "$CPUS" -gt 0 ] && [ "$CPUS" -lt "$(nproc)" ]; then
      cpuset=(--cpuset-cpus "0-$((CPUS - 1))")
    fi
  fi
  echo "checker CPUs: ${CPUS:-0} asked (0: every CPU), $(nproc) on this runner, cpuset: ${cpuset[*]:-none}"
  for u in "${units[@]}"; do
    # A unit the plan lists in proof_units is checked with its proofs; any other has only its statements to check.
    parts=statements
    [[ " ${proof_units[*]} " != *" $u "* ]] || parts=statements,proofs
    make_view build "$u" || { failed "$?"; continue; }
    docker run --rm --network none -u "$(id -u):$(id -g)" "${cpuset[@]}" "${stack[@]}" \
      -e HOME=/tmp -e DUNE_CACHE=disabled -e PYTHONDONTWRITEBYTECODE=1 -e PYTHONSAFEPATH=1 \
      "${view[@]}" -v "$TOOLS:/tools:ro" -w /work \
      "${checker_env[@]}" "${unit_checker[$u]}" python3 -m oft.check --root /work --facts-from /facts "$u" \
      --parts "$parts" || failed "$?"
  done
fi

# 4. Counterexamples, each unit in the pinned runner image
#    (toolchain/runner.Dockerfile), with no network, by the trusted tools.
#    `oft check` runs inside the container, so qemu-riscv64 is its child.  Run
#    as the container's first process instead, qemu cannot die of the signal it
#    passes on from the program (the kernel drops a signal with no handler sent
#    to a namespace's first process), and a counterexample that ends in SIGABRT
#    hangs until the timeout instead of reproducing.
# 5. Findings, the same way: each finding's input and control on the unpatched
#    binaries, every run compared with what finding.yaml records.
for part in counterexamples findings; do
  if [ "$part" = counterexamples ]; then todo=("${cx_units[@]}"); else todo=("${finding_units[@]}"); fi
  [ "${#todo[@]}" -gt 0 ] || continue
  docker pull --quiet "$runner"
  for u in "${todo[@]}"; do
    make_view "$part" "$u" || { failed "$?"; continue; }
    docker run --rm --network none -u "$(id -u):$(id -g)" \
      -e HOME=/tmp -e PYTHONDONTWRITEBYTECODE=1 -e PYTHONSAFEPATH=1 \
      "${view[@]}" -v "$TOOLS:/tools:ro" -w /work \
      "${runner_env[@]}" "$runner" python3 -m oft.check --root /work --facts-from /facts "$u" --parts "$part" \
      || failed "$?"
  done
done
exit "$status"
