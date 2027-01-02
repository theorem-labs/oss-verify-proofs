#!/bin/bash
# tests/check.sh: run the controls (tests/README.md).
#
#   ./tests/check.sh [--rocqchk] [--full] [--part build+controls|mutate:K/M]
#        (from the repository root, in the release checker image, after `dune build`)
#   ./tests/scripted/check.sh
#        (from the repository root, in the path-walk checker)
#
# For each positive control it
#   1. compiles the candidate proof on its own, against the .vo files that
#      `dune build` made from this tree;
#   2. writes and compiles, with every warning off, a wrapper that ascribes the
#      candidate's theorem to the statement it claims, and has Print
#      Assumptions write what the result assumes into a file of its own:
#        Definition certified : <Statements>.<statement> := <Proof>.<theorem>.
#        Redirect "assumptions" Print Assumptions certified.
#   3. requires every entry of that file to be an axiom in
#      toolchain/allowed-axioms.txt; anything else it lists (an inductive
#      assumed positive, a fixpoint assumed guarded, an unsafe hierarchy,
#      definitional UIP, a change to the logic) is refused, as `oft check`
#      refuses it (tools/oft/check.py, wrapper_assumptions).
# With --rocqchk it also runs rocqchk, an independent re-check that is not part
# of the verdict, on the wrapper, the candidate's libraries and every library of
# this repository (the installed toolchain libraries are loaded by digest), and
# requires the candidate's libraries to declare no axiom at all, used or not.
# --full implies --rocqchk and then runs rocqchk once more over the whole
# closure of every positive control, installed libraries included, and
# requires every axiom it reports to be in toolchain/allowed-axioms.txt
# (slower, because it checks linux-process-semantics again).
#
# In the release suite, every proof under tests/proofs/ must pass.  Every directory under
# tests/negative/ must be refused by `oft check` itself (tests/negative.py), at
# the step and for the reason its claim.yaml names; a negative control refused
# for any other reason is a broken control and fails this script.  So does a run
# that checked nothing.
# Each instance control under tests/instances/ is checked as oft check checks
# a statement's instance: one with no claim.yaml must pass, and one with a
# claim.yaml must be refused at the step and for the reason it names.
# Last, tests/mutate.py makes each statement kind of theories/Shapes.v, and
# each shape of theories/ClassifierShapes.v, vacuous in a scratch copy and
# requires the build of the controls to fail on it. The scripted entry point stages its two
# refutations in a temporary tree and runs this checker there with --scripted.
#
# --part runs one part of that, so that CI can run the parts side by side.
# build+controls runs tests/test_check.py and every positive, negative and
# instance control, and no mutation control (the leg that runs it runs
# `dune build` first, which it needs).  mutate:K/M, for 0 <= K < M, runs no
# control and needs neither the build nor the allowlist: `tests/mutate.py
# --part K/M` alone, which builds the mutations whose index is K modulo M.  So
# build+controls and mutate:0/M .. mutate:M-1/M run each control and each
# mutation kind once.  A part's closing line names it and counts what it ran,
# and its exit status is the verdict on what it ran.  With --scripted a part's
# mutations are those of `tests/mutate.py --scripted`, and tests/test_check.py
# does not run.
set -euo pipefail

FULL=0; ROCQCHK=0; SCRIPTED=0; PART=""
usage() { echo "usage: tests/check.sh [--rocqchk] [--full] [--scripted] [--part build+controls|mutate:K/M]"; exit 2; }
while [ "$#" -gt 0 ]; do
  case "$1" in
    --rocqchk) ROCQCHK=1 ;;
    --scripted) SCRIPTED=1 ;;
    --full) ROCQCHK=1; FULL=1 ;;
    --part) [ -n "${2:-}" ] || usage; PART="$2"; shift ;;
    --part=?*) PART="${1#--part=}" ;;
    *) usage ;;
  esac
  shift
done
# What this run runs: the controls; mutate.py, with these arguments
CONTROLS=1; MUTATE=1; MUTATE_ARGS=()
case "$PART" in
  "") ;;
  build+controls) MUTATE=0 ;;
  mutate:*)
    [[ "$PART" =~ ^mutate:(0|[1-9][0-9]*)/([1-9][0-9]*)$ ]] || usage
    K="${BASH_REMATCH[1]}"; M="${BASH_REMATCH[2]}"
    # K < M, compared as numerals with no leading zero: bash's arithmetic wraps past 2^63
    [ "${#K}" -lt "${#M}" ] || { [ "${#K}" -eq "${#M}" ] && [[ "$K" < "$M" ]]; } || usage
    [ "$ROCQCHK" = 0 ] || { echo "check.sh: --rocqchk and --full re-check the controls, which part $PART does not run"; exit 2; }
    CONTROLS=0; MUTATE_ARGS=(--part "$K/$M") ;;
  *) usage ;;
esac
[ "$SCRIPTED" = 0 ] || MUTATE_ARGS=(--scripted "${MUTATE_ARGS[@]}")
ROOT="$(pwd)"
B="$ROOT/_build/default"
ALLOW="$ROOT/toolchain/allowed-axioms.txt"
toy=exit0
[ "$SCRIPTED" = 0 ] || toy=ebreak
if [ "$CONTROLS" = 1 ]; then  # what the controls read; part mutate:K/M runs none
  for f in "$B/theories/Shapes.vo" "$B/tests/toy/$toy/Statements.vo" "$ALLOW"; do
    [ -e "$f" ] || { echo "check.sh: missing $f (run from the repository root after dune build)"; exit 2; }
  done
  [ -s "$ALLOW" ] || { echo "check.sh: $ALLOW is empty"; exit 2; }
fi
WORK="$(mktemp -d)"
ulimit -s unlimited 2> /dev/null || true

BASE_Q=(-Q "$B/theories" OSSVerify.Core -Q "$B/tests" OSSVerify.Tests)
ROCQ=(rocq compile -native-compiler no)
# rocqchk (--rocqchk, --full) checks without its bytecode machine: rocq-core
# 9.2.0's rocqchk refuses the machine code these libraries store
# (toolchain/checker.Dockerfile), and with the machine on it runs the bytecode
# stored in each .vo instead of compiling it from the checked terms.

yaml_field() {  # yaml_field FILE KEY: the value of a top-level `key: value` line
  sed -n "s/^$2: *//p" "$1" | head -1
}

# check LABEL SRC_DIR CLAIM THEOREM KIND
#   CLAIM is <project>/<harness>/<statement>, KIND is holds or refuted.
#   Prints the step at which the candidate was refused, or "pass".
check() {
  local label="$1" src="$2" claim="$3" thm="$4" kind="$5"
  local d="$WORK/$label" project harness stmt stmt_mod root main
  project="${claim%%/*}"; stmt="${claim##*/}"; harness="${claim#*/}"; harness="${harness%/*}"
  stmt_mod="OSSVerify.Tests.$project.$harness.Statements"
  root="Candidate.$label"
  mkdir -p "$d/cand" "$d/wrap"
  # check runs in a subshell of its own ($(check ...)): from here on, what a
  # compile writes in its working directory (lia's .lia.cache) is this control's
  cd -- "$d"
  cp -- "$src"/*.v "$d/cand/"

  # 1. the candidate, compiled against the statements.
  main="Proof"; [ "$kind" = holds ] || main="Refutation"
  [ -e "$d/cand/$main.v" ] || { echo "compile"; return; }
  local f
  for f in $(cd "$d/cand" && rocq dep -sort -Q . "$root" ./*.v); do
    "${ROCQ[@]}" "${BASE_Q[@]}" -Q "$d/cand" "$root" "$d/cand/${f#./}" >> "$d/compile.log" 2>&1 \
      || { echo "compile"; return; }
  done

  # 2. the wrapper.  Print Assumptions writes into a file of its own (Redirect:
  #    assumptions.out in the compile's working directory, $d, truncated first),
  #    and step 3 reads that file and nothing else, so what the candidate makes
  #    Rocq print while the wrapper compiles (a deprecation note, a message)
  #    never reaches it.  -w -all only keeps wrapper.log quiet: a candidate's
  #    `Global Set Warnings "default".` turns the warnings back on, and nothing
  #    depends on them.
  {
    echo "Require $stmt_mod."
    echo "Require $root.$main."
    if [ "$kind" = holds ]; then
      echo "Definition certified : $stmt_mod.$stmt := $root.$main.$thm."
    else
      echo "Definition certified : ~ $stmt_mod.$stmt := $root.$main.$thm."
    fi
    echo "Set Printing Fully Qualified."
    echo 'Redirect "assumptions" Print Assumptions certified.'
  } > "$d/wrap/Wrapper.v"
  ( cd "$d" && "${ROCQ[@]}" -w -all "${BASE_Q[@]}" -Q "$d/cand" "$root" -Q "$d/wrap" "Wrap.$label" \
      "$d/wrap/Wrapper.v" ) > "$d/wrapper.log" 2>&1 || { echo "wrapper"; return; }

  # 3. the assumptions, as oft check reads them: one axiom a line, or a refusal.
  PYTHONPATH="$ROOT/tools${PYTHONPATH:+:$PYTHONPATH}" python3 -c 'import sys
from oft import check
sys.stdout.writelines(a + "\n" for a in check.read_assumptions(*sys.argv[1:]))' "$d" "$d/wrapper.log" \
    2>> "$d/wrapper.log" | LC_ALL=C sort > "$d/assumptions.txt" || { echo "assumptions"; return; }
  grep -v '^#' "$ALLOW" | LC_ALL=C sort -u > "$d/allowed.txt"
  LC_ALL=C comm -23 "$d/assumptions.txt" "$d/allowed.txt" > "$d/outside.txt"

  # 4. (--rocqchk) rocqchk: every library of this repository and of the
  #    candidate is checked (-norec each); the installed ones are loaded by
  #    digest.  The candidate's libraries may declare no axiom, used or not.
  if [ "$ROCQCHK" = 1 ]; then
    local norec=() m
    for m in "${OWN[@]}"; do norec+=(-norec "$m"); done
    for f in $(cd "$d/cand" && find . -name '*.vo' -printf '%P\n' | LC_ALL=C sort); do
      m="${f%.vo}"; norec+=(-norec "$root.${m//\//.}")
    done
    rocqchk -o -bytecode-compiler no "${BASE_Q[@]}" -Q "$d/cand" "$root" -Q "$d/wrap" "Wrap.$label" \
      "${norec[@]}" -norec "Wrap.$label.Wrapper" > "$d/rocqchk.log" 2>&1 || { echo "rocqchk"; return; }
    grep -q 'Modules were successfully checked' "$d/rocqchk.log" || { echo "rocqchk"; return; }
    grep -q "^Checking library: $root.$main" "$d/rocqchk.log" || { echo "rocqchk"; return; }
    grep -A1000000 'CONTEXT SUMMARY' "$d/rocqchk.log" | sed -n '/\* Axioms:/,/\* Constants/p' \
      | sed 's/^ *//' | grep -F -- "$root." >> "$d/outside.txt" || true
  fi
  [ ! -s "$d/outside.txt" ] || { echo "axioms"; return; }
  echo "pass"
}

fail=0; passed=0; refused=0; instances=0

if [ "$CONTROLS" = 1 ]; then
  # This repository's libraries, as built from this tree.
  mapfile -t OWN < <(
    { (cd "$B/theories" && find . -name '*.vo' -printf 'OSSVerify.Core.%P\n')
      (cd "$B/tests" && find . -name '*.vo' -printf 'OSSVerify.Tests.%P\n'); } \
    | sed 's/\.vo$//; s#/#.#g' | LC_ALL=C sort)
  [ "${#OWN[@]}" -gt 3 ] || { echo "check.sh: found only ${#OWN[@]} compiled libraries"; exit 2; }

  # The test of this script and of tests/negative.py: without it, a control that
  # is not refused could count as refused.  The small tree that it runs this
  # script on holds an empty file in its place, so it does not start itself.
  if [ "$SCRIPTED" = 0 ]; then
    if python3 "$ROOT/tests/test_check.py" > "$WORK/test_check.log" 2>&1; then
      echo "PASS    tests/test_check.py"
    else
      fail=1; echo "FAIL    tests/test_check.py: see $WORK/test_check.log"
      tail -n 40 -- "$WORK/test_check.log" | sed 's/^/  | /'
    fi
  fi

  # The controls run $JOBS at a time: oft check's own width (tools/oft/check.py,
  # _jobs), OFT_JOBS when it is a positive number, else the cgroup's CPU quota,
  # at most the CPUs this process may run on.  None shares state with another:
  # each compiles in its own folder, $WORK/<label> (an instance control: its own
  # log and oft check's own temporary folder), against the read-only _build, and
  # the negative controls are one of them, runs of oft check, one after another,
  # on a tree of their own.  Such a run compiles at the same width inside its one
  # slot, so more than $JOBS compiles can run at once.  Each writes its lines,
  # then its outcome (passed, refused:<how many>, instance or fail), into a file
  # of its own under $OUT, and the files are read in the order the controls were
  # started, which is the order of the loops below.  So the output, and the exit
  # status, are the ones the controls give one at a time.
  JOBS="$(PYTHONPATH="$ROOT/tools${PYTHONPATH:+:$PYTHONPATH}" python3 -c 'from oft import check; print(check._jobs())')"
  [[ "$JOBS" =~ ^[1-9][0-9]*$ ]] || { echo "check.sh: oft check's width is '$JOBS', not a positive number"; exit 2; }
fi
OUT="$WORK/outcomes"
mkdir -p "$OUT"
started=0; running=0
pids=()
declare -A status   # each control's exit status, by its process id
reap() {  # wait for one control to end, and keep its exit status
  local p="" rc=0
  wait -n -p p || rc=$?
  [ -n "${p:-}" ] || { echo "check.sh: no control left to wait for, with $running running"; exit 2; }
  status[$p]=$rc; running=$((running - 1))
}
spawn() {  # spawn FUNCTION ARG: FUNCTION ARG in the background, at most $JOBS at once
  while [ "$running" -ge "$JOBS" ]; do reap; done
  started=$((started + 1)); running=$((running + 1))
  "$1" "$2" > "$OUT/$(printf '%05d' "$started")" 2>&1 &
  pids[$started]=$!
}

positive() {  # positive FILE: FILE is a Proof.v or Refutation.v under tests/proofs/
  local f="$1" dir rel stmt kind thm label got
  dir="$(dirname -- "$f")"; rel="${dir#"$ROOT"/tests/proofs/}"
  stmt="${rel##*/}"
  if [ "$(basename -- "$f")" = Proof.v ]; then kind=holds; thm="${stmt}_holds"; else kind=refuted; thm="${stmt}_refuted"; fi
  label="pos_$(echo "$rel" | tr '/-' '__')_$kind"
  got="$(check "$label" "$dir" "$rel" "$thm" "$kind")"
  if [ "$got" = pass ]; then
    echo "PASS    $rel ($kind)"; echo passed
  else
    echo "FAIL    $rel ($kind): refused at $got; see $WORK/$label"; echo fail
  fi
}

negatives() {  # negatives DIR: every control of tests/negative/, each by a run of oft check in DIR
  PYTHONPATH="$ROOT/tools${PYTHONPATH:+:$PYTHONPATH}" python3 "$ROOT/tests/negative.py" "$1"
}

# The instance controls (tests/instances/).  Each directory holds an
# instance.yaml (a statement of the toys, its fields, argv0 and input_file,
# the instance record, and a project and a `required` list that stand in for
# tools/oft/shapes.py's REQUIRED), the instance file and the lemma,
# Instances/<statement>.v, or none, with any other .v file of the proof library
# that the lemma loads.  `python3 -m oft.check --instance-control`
# checks it as oft check checks a statement's instance (tools/oft/check.py,
# check_instance and audit_instance).  A directory with no claim.yaml must
# pass; one with a claim.yaml must be refused at the step it names
# (refused_at), with its `because` in the check's output.  oft check needs the
# packages tools/oft/requirements.txt pins, which the checker image does not
# hold: give them on PYTHONPATH, which this keeps behind tools/.
instance() {  # instance DIR: DIR is a directory of tests/instances/
  local dir="$1" name log rc=0 want why got
  name="$(basename -- "$dir")"; log="$WORK/instance_$name.log"
  PYTHONPATH="$ROOT/tools${PYTHONPATH:+:$PYTHONPATH}" python3 -m oft.check --root "$ROOT" --instance-control "$dir" \
    > "$log" 2>&1 || rc=$?
  if [ ! -e "$dir/claim.yaml" ]; then
    if [ "$rc" = 0 ]; then
      echo "PASS    instances/$name: $(grep -m1 ': instance of ' "$log" || true)"; echo instance
    else
      echo "FAIL    instances/$name: $(grep -m1 '^FAIL ' "$log" || true); see $log"
      tail -n 30 -- "$log" | sed 's/^/  | /'; echo fail
    fi
    return
  fi
  want="$(yaml_field "$dir/claim.yaml" refused_at)"; why="$(yaml_field "$dir/claim.yaml" because)"
  got="$(sed -n 's/^FAIL [^ ]*: refused at \([a-z]*\): .*/\1/p' "$log" | head -1)"
  if [ "$rc" != 0 ] && [ "$got" = "$want" ] && grep -qF -- "$why" "$log"; then
    echo "REFUSED instances/$name at $got ($why)"; echo instance
  elif [ "$rc" = 0 ]; then
    echo "FAIL    instances/$name was ACCEPTED; see $log"; echo fail
  else
    echo "BROKEN  instances/$name refused at ${got:-?}, expected $want because '$why'; see $log"
    tail -n 30 -- "$log" | sed 's/^/  | /'; echo fail
  fi
}

if [ "$CONTROLS" = 1 ]; then
  # The positive controls: every Proof.v and Refutation.v under tests/proofs/.
  mapfile -t POS < <(find "$ROOT/tests/proofs" -name 'Proof.v' -o -name 'Refutation.v' | LC_ALL=C sort)
  [ "${#POS[@]}" -gt 0 ] || { echo "check.sh: no positive controls found"; exit 1; }
  NEG=(); INST=()
  if [ "$SCRIPTED" = 1 ]; then
    for half in plain_halts_count plain_halts_check_failed; do
      test -f "$ROOT/tests/proofs/toy/ebreak/$half/Refutation.v" || { echo "check.sh: missing $half control"; exit 1; }
    done
  else
    mapfile -t NEG < <(find "$ROOT/tests/negative" -mindepth 1 -maxdepth 1 -type d | LC_ALL=C sort)
    [ "${#NEG[@]}" -gt 0 ] || { echo "check.sh: no negative controls found"; exit 1; }
    mapfile -t INST < <(find "$ROOT/tests/instances" -mindepth 1 -maxdepth 1 -type d | LC_ALL=C sort)
    [ "${#INST[@]}" -gt 0 ] || { echo "check.sh: no instance controls found"; exit 1; }
  fi
  for f in "${POS[@]}"; do spawn positive "$f"; done
  [ "${#NEG[@]}" = 0 ] || spawn negatives "$WORK/negative"
  for dir in "${INST[@]}"; do spawn instance "$dir"; done
  while [ "$running" -gt 0 ]; do reap; done
  for ((i = 1; i <= started; i++)); do
    o="$OUT/$(printf '%05d' "$i")"
    outcome="$(tail -n 1 -- "$o")"
    case "$outcome" in
      passed)   head -n -1 -- "$o"; passed=$((passed + 1)) ;;
      refused:*) head -n -1 -- "$o"; refused="${outcome#refused:}" ;;
      instance) head -n -1 -- "$o"; instances=$((instances + 1)) ;;
      fail)     head -n -1 -- "$o"; fail=1 ;;
      *)  # It stopped at a command that failed (set -e), where the loops that
          # ran one control at a time stopped this script: what it printed, and
          # that command's exit status.
          cat -- "$o"; rc="${status[${pids[$i]}]}"; [ "$rc" != 0 ] || rc=1; exit "$rc" ;;
    esac
  done
fi

# The mutation controls (tests/mutate.py): each statement kind of Shapes.v and
# each shape of ClassifierShapes.v (with --scripted, each split halts shape of
# the toy's ScriptedShapes.v), made vacuous in a scratch copy, must fail
# the build of the controls.  Part mutate:K/M runs mutate.py's part K/M.
mutations=caught
if [ "$MUTATE" = 1 ]; then
  python3 "$ROOT/tests/mutate.py" "${MUTATE_ARGS[@]}" || { fail=1; mutations=FAILED; }
fi

if [ "$FULL" = 1 ]; then
  # Every positive control's wrapper and candidate, and everything they need,
  # checked in one rocqchk run with nothing admitted.
  q=("${BASE_Q[@]}"); roots=()
  for d in "$WORK"/pos_*; do
    l="$(basename -- "$d")"
    q+=(-Q "$d/cand" "Candidate.$l" -Q "$d/wrap" "Wrap.$l"); roots+=("Wrap.$l.Wrapper")
  done
  if rocqchk -o -bytecode-compiler no "${q[@]}" "${roots[@]}" > "$WORK/full.log" 2>&1 \
     && grep -q 'Modules were successfully checked' "$WORK/full.log"; then
    grep -A1000000 'CONTEXT SUMMARY' "$WORK/full.log" | sed -n '/\* Axioms:/,/\* Constants/p' \
      | sed '1d;$d' | sed 's/^ *//' | grep -v -e '^<none>$' -e '^$' | LC_ALL=C sort -u > "$WORK/full-axioms.txt"
    grep -v '^#' "$ALLOW" | LC_ALL=C sort -u > "$WORK/allowed.txt"
    LC_ALL=C comm -23 "$WORK/full-axioms.txt" "$WORK/allowed.txt" > "$WORK/full-outside.txt"
    if [ -s "$WORK/full-axioms.txt" ] && [ ! -s "$WORK/full-outside.txt" ]; then
      echo "FULL    rocqchk over the whole closure: $(grep -c '^Checking library' "$WORK/full.log") libraries, $(wc -l < "$WORK/full-axioms.txt") axioms, all allowed"
    else
      fail=1; echo "FAIL    full closure: axioms outside the allowlist (or none parsed); see $WORK/full-outside.txt"
    fi
  else
    fail=1; echo "FAIL    full closure: rocqchk failed; see $WORK/full.log"
  fi
fi

if [ "$CONTROLS" = 1 ]; then
  counts="positive controls passed: $passed of ${#POS[@]}; negative controls refused as claimed: $refused of ${#NEG[@]}; instance controls as claimed: $instances of ${#INST[@]}"
  [ "$passed" -eq "${#POS[@]}" ] && [ "$refused" -eq "${#NEG[@]}" ] && [ "$instances" -eq "${#INST[@]}" ] || fail=1
fi
case "$PART" in
  "") echo "$counts; mutation controls: $mutations" ;;
  build+controls) echo "part $PART: $counts" ;;
  *) echo "part $PART: mutation controls: $mutations" ;;
esac
[ "$fail" = 0 ] && echo "check.sh: all controls behave" || echo "check.sh: FAILED (work files kept in $WORK)"
exit "$fail"
