set -euo pipefail
# review.lock.yml is what gh-aw v1.4.8 writes from .github/workflows/review.md (`gh aw compile --strict review`) with
# the pinned .github/aw/actions-lock.json.  gh-aw reads actions-lock.json as its cache of the commit SHA of each
# action's tag, writes those SHAs into review.lock.yml, and writes the cache back unchanged: a compile passes any SHA
# that a change writes into both files, so actions-lock.json is held by its sha256 pin below.
# The last step of pr.yml's lint_records job, "generated files equal their rendering", runs the base's copy of this
# script where that copy holds the pin of actions-lock.json (a line that starts `actions_sha256=`), as each copy that
# compiles review.md does, and the head's copy where it holds none, as main's copy before that compile, which rendered
# the other generated files alone.  So the pull request that brings the compile runs it on itself, and once main holds
# it, a change cannot move a pin together with the file the pin guards, since the change's own copy of the pin does
# not run.  The step reads the base's copy as text to choose, and runs no code of the change to choose.  A move to
# another gh-aw version or another action SHA changes the pins here in one pull request and the compiled files in the
# next.  The two pull requests merge one right after the other, because between them every other pull request fails
# this check against the new pins.
# The pinned binary compiles a copy of the change's .github/ and .gitattributes, in a git repository of its own, as in
# an author's checkout.  Then each file of the copy must hold the bytes it held before: the two files whole, and no
# other file written or removed.  A check of gh-aw's hash lines alone passes a hand edit of a generated step.  gh-aw
# reads review.md as data.
aw=v1.4.8
aw_sha256=706ecc3eb412d19e0fa4059c87bf8e18c945e61d1e599792697e76886a567826
actions=.github/aw/actions-lock.json
actions_sha256=e86252da2deba75ac0661aee6c2e64f075185b4929fe9db5dd353779c0b48e6d
review=.github/workflows/review.md
outputs=(.github/workflows/review.lock.yml "$actions")
# The step runs this file by its path under base/ or head/, which names the copy that runs.
case $0 in
  base/*) echo "The base's copy of ${0#base/} runs, from $(git -C base rev-parse HEAD)." ;;
  head/*) echo "The head's copy of ${0#head/} runs, from $(git -C head rev-parse HEAD): the base's copy, from" \
               "$(git -C base rev-parse HEAD), holds no pin of $actions, so it does not compile $review." ;;
esac
aw_failed=0 present=
for f in "$review" "${outputs[@]}"; do
  if [ -L "head/$f" ]; then
    echo "::error file=$f::$f is a symbolic link: gh-aw reads and writes it as a file"
    aw_failed=1
  fi
  [ ! -e "head/$f" ] || present=1
done
# actions-lock.json, unless the loop named it as a link, holds the pinned bytes, or no gh-aw compiles
if [ -n "$present" ] && [ ! -L "head/$actions" ]; then
  how=
  if [ ! -f "head/$actions" ]; then
    how="there is no such file"
  elif ! echo "$actions_sha256  head/$actions" | sha256sum --check --strict --status; then
    how="its sha256 is $(sha256sum < "head/$actions" | cut -d' ' -f1)"
  fi
  if [ -n "$how" ]; then
    echo "::error file=$actions::lint-render.sh pins $actions to the sha256 $actions_sha256, and $how: a change of" \
         "an action's SHA, or a move to another gh-aw version, changes the pins in lint-render.sh in one pull request" \
         "and the compiled files in the next"
    aw_failed=1
  fi
fi
if [ -z "$present" ]; then
  echo "no $review, ${outputs[0]} or ${outputs[1]} in this tree: gh-aw compiles nothing"
elif [ "$aw_failed" = 0 ]; then
  bin="$RUNNER_TEMP/gh-aw-$aw"
  if [ ! -e "$bin" ]; then
    # The options of stream-tools-shellcheck.sh's download (its comment says why), and --max-time on each attempt.
    curl --silent --show-error --fail --location \
      --retry 5 --retry-all-errors --retry-delay 2 --retry-max-time 120 --connect-timeout 20 --max-time 300 \
      --output "$bin" "https://github.com/github/gh-aw/releases/download/$aw/linux-amd64"
  fi
  if ! echo "$aw_sha256  $bin" | sha256sum --check --strict --status; then
    echo "::error::$bin is not the pinned gh-aw $aw: its sha256 is $(sha256sum < "$bin" | cut -d' ' -f1), not $aw_sha256"
    exit 1
  fi
  chmod +x "$bin"
  work=$(mktemp -d "$RUNNER_TEMP/review-lock.XXXXXX")
  mkdir "$work/before"
  cp -a head/.github "$work/before/"
  [ ! -e head/.gitattributes ] || cp -a head/.gitattributes "$work/before/"
  cp -a "$work/before" "$work/after"
  git init -q "$work/after"
  if ! (cd "$work/after" && timeout 300 "$bin" compile --strict --no-check-update review); then
    echo "::error file=$review::gh-aw $aw's compile --strict of $review failed"
    aw_failed=1
  else
    rc=0
    diff -rq --no-dereference -x .git "$work/before" "$work/after" > "$work/diff" || rc=$?
    [ "$rc" -le 1 ] || { echo "::error::diff cannot compare the copy before and after gh-aw's compile"; exit 1; }
    while IFS= read -r line; do
      aw_failed=1 how=writes side=after
      case $line in
        "Files $work/before/"*) path=${line#"Files $work/before/"}; path=${path%" and $work/after/"*} ;;
        "Only in $work/"*)
          rest=${line#"Only in $work/"}
          case $rest in before*) side=before how=removes ;; esac
          rest=${rest#"$side"}; dir=${rest%%: *}; dir=${dir#/}; path=${dir:+$dir/}${rest#*: } ;;
        *) echo "::error::gh-aw $aw's compile of $review changes the copy: $line"; continue ;;
      esac
      # a folder on one side alone: each file in it, or the folder when it is empty
      mapfile -t paths < <(cd "$work/$side" && find "./$path" \( ! -type d -o -empty \) | sort)
      for path in "${paths[@]#./}"; do
        case " ${outputs[*]} " in
          *" $path "*) echo "::error file=$path::$path is not what gh-aw $aw writes from $review: run" \
                            "\`gh aw compile --strict review\` with gh-aw $aw and commit what it writes" ;;
          *) echo "::error file=$path::gh-aw $aw's compile of $review $how $path, another file, which it must" \
                  "leave as the tree holds it" ;;
        esac
      done
    done < "$work/diff"
    [ "$aw_failed" = 1 ] || echo "gh-aw $aw, its sha256 $aw_sha256 checked, compiled $review with --strict and" \
                                 "$actions, its sha256 $actions_sha256 checked: ${outputs[0]} and ${outputs[1]} equal" \
                                 "what it wrote, and it wrote no other file"
  fi
  rm -rf "$work"
fi
# The generator runs whatever gh-aw's check found, so that the step reports both; the step fails if either does.
[ -e head/release.yaml ] || { echo "no facts yet: nothing is rendered"; exit "$aw_failed"; }
# A maintainer's change to the tools is rendered with the tools it brings,
# and reviewed; any other change, with the base's.
tools=base/tools
if [ "$KIND" != contributor ] && grep -q '^tools/oft/' "$RUNNER_TEMP/changed.txt"; then
  tools=head/tools
fi
# The shared generated files (tools/oft/paths.py SHARED) are rendered whole, in a checkout or by a release:
# no pull request, merge queue group or push carries them.  Tools older than --skip-shared compare every file.
skip=()
if grep -q -- '"--skip-shared"' "$tools/oft/__main__.py"; then skip=(--skip-shared); fi
PYTHONPATH="$tools" python -m oft --root head generate --check "${skip[@]}"
exit "$aw_failed"
