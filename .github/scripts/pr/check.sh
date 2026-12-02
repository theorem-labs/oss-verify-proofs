set -euo pipefail
# oft check keeps each build's dune and rocq logs in its temporary folder (oft-check-*), and a failed build's
# message names only that log ("does not compile (see PATH)"), which went with the container.  So the check runs
# through a docker of this step's: a `docker run` that mounts a writable /work (a unit's view) gets
# CHECK_LOGS/tmp, mounted at /oft-check-logs, as its temporary folder, and when that container exits, every
# file there but the logs (*.log) is removed, and every symbolic link with them: the build writes that folder
# itself, and this job's artifact step uploads check-logs/**/*.log with actions/upload-artifact, which follows
# a link (search.ts: `followSymbolicLinks: true`, and its filter is `fs.stat`, not `lstat`), so a `*.log` link
# a failing build leaves would carry the bytes of any file of this runner -- ~/.docker/config.json, which the
# ghcr.io login step above writes with this job's token, among them -- to everyone who can read the pull
# request's artifacts.  Any other call goes to docker as it is.
# After such a container exits 0, and before that removal, the wrapper runs CHECK_LOGS.after-run, when it
# is a regular file and executable, with two arguments: the unit's view (the host folder mounted at /work)
# and CHECK_LOGS/tmp.  It is for another step of the job that reads a unit's view and its container's
# temporary folder after a check that passed, before the files there are removed: in a merge group, the
# hook of OSSV-464 packs the unit's compiled files.  The file must be outside the folders this
# step deletes and makes again (so it is beside CHECK_LOGS and CHECK_LOGS.bin, not in them) and outside
# every container's mounts, so that no build can write it.  Its exit status counts for nothing: the wrapper
# still removes the files and exits with the container's status.
# What check-units.sh prints on its standard output and standard error -- its own lines and its containers',
# so all that a proof's build and its checks print -- goes to CHECK_LOGS/check-units.log, not to this step's
# log: the runner reads a line of a step's output that starts with :: (after white space) as a workflow
# command, and a proof decides part of what its build prints.  Once check-units.sh has exited, the step draws
# a random token, sends its own standard error to CHECK_LOGS/step-errors.txt, and sets an EXIT trap that
# prints, between ::stop-commands:: and that token, the file whole; when the check failed, the notes and the
# excerpt of the errors made below, each as far as it was made; then the step's own errors; each with a line
# break after it when it ends with none, so that the closing line is a line of its own.  The excerpt's grep,
# wc and realpath read folders the build names and can chmod, and an error of theirs names the path, which can
# hold a line break and then a line that starts with ::, so from the token on the step writes to its log from
# the trap alone.  The trap prints on every exit path, a command that fails under `set -e` among them: it
# takes the step's status, turns `set -e` and `set -u` off, points its output at the step's log, and runs
# only cat, head, tail, wc, echo, printf and tests of this step's own files and words, so no command stops
# it before the closing line.  The step saves its log's descriptor in $log before it moves its own standard
# error, and the trap writes to that descriptor.  So it prints to the log also when bash exits inside a block
# whose output goes to a file, as the two blocks below that make the notes and the excerpt do: bash runs the
# trap with the redirection of such a block still in force.  The step exits with check-units.sh's status on
# the normal path, and with the failing command's status under `set -e`.  On a cancel the runner sends bash
# SIGINT, then SIGTERM, then kills the process tree (actions/runner, src/Runner.Sdk/ProcessInvoker.cs).  The
# trap runs on the SIGINT and on the SIGTERM.  A SIGINT that comes while bash waits for a command can let the
# step go on to its own end, with its own status; otherwise bash ends after the trap with status 130 on a
# SIGINT and 143 on a SIGTERM, whatever `exit` says.  A SIGTERM that comes while the trap runs ends bash
# before the closing line, and the runner then keeps its commands stopped to the end of this step, which
# fails safe.  After the kill no trap runs.  A cancel while check-units.sh runs prints nothing here, as the
# trap is set only after it exits; its output is in the check-logs-* artifact.  Nothing
# check-units.sh printed can hold the token, which did not exist yet.  The file is printed whole, so the log
# keeps each line its readers read: the proves lines that the check-of-record tool under dev/stream/bin/
# reads, the proves lines and the `oft check:` count line that the lane's merge-pr.sh reads, the FAIL and
# error lines that its watch-fail.sh reads, and what tools/oft/tests/test_check_logs.py reads.  GitHub prints
# this run text in the job's log too, so no line of it holds the count text that merge-pr.sh's gate matches.
# Under the base's digest pin the tools the plan job names are the checked change's own, so check-units.sh is
# then itself that change's code, running on this host: the guard holds its standard streams and its
# containers', and nothing more (OSSV-832's Design point 8 names that case; OSSV-909, which made this guard,
# claims no rule for it).
# check-units.sh is not changed for this: it is the checker (keys.NOT_THE_CHECKER), whose ids are in every
# unit's key.
: "${CHECK_LOGS:?}"
rm -rf -- "$CHECK_LOGS" "$CHECK_LOGS.bin"
mkdir -p -- "$CHECK_LOGS/tmp" "$CHECK_LOGS.bin"
CHECK_LOGS_DOCKER="$(command -v docker)" || { echo "::error::no docker on PATH"; exit 1; }
export CHECK_LOGS_DOCKER
cat > "$CHECK_LOGS.bin/docker" <<'EOF'
#!/bin/bash
: "${CHECK_LOGS:?}" "${CHECK_LOGS_DOCKER:?}"
if [ "${1:-}" = run ]; then
  prev=
  for a in "$@"; do
    if [ "$prev" = -v ] && [[ "$a" == *:/work ]]; then
      shift
      rc=0
      "$CHECK_LOGS_DOCKER" run -v "$CHECK_LOGS/tmp:/oft-check-logs" -e TMPDIR=/oft-check-logs "$@" || rc=$?
      if [ "$rc" -eq 0 ] && [ -f "$CHECK_LOGS.after-run" ] && [ -x "$CHECK_LOGS.after-run" ]; then
        "$CHECK_LOGS.after-run" "${a%:/work}" "$CHECK_LOGS/tmp" || true
      fi
      find "$CHECK_LOGS/tmp" \( -type l -o -type f ! -name '*.log' \) -delete
      find "$CHECK_LOGS/tmp" -mindepth 1 -type d -empty -delete
      exit "$rc"
    fi
    prev=$a
  done
fi
exec "$CHECK_LOGS_DOCKER" "$@"
EOF
chmod +x "$CHECK_LOGS.bin/docker"
rc=0
PATH="$CHECK_LOGS.bin:$PATH" bash "$TOOLS/oft/ci/check-units.sh" > "$CHECK_LOGS/check-units.log" 2>&1 || rc=$?
token="$(openssl rand -hex 16)"
exec {log}>&1 2> "$CHECK_LOGS/step-errors.txt"
# a line break after the text of the file $1 when it ends with none, so that what follows it starts a line
# shellcheck disable=SC2329  # only the guard below calls it
line_end() {
  [ ! -s "$1" ] || [ "$(tail -c 1 -- "$1" | wc -l)" -eq 1 ] || printf '\n'
}
# the guard, on every exit path from here on; the status is taken first, as `set` resets it, and its output
# goes to the step's log ($log), whatever redirection was in force where bash exited
# shellcheck disable=SC2329  # guard runs from the EXIT trap below, which shellcheck does not follow
guard() {
  status=$?
  set +eu
  exec >&"$log"
  echo "::stop-commands::$token"
  cat -- "$CHECK_LOGS/check-units.log"
  line_end "$CHECK_LOGS/check-units.log"
  if [ "$rc" -ne 0 ]; then
    [ ! -e "$CHECK_LOGS/notes.txt" ] || cat -- "$CHECK_LOGS/notes.txt"
    if [ -e "$CHECK_LOGS/errors.txt" ]; then
      printf '%s\n' "== the first errors of the logs the failures name; the whole logs are this job's artifact check-logs-*"
      head -c 8000 -- "$CHECK_LOGS/errors.txt"
      size="$(wc -c < "$CHECK_LOGS/errors.txt")"
      # the excerpt's cut can fall inside a line: then a line break goes after it
      [ "$size" -eq 0 ] || [ "$(head -c 8000 -- "$CHECK_LOGS/errors.txt" | tail -c 1 | wc -l)" -eq 1 ] \
        || printf '\n'
      [ "$size" -le 8000 ] || printf '== cut at 8000 of %d bytes\n' "$size"
    fi
  fi
  cat -- "$CHECK_LOGS/step-errors.txt"
  line_end "$CHECK_LOGS/step-errors.txt"
  echo "::$token::"
  exit "$status"
}
trap guard EXIT
if [ "$rc" -ne 0 ]; then
  # The Rocq error can sit 140k lines up a 362k-line dune log.  Of each log a failure names (`(see PATH)`), or,
  # when none it names is here, of each log that holds an `Error` line: the first 40 `File ..., line N` and
  # `Error` blocks, with 5 lines of context, as the stream's check-pod tool prints them; 8,000 bytes in all.
  # A Rocq error is a `File "...", line N, characters ...:` line and an `Error: ...` line under it, and a dune
  # log holds many warnings of the same `File` form: in a proof library's log on the check runner, warnings
  # filled the 8,000 bytes 32,000 lines before its one error.  So in a log that holds an `Error` line, the
  # first 40 of those lines are printed, each with the 6 lines above it (its `File` line among them) and the 5
  # below; a log with none gets the check-pod tool's `File` and `Error` lines.
  # The path is taken only from a `^FAIL ` line, which oft check itself writes (tools/oft/check.py), never
  # from free text: a proof controls part of its own error message, so an unanchored read would let it name
  # any file of this runner to be printed here.  A path that is not under /oft-check-logs/, or that holds a
  # `..` segment, is refused in one line and not read (OSSV-366).  A build writes its own logs: /oft-check-logs
  # is the TMPDIR of the container the check runs in, so a `*.log` the build leaves there can be a symbolic
  # link to any file of this runner, which `[ -f ]` would follow.  So a path is read only when it resolves to
  # itself: a regular file, under this run's own log folder, reached through no link.
  # a refusal names a path a build wrote: it goes to notes.txt, which prints inside the guard above
  {
  # the log paths the failures name
  logs=()
  refused=()
  linked=()
  root="$(realpath -e -- "$CHECK_LOGS/tmp")"
  while IFS= read -r p; do
    case "$p" in
      /oft-check-logs/*) rel=${p#/oft-check-logs/} ;;
      *) refused+=("$p"); continue ;;
    esac
    case "/$rel" in
      */../*|*/..) refused+=("$p"); continue ;;
    esac
    held="$CHECK_LOGS/tmp/$rel"
    # a path this run left nothing at is passed over in silence, as a build whose log is not here
    [ -e "$held" ] || [ -L "$held" ] || continue
    if [ "$(realpath -e -- "$held" 2> /dev/null || true)" != "$root/$rel" ] || [ ! -f "$held" ]; then
      linked+=("$p")
      continue
    fi
    logs+=("$held")
  done < <(grep -E '^FAIL ' -- "$CHECK_LOGS/check-units.log" \
             | grep -oE '\(see [^)]+\)' \
             | sed -E 's|^\(see ||; s|\)$||' | awk '!seen[$0]++' || true)
  for p in ${refused[@]+"${refused[@]}"}; do
    echo "== refused the log path a failure names, it is not a file of this run's log folder: $p"
  done
  for p in ${linked[@]+"${linked[@]}"}; do
    echo "== refused the log path a failure names, it does not resolve to a regular file of this run's own log folder: $p"
  done
  # end of the log paths the failures name
  } > "$CHECK_LOGS/notes.txt"
  if [ "${#logs[@]}" -eq 0 ]; then
    # The build names its own folders, and a folder's name can hold a line break: a list split on lines would
    # read `<folder>\n/any/runner/file.log` as two paths, the second outside this run's log folder.  So the
    # list is NUL-separated, and each path is read only when it resolves to itself, as a named path above is.
    found=()
    mapfile -d '' -t found < <(grep -rlZE --include='*.log' '^Error' -- "$CHECK_LOGS/tmp" | sort -z || true)
    for held in ${found[@]+"${found[@]}"}; do
      rel=${held#"$CHECK_LOGS/tmp/"}
      if [ "$(realpath -e -- "$held" 2> /dev/null || true)" = "$root/$rel" ] && [ -f "$held" ]; then
        logs+=("$held")
      fi
    done
  fi
  for f in "${logs[@]}"; do
    echo "== the first errors of ${f#"$CHECK_LOGS/tmp/"} ($(wc -l < "$f") lines):"
    if grep -qE '^Error' -- "$f"; then
      grep -nE -m 40 -B 6 -A 5 '^Error' -- "$f" || true
    else
      grep -nE -m 40 -C 5 '^File .*, line [0-9]+|^Error' -- "$f" || true
    fi
  done > "$CHECK_LOGS/errors.txt"
fi
exit "$rc"
