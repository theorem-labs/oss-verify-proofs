set -euo pipefail
# The subjects.  Two shapes name the package:
#   * `from ossv import` / `from ossv.` / `import ossv` -- the third deliberately loose, because
#     `import ossv_statements` is the flat form of exactly the same dependency and is the defect this
#     step exists for.  `from ossv.` was added on 2026-11-06: the log-search tool of bin/
#     reaches the package as `from ossv.search_log import cli` and had never been a subject,
#     so it had never been run with only src/ on the path;
#   * `"ossv-launch"` -- the five launchers of pyproject.toml's [project.scripts], which hold no import of
#     their own and reach the package through bin/ossv-launch (its header says why).
# bin/ossv-launch itself is no subject and is skipped by neither rule: it is a bootstrap, not a tool, and
# exits 1 by design when run by name.  The five launchers run it, so it is checked five times over.
subjects="$RUNNER_TEMP/deployed-layout-subjects.txt"
: > "$subjects"
for f in bin/*; do
  [ -f "$f" ] || continue
  grep -q 'from ossv import\|from ossv\.\|import ossv\|"ossv-launch"' "$f" || continue
  printf '%s\n' "$f" >> "$subjects"
done
count=$(grep -c . "$subjects" || true)
echo "entry points that name the ossv package: $count"
sed 's/^/  /' "$subjects"
# PYTHONPATH=src: the package importable as `ossv`, and nothing of bin/ on the path beyond the directory
# python itself adds for the script it runs.  `< /dev/null` because the loop's own
# stdin is the worklist: a subject that read stdin would eat the subjects after it and the step would
# report a short list as a pass.  None reads stdin today.
failed=""
while read -r f; do
  if PYTHONPATH=src timeout 60 python "$f" --help < /dev/null > /dev/null 2> "$RUNNER_TEMP/deployed-layout-err.txt"; then
    echo "ok    $f"
  else
    echo "::error::FAILS with only src/ on the path: $f"
    sed 's/^/      /' "$RUNNER_TEMP/deployed-layout-err.txt"
    failed="$failed $f"
  fi
done < "$subjects"
[ -z "$failed" ] || { echo "::error::import with only src/ on the path:$failed"; exit 1; }
echo "all $count entry point(s) import with only src/ on the path"
