set -euo pipefail
# fail closed: the parts this run planned are checked here, as they are today.  A unit of the plan's `cluster` is
# the one this run cannot check that way: no hosted job can check it in the time it may run (pack.cluster_units),
# so when the markers do not stand, a merge queue group whose plan holds one fails here, before any check job
# starts, and a queued pull request's run leaves each to that group, which needs a marker for it before it merges.
LANE="A merger runs it from its issue pod, under the merger's rules in .legion/roles/merger.md."
# Where such a unit's verdict comes from, in `cluster_skipped` and in its line: the marker the queue check posts,
# or, for a change no marker can cover -- one that changes a path a check reads, or that moves keys.checker -- the
# deferred check of the migration pin, the one route such a change has through the merge queue.  That route holds
# where the base's dev/stream/data/corpus-checks.tsv records a pass of each planned part at its key (the DEFERRED
# branch below); where the base lists that table and it does not, the pin defers nothing.
PIN="a deferred check in tools/oft/migration-pin.yaml"
# This run's kind (`group`, `queued` for a pull request a merge queue checks after this run, else empty), the
# units of the plan's `cluster`, one per line, and the pull request this group's branch names: each is read below,
# and until then a refusal is as it is today, with no unit of the cluster to name and nothing left to a group.
kind='' cluster='' last=''
# An older pr.yml runs this copy of the script from the head, so a name its `env:` does not set gets its default
# here: QUEUED false (no merge queue after this run), and PLANNED_UNITS empty.
: "${QUEUED:=false}" "${PLANNED_UNITS=}"
no() {
  echo "the checks run here: $1"
  # The pull request a unit of `cluster` is measured again at: the one the reason names, when it opens with one
  # (each marker read and each key comparison names the entry at fault), else the one this group's branch names,
  # which is a pull request's run's own.
  local who="$last" route command unit line heading='' skipped='' count=0
  case "$1" in "pull request "[0-9]*) who=${1#pull request }; who=${who%%[!0-9]*} ;; esac
  if [ "${2-}" = pin ]; then
    route="$PIN"
    command="Its route is $PIN (check: deferred, tree and check_of_record), which holds where the base's"
    command="$command dev/stream/data/corpus-checks.tsv records a pass of each planned part at its key"
  else
    route="ossv-queue-check $who"
    command="Run $route"
    [ "$kind" != group ] || command="$command and enqueue again"
  fi
  # a unit of `cluster` is named only where this run leaves it to a merge queue group: in every other run it is
  # checked here, as it is today
  if [ "$kind" = group ] || [ "$kind" = queued ]; then
    while IFS= read -r unit; do
      [ -n "$unit" ] || continue
      count=$((count + 1))
      line="build cluster: $unit is not covered: $1. $command. $LANE"
      if [ "$kind" = group ]; then
        echo "::error::$line"
      else
        echo "$line"
      fi
      if [ -z "$heading" ]; then
        echo "### the build cluster's units, which no check job of this run checks" >> "$GITHUB_STEP_SUMMARY"
        heading=1
      fi
      echo "- $line" >> "$GITHUB_STEP_SUMMARY"
      skipped="$skipped$unit"$'\t'"$route"$'\n'
    done <<< "$cluster"
  fi
  if [ "$kind" = group ] && [ -n "$skipped" ]; then
    echo "::error::$count unit(s) of the plan's cluster, which no hosted job can check in the time it may run,"\
      "have no marker that covers them: this group starts no check job"
    exit 1
  fi
  local units="$PLANNED_UNITS"
  if [ -n "$skipped" ]; then
    # The units of `cluster` leave the plan, by the base's tools (plan.drop_units): a job left with no unit goes,
    # so none starts for them, and the drafts step lists no binary for them.  A drop that fails leaves the plan as
    # it was, and they are checked here, as they are today.
    cut -f1 <<< "$skipped" > "$RUNNER_TEMP/vm-drop.txt"
    if PYTHONPATH=base/tools python -m oft plan-drop --plan "$RUNNER_TEMP/plan.json" \
        --units "$RUNNER_TEMP/vm-drop.txt" > "$RUNNER_TEMP/vm-plan.json"; then
      mv "$RUNNER_TEMP/vm-plan.json" "$RUNNER_TEMP/plan.json"
      units=$(jq '.units | length' "$RUNNER_TEMP/plan.json") || units="$PLANNED_UNITS"
    else
      echo "::warning::the units of the plan's cluster cannot be taken out of the plan: they are checked here"
      skipped=
    fi
  fi
  if [ -n "$skipped" ]; then
    # in the log, never in GITHUB_OUTPUT: the runner reads each line there as an output, and fails the step on
    # a line that is none
    echo "::notice::$count unit(s) of the plan's cluster that no marker covers are left to the merge queue"\
      "group, which checks them with a marker: no check job of this run checks them"
  fi
  { echo "units=$units"; echo "checked_elsewhere=false"
    if [ -n "$skipped" ]; then
      # one `<unit><TAB><route>` line each, as a value of several lines: no line is the delimiter, since each
      # starts with a unit's name
      echo "cluster_skipped<<end-of-cluster-skipped"
      printf '%s' "$skipped"
      echo "end-of-cluster-skipped"
    else
      echo "cluster_skipped="
    fi
  } >> "$GITHUB_OUTPUT"
  exit 0
}
# a check of record outside this run checked the planned parts: the step answers true with the note $1, units=0 and
# no unit of the cluster left to a group (cluster_skipped empty), and says so in its summary, under the heading "no
# part is checked here: $2" with the line $3, and in a notice of the other arguments, joined by blanks as echo joins
# them.  An empty plan file leaves the drafts step plan=[] and draft_legs=[], so no check job and no fetch-drafts leg
# (whose token has contents: write) has a group to start.
elsewhere() {
  { echo "units=0"; echo "checked_elsewhere=true"; echo "checked_elsewhere_note=$1"
    echo "cluster_skipped="; } >> "$GITHUB_OUTPUT"
  : > "$RUNNER_TEMP/plan.json"
  echo "::notice::$4" "${@:5}"
  { echo "### no part is checked here: $2"
    echo "$3"; } >> "$GITHUB_STEP_SUMMARY"
  exit 0
}
if [ "$DEFERRED" = true ]; then
  # The tree the base pins with a deferred check (the plan step).  What the pin defers is the check jobs, not the
  # rules that judged the tree, so it holds whichever tools the plan step named.  Its check_of_record is one line
  # a person wrote.  What defers the planned parts depends on the base's tree:
  #  * It lists no dev/stream/data/corpus-checks.tsv (theorem-labs/oss-verify-proofs, whose release cut removes
  #    dev/stream/): a deferred pin with a check_of_record line defers on that line.  The code owner's approval of the
  #    pull request that sets the pin is the safeguard there.
  #  * It lists the table (the internal repository): a check of record written as prose is not a check of record (the
  #    stream lead, 2026-11-07, on how internal verdicts are read), so that line alone defers nothing.  The deferral
  #    holds on rows a check verified: each part the plan marks for checking is a unit's build, and the base's table,
  #    rule 8's table, holds a `pass` row for that unit at the key the plan gives the part here, among the rows the
  #    corpus_rows job recomputed before they merged (the key at the row's commit, by that commit's own tools, and
  #    the build-cluster job's outputs read as the row's result; below).  From #3984 on, the corpus_rows check also
  #    reads the job's tree-common.tar.gz and the unit's project piece to their last member and holds every file each
  #    carries to the run_commit's -- rule 8a's own file check; a row merged before #3984 was recomputed by the
  #    archives' pax header alone, not their files.  A key holds everything that part's check reads, so an equal key
  #    says the row's pass is a pass of this tree's part.  Anything else defers nothing: the parts go on below as any
  #    other change's do.
  #  * A table the tree lists and the checkout lacks (a sparse checkout), or a tree git cannot read, defers nothing.
  # Where the deferral holds, this step empties the plan file, so it answers units=0 and leaves no unit of the cluster
  # to a group.
  [ -n "$CHECK_OF_RECORD" ] || { echo "::error::a deferred check with no check of record"; exit 1; }
  # Whether the base's tree lists the table, read with git ls-tree and not with a file test, so that a table the tree
  # lists and a sparse checkout lacks is a refusal below, never a deferral.  A tree git cannot read is a refusal too.
  listed=$(git -C base ls-tree HEAD -- dev/stream/data/corpus-checks.tsv) || listed=unreadable
  if [ -z "$listed" ]; then
    # The base's tree lists no table: there is no row a check of record could be, so the pin's own line defers the
    # planned parts.  The code owner's approval of the pull request that set the pin is the safeguard here.
    note="the base's tree lists no dev/stream/data/corpus-checks.tsv, so the migration pin's line is the deferral"
    note="$note (the migration pin's check of record: $CHECK_OF_RECORD)"
    elsewhere "$note" "the tree the base pins for a deferred check" "$note" \
      "the tree the base pins for a deferred check, and the base lists no corpus check table: no check" \
      "job runs here; $note"
  fi
  # The base's tree lists the table, or cannot be read: the rows below, or nothing.
  # Only a row the corpus_rows job recomputed counts, and that job came with #2636: every row the table held when
  # that pull request merged was written before it (4,346 rows, 4,344 of them `pass`), and no tool ever read them
  # back.  A row after them was recomputed when its pull request merged, and that job refuses a change to a row the
  # base has, so the rows the table held then stay its first rows.  So the table must begin with exactly those rows,
  # and only the rows after them are read.  The two constants below name those rows: their count, and the sha256 of
  # their cells as pack.table_lines gives them, each row's cells joined by tabs and ended by a newline, in table
  # order, as UTF-8 (hashlib.sha256("".join("\t".join(cells) + "\n" for cells in rows).encode("utf-8"))).  A table
  # that cannot be read defers nothing.
  before_job_rows=4346
  before_job_sha256=ca15cf5704b2638bfb79046f6c72faa49f6cfdb79acabd7771e2f431beaa4d00
  if [ "$listed" = unreadable ]; then
    corpus="no the base's tree cannot be read for its corpus check table"
  else
    corpus=$(PYTHONPATH=base/tools python -c 'import hashlib, json, os, sys
from oft import pack
plan_file, table, count, sha256 = sys.argv[1:]
count = int(count)
COLUMNS = ("run", "run_commit", "unit", "key", "job", "result")
def no(why):
    print("no " + why)
    sys.exit(0)
if not os.path.isfile(table):
    no("the base has no " + table[len("base/"):])
with open(table, encoding="utf-8") as f:
    rows = [cells for _line, cells in pack.table_lines(f.read(), COLUMNS, table) if cells]
first = "".join("\t".join(cells) + "\n" for cells in rows[:count])
if len(rows) < count or hashlib.sha256(first.encode("utf-8")).hexdigest() != sha256:
    no("the base table does not begin with the %d row(s) it held at the commit that added the corpus_rows job (#2636)"
       % count)
passed, old = {}, {(unit, key) for _run, _commit, unit, key, _job, result in rows[:count] if result == "pass"}
for run, _commit, unit, key, _job, result in rows[count:]:
    if result == "pass":
        passed.setdefault((unit, key), set()).add(run)
with open(plan_file, encoding="utf-8") as f:
    text = f.read()
parts = [p for p in json.loads(text).get("parts", []) if p.get("check")] if text.strip() else []
if not parts:
    no("the plan marks no part to check")
other = sorted({p["part"] for p in parts} - {"build"})
if other:
    no("the plan marks %s to check, which no row of the corpus check table records" % ", ".join(other))
runs = set()
for p in parts:
    found = passed.get((p["unit"], p["key"]))
    if not found:
        no("%s has no pass row at its key here, %s, %s" % (p["unit"], p["key"], "only one from before the corpus_rows "
           "job" if (p["unit"], p["key"]) in old else "among the rows after the corpus_rows job"))
    runs |= found
print("ok %d planned part(s), each with a pass row at its key here, of the run(s) %s"
      % (len(parts), " ".join(sorted(runs))))' "$RUNNER_TEMP/plan.json" base/dev/stream/data/corpus-checks.tsv \
      "$before_job_rows" "$before_job_sha256") \
      || corpus="no the planned parts or the base's corpus check table cannot be read"
  fi
  case "$corpus" in
    ok\ *)
      note="the base's dev/stream/data/corpus-checks.tsv: ${corpus#ok } (the migration pin's check of record:"
      note="$note $CHECK_OF_RECORD)"
      elsewhere "$note" "the tree the base pins for a deferred check" "$note" \
        "the tree the base pins for a deferred check: no check job runs here; $note" ;;
  esac
  echo "::warning::the base pins this tree for a deferred check, which defers nothing: ${corpus#no }. Where the"\
    "base's tree lists dev/stream/data/corpus-checks.tsv, the check of record is a pass row of each planned part"\
    "at its key there, and not the pin's own line"
fi
# A run with a half on the build service asks for every unit (the plan step's halves.json), and VM
# evidence decides no unit of it: only a plan by key, its halves all on the runner, reads that evidence below.  Halves
# that cannot be read count as a half on the service.
halves="$RUNNER_TEMP/halves.json"
if [ -e "$halves" ] && ! jq -e 'all(.route == "runner")' "$halves" > /dev/null 2>&1; then
  no "a half of this run is on the build service, which asks for every unit"
fi
case "$GITHUB_EVENT_NAME" in
  merge_group)
    # the group's last entry, the one a failure here takes out, read from the queue branch: `no` names it for a
    # unit of the cluster, so it is read before anything can refuse for one
    case "$REF_NAME" in
      gh-readonly-queue/*/pr-*-"$BASE") last="${REF_NAME##*/pr-}"; last="${last%-"$BASE"}" ;;
      *) no "the queue branch $REF_NAME does not name this group's base $BASE" ;;
    esac
    case "$last" in ''|*[!0-9]*) no "the queue branch $REF_NAME names no pull request" ;; esac
    kind=group ;;
  pull_request)
    # a draft's check waits until it is ready for review, and required reads it as a draft first: unchanged
    [ "$HOLD" != draft ] || no "a draft"
    case "$PR" in ''|*[!0-9]*) no "no pull request number" ;; esac
    [[ "$PR_HEAD" =~ ^[0-9a-f]{40}$ ]] || no "the event gave no head commit for pull request $PR"
    # the tree the plan keyed is the merge commit checked out in head/, so it must merge that very head: its
    # second parent, read from the commit itself as the base step reads its first (a clone one commit deep
    # gives HEAD no parents to rev-parse)
    merged=$(git -C head cat-file -p HEAD | sed -n 's/^parent //p' | sed -n 2p) || merged=
    [ "$merged" = "$PR_HEAD" ] || \
      no "this run's merge commit merges ${merged:-no second parent}, not the event's head $PR_HEAD"
    last="$PR"
    # a merge queue checks this pull request after this run, so a unit of the cluster it does not check is the
    # group's to check; with no queue after it (another base, theorem-labs/oss-verify-proofs) every unit stays
    [ "$QUEUED" != true ] || kind=queued ;;
  *) no "neither a pull request nor a merge queue group" ;;
esac
[ -s "$RUNNER_TEMP/plan.json" ] || no "the plan left no parts to read"
# The plan's `cluster`: each planned unit that pack.cluster_units names, which no hosted job can check in the time
# it may run.  A plan with no `cluster`, which tools older than that rule write, names none, so this run is as it
# is today: no unit leaves the plan, and the job does not fail for a long unit.
cluster=$(jq -r '(.cluster // {}) | keys_unsorted[]' "$RUNNER_TEMP/plan.json") || no "the plan cannot be read"
[ -z "$cluster" ] || echo "the plan's cluster, which no hosted job can check: $(tr '\n' ' ' <<< "$cluster")"
[ "$ROUTED" = true ] || no "no base to compare with"
[ -s "$RUNNER_TEMP/changed.txt" ] || no "no changed path read from the change's diff"
# the paths, by the base's tools (plan.py, which keys.NOT_THE_CHECKER leaves out of every key)
PYTHONPATH=base/tools python -c 'import sys; from oft import plan
for path in plan.paths_a_check_reads(open(sys.argv[1]).read().split("\n")): print(path)' \
  "$RUNNER_TEMP/changed.txt" > "$RUNNER_TEMP/vm-paths.txt" || no "the change's paths cannot be read"
if [ -s "$RUNNER_TEMP/vm-paths.txt" ]; then
  # no marker can cover such a change, so the route a unit of the cluster keeps is the migration pin
  first_path=$(head -n 1 "$RUNNER_TEMP/vm-paths.txt")
  no "$(wc -l < "$RUNNER_TEMP/vm-paths.txt") changed path(s) a check reads, the first $first_path" pin
fi
# keys.checker of this tree and of its base, by the base's tools from the checkout the plan keyed: the id every
# marker must name, so that a key computed with other tools than the run used cannot stand for that run (the OSS
# Verify lead, 2026-11-06 18:10Z), and the id a change may not move.
checker_of() {
  PYTHONPATH=base/tools python -c 'import sys; from oft import keys
print(keys.checker("head", sys.argv[1]))' "$1"
}
group_checker=$(checker_of HEAD) || no "the checker of this tree cannot be read"
base_checker=$(checker_of "$BASE") || no "the checker of its base $BASE cannot be read"
echo "the checker of the tree this run checks: $group_checker"
echo "the checker of its base $BASE: $base_checker"
if [ "$group_checker" != "$base_checker" ]; then
  # A change that moves keys.checker is judged by no marker: a marker names the checker its check of record ran,
  # which is the change's own, and a change is not judged by its own checker (today's migration-pin route).  The path
  # rule above catches almost every such change, since keys.checker reads files of tools/ that the rule counts; this
  # comparison catches the rest, such as a change of tools/oft/templates/.gitattributes alone, which
  # keys.not_the_checker names but whose attributes reach proof-dune.tmpl and harness-dune.tmpl.
  moved="the change moves keys.checker from ${base_checker:0:12} to ${group_checker:0:12}"
  no "$moved, so no marker can stand for it" pin
fi
if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
  # a pull request's run: the pull request itself, for the head this run's merge commit merges
  prs="$PR" of="pull request $PR"
else
  # the pull requests of the group: the queue branch's own, and one per commit from the base to this commit
  gh api "repos/$GITHUB_REPOSITORY/compare/$BASE...$GROUP_HEAD" > "$RUNNER_TEMP/vm-compare.json" \
    || no "the group's commits cannot be read"
  jq -e 'type == "object" and (.commits | type) == "array"' "$RUNNER_TEMP/vm-compare.json" > /dev/null 2>&1 \
    || no "the compare of this group is no commit list"
  total=$(jq -r '.total_commits // ""' "$RUNNER_TEMP/vm-compare.json")
  read_commits=$(jq -r '.commits | length' "$RUNNER_TEMP/vm-compare.json")
  case "$total" in ''|*[!0-9]*) no "the compare of $BASE with this commit gave no count" ;; esac
  [ "$total" = "$read_commits" ] || \
    no "the group has $total commit(s) and one page of the compare read $read_commits"
  [ "$total" -gt 0 ] || no "the group has no commit of its own"
  prs=$(jq -r '.commits[].commit.message | split("\n")[0]' "$RUNNER_TEMP/vm-compare.json" \
    | sed -n 's/.*(#\([0-9][0-9]*\))$/\1/p')
  [ "$(grep -c '^[0-9]' <<< "$prs" || true)" = "$total" ] || \
    no "a commit of the group names no pull request at the end of its first line"
  # one pull request per commit, and the queue branch's is the last commit's: a group is one commit per entry
  [ "$(sort -nu <<< "$prs" | grep -c '^[0-9]' || true)" = "$total" ] || \
    no "the group's $total commit(s) name fewer pull requests: $(tr '\n' ' ' <<< "$prs")"
  [ "$(tail -n 1 <<< "$prs")" = "$last" ] || \
    no "the queue branch names pull request $last and the group's last commit names $(tail -n 1 <<< "$prs")"
  prs=$(sort -nu <<< "$prs") of="every pull request of this group"
fi
evidence=
# one `<pull request> <unit> <key>` line per evidence key line: the pull request names whose entry a key
# that differs belongs to, and the two last fields alone are what plan.vm_evidence_keys reads
: > "$RUNNER_TEMP/vm-key-prs.txt"
: > "$RUNNER_TEMP/vm-checkers.txt"
for VM_PR in $prs; do
  if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
    VM_HEAD="$PR_HEAD"
  else
    VM_HEAD=$(gh api "repos/$GITHUB_REPOSITORY/pulls/$VM_PR" --jq '.head.sha') \
      || no "pull request $VM_PR cannot be read"
    [[ "$VM_HEAD" =~ ^[0-9a-f]{40}$ ]] || no "pull request $VM_PR gave no head commit"
  fi
  VM_COMMENTS="issues/$VM_PR/comments" VM_TYPE=IssueComment VM_WHAT="pull request #$VM_PR"
  VM_MODES='["pvc","xh","checklog"]'
  # from `# vm evidence` to its end, required's and release-check.yml's text too, word for word (test_lint)
  # vm evidence
  # The App's VM evidence comment (the queue check's) for the commit VM_HEAD, among the
  # comments at VM_COMMENTS (the REST path of a pull request's comments, issues/<n>/comments, or of a
  # commit's, commits/<sha>/comments): posted by the App (user.type Bot), its first line exactly
  # `<!-- vm-evidence head=<VM_HEAD> mode=<m> -->` for a mode m of the JSON list VM_MODES, and changed
  # since by nobody but the App either (GitHub keeps every editor in userContentEdits, which only GraphQL
  # gives, on a comment of the type VM_TYPE: IssueComment or CommitComment).  VM_WHAT names what was read,
  # for a warning: `pull request #<n>` or `commit <sha>`.  `said` becomes that comment's
  # "(mode): <its url>", its node id, and one `key <unit> <key>` line for each
  # `<!-- vm-evidence-key unit=<project>/<harness> key=<64 hex> -->` line after the marker in it, the
  # unit's build key at the tree its check of record ran on, and one `checker <id>` line for each
  # `<!-- vm-evidence-checker id=<64 hex> -->` line after the marker, the keys.checker of the tree that
  # check of record ran on: a key says nothing about the tools that computed it, so the marker names them,
  # and a marker with no such line, with more than one, or with another id than this tree's is refused
  # where the keys are read (plan.vm_evidence_checker for a pull request's or a group's, and
  # plan.vm_evidence_units for the commit marker a release check reads).
  # Of the comments
  # that carry the marker the newest answers, since a later run of the queue check posts a later comment:
  # jq -s hands one jq program every page at once, so `last` is the newest of all pages, not of each;
  # a CLI older than 2.48, such as runner_2cpu's, has no --slurp, and the CLI refuses --slurp with
  # its own --jq, so the pages go through jq here, with HEAD_SHA exported and VM_MODES as $modes.
  # A marker for another commit, by anyone else, or not on the first line counts for nothing, and so does
  # a comment anyone else changed and a read that fails: `said` is empty then.  What is checked is the
  # comment, not the VM check it reports.
  # shellcheck disable=SC2016  # a jq program: $lines, $mode and $modes are jq's, not the shell's
  said="$(export HEAD_SHA="$VM_HEAD"
    gh api --paginate "repos/$GITHUB_REPOSITORY/$VM_COMMENTS?per_page=100" \
      | jq -s -r --argjson modes "$VM_MODES" '
    [ .[][] | select(.user.login == env.VM_EVIDENCE_BY and .user.type == "Bot")
      | (.body | split("\n")) as $lines
      | first($modes[]
              | select($lines[0] == "<!-- vm-evidence head=\(env.HEAD_SHA) mode=\(.) -->")) as $mode
      | {mode: $mode, url: .html_url, node: .node_id,
         keys: [$lines[1:][]
                | capture("^<!-- vm-evidence-key unit=(?<unit>[^ ]+) key=(?<key>[0-9a-f]{64}) -->$")],
         checker: [$lines[1:][]
                   | capture("^<!-- vm-evidence-checker id=(?<id>[0-9a-f]{64}) -->$").id]}
    ] | last // empty
    | "(\(.mode)): \(.url)", "node \(.node)", (.keys[] | "key \(.unit) \(.key)"),
      (.checker[] | "checker \(.)")')" || said=
  if [ -n "$said" ]; then
    # The comment's author and every editor of it are the App: GraphQL names an App `Bot` and gives its
    # login without the `[bot]` REST appends, so the author must be a Bot whose login and `[bot]` is
    # VM_EVIDENCE_BY and every editor a Bot of that same login.  An edit list that is no list, more edits
    # than this one page holds, and a read that fails all count as a stranger; a read that fails says so
    # with the error, since a token refused this field would otherwise look like a comment someone changed.
    err="$(mktemp)"   # the read's stderr, apart from its answer: a warning on success must not change it
    # shellcheck disable=SC2016  # a GraphQL query: $id is GraphQL's, not the shell's
    strangers="$(gh api graphql -f query='query($id: ID!) { node(id: $id) { ... on '"$VM_TYPE"' {
        author { __typename login }
        userContentEdits(first: 100) { totalCount nodes { editor { __typename login } } } } } }' \
      -F id="$(sed -n 's/^node //p' <<< "$said" | head -n 1)" \
      --jq '.data.node as $c | ($c.author.login // "") as $who
            | [ (if $c.author.__typename == "Bot" and ($who + "[bot]") == env.VM_EVIDENCE_BY
                 then 0 else 1 end),
                (if ($c.userContentEdits.nodes | type) == "array" then 0 else 1 end),
                (if ($c.userContentEdits.totalCount // 0) > 100 then 1 else 0 end),
                ([$c.userContentEdits.nodes[]?
                  | select(.editor.__typename != "Bot" or (.editor.login // "") != $who)] | length)
             ] | add' 2> "$err")" \
     || { echo "::warning::the editors of $VM_WHAT's evidence comment cannot be read:"\
            "$(tr '\r\n' '  ' < "$err")"; strangers=unread; }
    rm -f "$err"
    [ "$strangers" = 0 ] || said=
  fi
  # end of vm evidence
  [ -n "$said" ] || \
    no "pull request $VM_PR has no VM evidence comment for its head $VM_HEAD (or its comments cannot be read)"
  { grep '^key ' <<< "$said" || [ $? -eq 1 ]; } | sed "s/^key /$VM_PR /" >> "$RUNNER_TEMP/vm-key-prs.txt"
  # one `<pull request> <id>...` line per pull request, with the checker ids its marker named, however
  # many that is: none and more than one are refusals of their own (plan.vm_evidence_checker).  The read
  # is its own command, not a substitution inside printf, whose status would hide a read that failed
  # part way and leave one id of two.
  checker_ids=$({ grep '^checker ' <<< "$said" || [ $? -eq 1 ]; } | sed 's/^checker //' | tr '\n' ' ') \
    || no "pull request $VM_PR's evidence comment cannot be read for the checker ids it names"
  printf '%s\n' "$VM_PR $checker_ids" >> "$RUNNER_TEMP/vm-checkers.txt"
  evidence="${evidence:+$evidence, }#$VM_PR $VM_HEAD $(head -n 1 <<< "$said")"
done
cut -d' ' -f2,3 "$RUNNER_TEMP/vm-key-prs.txt" > "$RUNNER_TEMP/vm-keys.txt"
# A unit whose pull request's evidence recorded another key: the comment is the App's (above) and was
# measured on another tree, so a check here would measure a tree its owner never measured, and would hold
# every entry behind it meanwhile.  That entry leaves the queue instead: a group that fails takes out the
# entry its branch names and no other (GitHub, "Managing a merge queue"), so this group may fail for its
# own last entry alone; an earlier entry's stale key leaves this group its checks, and the group its own
# branch names takes it out.  Only a unit one pull request recorded, under one key, answers here: a unit
# two pull requests recorded, or one recorded under two keys, is left to the key comparison below.
stale=$(PYTHONPATH=base/tools python -c 'import json, sys; from oft import plan
recorded = {}
for line in open(sys.argv[2]):
    number, unit, key = line.split()
    recorded.setdefault(unit, set()).add((number, key))
for part in json.load(open(sys.argv[1])).get("parts", []):
    if not part.get("check") or part.get("part") != "build":
        continue
    rows = recorded.get(part["unit"], set())
    if len(rows) != 1:
        continue
    (number, was), = rows
    if was != part["key"] and not plan.rulings_allow(part["components"], was):
        print(number, part["unit"], was, part["key"])' \
  "$RUNNER_TEMP/plan.json" "$RUNNER_TEMP/vm-key-prs.txt") \
  || no "the planned parts' keys cannot be read"
if [ -n "$stale" ]; then
  # only the shape this step prints answers, as the verdict below takes only its two words: anything
  # else is a reading that did not happen, and the checks run here
  while read -r line; do
    [[ "$line" =~ ^[0-9]+\ [^\ ]+\ [0-9a-f]{64}\ [0-9a-f]{64}$ ]] \
      || no "a key that differs was not read as one pull request, one unit and two keys: $line"
  done <<< "$stale"
  # A pull request's run: its evidence was measured on another tree (its head moved after that check, or
  # something the check reads moved on the base), so the check runs here, on this run's tree
  if [ "$GITHUB_EVENT_NAME" = pull_request ]; then
    read -r stale_pr stale_unit stale_was stale_key <<< "$(head -n 1 <<< "$stale")"
    stale_said="pull request $stale_pr's VM evidence recorded key $stale_was for $stale_unit"
    no "$stale_said and this run's key for it is $stale_key"
  fi
  # the last entry's own, if it has one: that is the entry a failure here takes out
  own=$(awk -v last="$last" '$1 == last { print; exit }' <<< "$stale")
  read -r stale_pr stale_unit stale_was stale_key <<< "${own:-$(head -n 1 <<< "$stale")}"
  stale_said="pull request $stale_pr's VM evidence recorded key $stale_was for $stale_unit and this"
  stale_said="$stale_said group's key for it is $stale_key"
  if [ -n "$own" ]; then
    echo "::error::$stale_said: this entry leaves the merge queue, for its owner to measure"\
      "$stale_unit again at its new head and queue it again"
    echo "### this entry leaves the merge queue: $stale_said" >> "$GITHUB_STEP_SUMMARY"
    exit 1
  fi
  stale_said="$stale_said, and pull request $stale_pr is not this group's last entry $last, the one a failure"
  no "$stale_said here would take out"
fi
# every planned part is a unit's build, with the key its check of record ran on (plan.vm_evidence_keys)
verdict=$(PYTHONPATH=base/tools python -c 'import json, sys; from oft import plan
ok, why = plan.vm_evidence_keys(json.load(open(sys.argv[1])).get("parts", []),
                                open(sys.argv[2]).read().splitlines(), sys.argv[3],
                                open(sys.argv[4]).read().splitlines())
print(("ok " if ok else "no ") + why)' "$RUNNER_TEMP/plan.json" "$RUNNER_TEMP/vm-keys.txt" \
  "$group_checker" "$RUNNER_TEMP/vm-checkers.txt") \
  || no "the planned parts' keys cannot be read"
case "$verdict" in
  ok\ *) echo "${verdict#ok }" ;;
  no\ *) no "${verdict#no }" ;;
  *) no "the planned parts' keys were not read ($verdict)" ;;
esac
elsewhere "the queue check's VM evidence, each planned part's key equal to its check of record's: $evidence" \
  "$of was checked on a VM, at a tree with these parts' keys" "The evidence: $evidence" \
  "$of was checked on a VM, at a tree with these parts' keys: no check job runs here; the evidence: $evidence"
