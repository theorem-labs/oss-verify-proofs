"""How `oft plan` deals units into check jobs, from the minutes the sweep measured for each unit (sweep-times.tsv).

A check job runs its units one after the other.  A unit whose proof library it builds (for a proof or a list of top
lemmas) can take minutes to hours (no cache: a pull request saves none), while other units take seconds.  Dealt in
name order, the heavy units piled up in a few jobs and those jobs hit the 6-hour limit.  So the units with proof-library
work go first, longest first, each to the job with the least time so far (ties to the lowest index), and then the rest
each to the job with the fewest units.  The result depends only on the units, the set whose proof libraries it builds,
the job count and the two tables, so it is deterministic.

A unit whose proof library it builds gets a job of its own when the sweep measured it above CAP or not at all.  An
unmeasured one counts as longer than any measured one, and never as a middling one: that is what lost shard 29 of
run 42556340137 (2026-11-09).  Its longest unit takes 236 minutes, no table listed it, the packer gave it the
listed median of 41, and the shard reached the 6-hour limit and was cancelled with no result.

The minutes here are the sweep's own, on the 16-core GitHub-hosted runner it runs on.  proof-times.tsv mixes
release-gate measurements with later full-width runs on the build cluster.  Its header describes both sources.
The build cluster's job sizing reads every row as a 32-vCPU figure (minutes * 60 * 32/n).  Those figures and the
sweep's minutes are not interchangeable.  proof-times.tsv also supplies the `cpus` planning limits.

A job also carries `cpus`, the CPUs its check may use: the fewest proof-times.tsv gives any unit whose proof library
it builds, where a unit at the column's largest value, the runner's full width (full_width), counts for no limit
(job_cpus).  So the column
is a planning limit, not the width that a unit's run had.  A value under the full width is the CPUs measured to be
safe on a 16-core 64 GB runner (leptonica/paintcmap_fuzzer ran out of memory at 16, and openssl/hashtable swapped);
a row at the full width, as each row read from the build cluster is, sets no limit.  0 means every CPU the runner
has, so a larger runner is never held to 16.  ci/check-units.sh gives the checker container that many CPUs.
Since every unit of a limited job then runs on fewer CPUs, a proof-library unit the table limits gets a job with no
other proof-library unit, while there are jobs enough for the rest.

For units whose proof libraries it builds, the cap reads the sweep's minutes too, and the build cluster's seconds
where the sweep has no finished minutes (cluster_units): a unit no hosted job can check within HOSTED_CAP gets its
verdict from the build cluster.  The rules, in order: a sweep reading over the cap, finished or cut, names the unit
(too_long_for_hosted); a unit with no finished sweep reading is named when its longest build-cluster check on 16 CPUs
or more, projected to the runner's 16 (at_16), is over the cap, and a check on fewer counts as none, since it can show
that 16 CPUs finish in time but not that they do not; any other unit stays on the hosted runner, a proof-library unit
read by neither table in a job of its own (unmeasured), since nothing measured says it does not fit."""
import math
import os
import re

# A run of the build cluster as the stream's check-of-record rule 3a names one, by the grammar of its run ids
# (`<prefix>/<YYYYMMDD>t<HHMMSS>z-<6 hex>`, whose prefix is one of two: `cluster/`, which new runs write, or OLD_PREFIX,
# which a run recorded before the rename keeps; another service's id, such as `gha/<stamp>`, is none, and so is a VM
# job id, which has an upper-case T and Z), and the UTC day a row dates it to
# The build cluster's old word, the prefix of a run id recorded before the rename, built from parts so that no line
# here holds the word
OLD_PREFIX = "fa" + "rm"
RUN_ID = re.compile(r"(?:cluster|%s)/\d{8}t\d{6}z-[0-9a-f]{6}" % OLD_PREFIX)
DAY = re.compile(r"\d{4}-\d{2}-\d{2}")

# The sizing table beside this module, one row for each unit with proofs under the header TABLE_COLUMNS, which load()
# reads.  Like the two data files below it names a unit a row, and like them it is in no gate's hash and out of
# keys.checker (keys.NOT_THE_CHECKER names it), so the release cut writes it with the rows of the units the release
# carries alone (release_tree.cut_pack_data) and its tools/oft still hashes as this repository's does.
TABLE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "proof-times.tsv")
TABLE_COLUMNS = ("unit", "minutes", "peak_gib", "cpus")

# The corpus check table, beside the tools in this repository (tools/oft/pack.py -> dev/stream/data/), whose `pass`
# rows are the checks of record cluster_checks names.  The public repository has no dev/stream/.
CORPUS_CHECKS = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),
                             "dev", "stream", "data", "corpus-checks.tsv")

# The packer's two data files, each a tab-separated table with a header that names a unit a row.  Both are in
# templates/ and neither is a template, because of what reads that directory: keys.NOT_THE_CHECKER leaves every file
# of templates/ but the two dune templates out of keys.checker, so a reading added moves no unit's key (any other new
# file of tools/ would be a checker input, and so would the edit of keys.py that named it); neither release gate
# hashes them (each gate's oft_files takes the package's *.py, *.c and *.h files and its two dune templates), so the
# release cut rewrites them for the units it carries and its tools/oft still hashes as this repository's does;
# generate reads a template by its name alone (render.blocks), and tools/publish/plan.py's rendering files leave both
# out.  A row for a held project's fuzz target would say in the release that the target exists, which is what a hold
# withholds, so the cut writes each of them with the rows of the units the release carries alone
# (release_tree.cut_pack_data).
#   SWEEP_TIMES_TSV: what each weekly sweep read of each unit's proof check, as the unit, the run, the minutes and
# the outcome (the file's own comment says what each is), which sweep() and times() read.
#   CLUSTER_CHECKS_TSV: the last passing check of record on the build cluster of each unit, which the release cut
# writes from the corpus check table, since the table does not ship (cluster_checks).  This repository has none.
SWEEP_TIMES_TSV = os.path.join(os.path.dirname(os.path.abspath(__file__)), "templates", "sweep-times.tsv")
SWEEP_TIMES_COLUMNS = ("unit", "run", "minutes", "outcome")
CLUSTER_CHECKS_TSV = os.path.join(os.path.dirname(os.path.abspath(__file__)), "templates", "cluster-checks.tsv")
CLUSTER_CHECKS_COLUMNS = ("unit", "run", "date")
# cluster-checks.tsv's comment and header, as the cut writes them (cluster_checks_text).  tools/publish/verify writes
# the same bytes on its own from the source tree's corpus check table, and refuses a release whose file is not those.
CLUSTER_CHECKS_HEAD = ("# Written by `oft release-tree`: each unit's last passing check of record (tools/oft/pack.py, "
                       "cluster_checks).\n" + "\t".join(CLUSTER_CHECKS_COLUMNS) + "\n")


# The minutes of unit time one check job is planned for.  GitHub cancels a hosted job at 360 minutes.  In run
# 42556340137 a sweep job spent 8 to 13 minutes on its checkout, its hash-pinned pip installs and its image pull, and
# about 4 more on its units without proofs, so 210 minutes of measured unit time plans a job of about 3.8 hours and
# leaves over 2 hours of margin.  A single unit above the cap cannot be made to fit by planning: it gets a job to
# itself and the job takes what the unit takes.
CAP = 210

# The most minutes one unit's check may take and still be run on a hosted runner.  GitHub cancels the job at 360
# and a shard pays 8 to 13 of those before its first unit, so a unit above this cannot be held inside the four
# hours the sweep plans its shards to; no packing can help, since a shard is never shorter than its longest unit.
# A sweep planned with `hosted` leaves such a unit out and its run summary names it (plan.hosted_skips).  Which
# units those are is read off the sweep's readings and is never a list written by hand; `oft plan --hosted` names each
# one it leaves out, with the build-cluster check of record that still stands for it, and no list of them is written
# down here, since a unit named in a shipped file is a unit the release says exists.  Three were over the cap
# on 2026-11-09, the longest at 347 minutes and itself a floor.  The cap is the four hours a shard is planned
# to and not the 6-hour limit itself, because a unit grows between runs: over the two runs of that day one
# unit went from 274 minutes to 302 and another from 191 to 260, so a unit at 300 could be cancelled on a
# slower day.
#   cluster_units reads the cap too, for a merge queue group, a pull request into a main that merges through one, and
# the internal repository's release check: a unit it names gets no hosted job there, which would be cancelled before
# its check ends, and its verdict is the marker of its check on the build cluster (plan.json's `cluster`).  pr.yml's
# elsewhere step keeps one answer for the whole run: when it refuses the run's markers, a merge queue group whose
# `cluster` holds a unit fails before any check job starts, and a queued pull request's run takes only the units of
# `cluster` out (plan.drop_units), for the group.  release-check.yml reads the marker on its commit for each unit of
# `cluster` with plan.vm_evidence_units.  cluster_units names each unit too_long_for_hosted names, by the rule above,
# and each unit the sweep has no finished reading of whose longest build-cluster check on 16 CPUs or more, projected
# to the runner's 16, is over the cap in seconds; a check on fewer CPUs counts as none (at_16 says why).  Any other
# unit stays on the hosted runner, and one that neither table reads gets a job of its own there (unmeasured).
HOSTED_CAP = 240

# The build cluster's readings: each passing run of a unit's full check there, as the unit, the run as the build
# cluster's index names it (RUN_ID), its seconds and the CPUs it ran on (the file's own comment says where each
# value is read and which runs count).  cluster_units reads them for a unit the sweep has no finished reading of:
# a reading the 6-hour limit cut is a floor, and a unit no sweep read has no hosted time at all.  It counts only the
# runs on HOSTED_CPUS or more (at_16 says why).  The file is in templates/ and is no template, because of what reads
# that directory.  keys.NOT_THE_CHECKER leaves every file of templates/ but the two dune templates out of
# keys.checker, so a reading added moves no unit's key; neither release gate hashes it (each gate's oft_files takes
# no file of templates/ but the two dune templates), where a row in pack.py, which both gates hash, would need a
# reviewed row in each gate for every new reading; plan.PLANNER does not name it, so a push that adds a reading keeps
# release-check.yml's queue credit; generate reads a template by its name alone (render.blocks), and
# tools/publish/plan.py's rendering files leave it out.  A row names a unit, so the release cut writes the file with
# the rows of the units the release carries alone (release_tree.cut_cluster_times).
CLUSTER_TIMES_TSV = os.path.join(os.path.dirname(os.path.abspath(__file__)), "templates", "cluster-times.tsv")
CLUSTER_TIMES_COLUMNS = ("unit", "run", "seconds", "cpus")
# The CPUs of the hosted runner the sweep reads its minutes on.  cluster_units counts a build-cluster run on as many
# CPUs or more, projected to these, and no run on fewer (at_16).
HOSTED_CPUS = 16


def load(path=TABLE):
    """{unit: (minutes, peak_gib, cpus)} from the sizing table; lines starting with '#' and the header are skipped.  A
    unit listed twice, or a value that is not a positive finite number, is an error."""
    out = {}
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            if not line.strip() or line.startswith("#") or line.startswith("unit\t"):
                continue
            unit, minutes, peak, cpus = line.rstrip("\n").split("\t")
            if unit in out or not int(minutes) > 0 or not 0 < float(peak) < math.inf or not int(cpus) > 0:
                raise ValueError("%s:%d: a unit listed twice, or a value that is not a positive finite number"
                                 % (path, n))
            out[unit] = (int(minutes), float(peak), int(cpus))
    return out


def best_reading(readings):
    """One unit's row out of its readings, each (minutes, run, whether that run's check finished), as
    (minutes, run, outcome): a reading whose check finished beats one the 6-hour limit cut short however much
    longer the cut one ran, since a cut gives a floor and never a time; among readings of one kind the longest
    wins.  One unit finished at 169 minutes in run 42556340137 and was still running at 179 when run
    42597756616's shard 20 was cancelled: its row is 169 `finished`, not 179 of either kind (the second review
    of #2477).  No readings at all is an error: a unit nothing read has no row, which the packer reads as
    untimed, and a row made up here would be a weight with nothing behind it."""
    if not readings:
        raise ValueError("pack.best_reading: no reading to make a row from")
    finished = [(m, run) for m, run, fin in readings if fin]
    if finished:
        minutes, run = max(finished)
        return minutes, run, "finished"
    minutes, run = max((m, run) for m, run, _fin in readings)
    return minutes, run, "cut"


def table_lines(text, columns, where):
    """[(line, its cells or None)] of TEXT, a tab-separated table whose header is COLUMNS (WHERE, its path, names it in
    an error): each line as written, with the cells of a row and None for a blank line, a comment (a line that starts
    with `#`) and the header.  The first line that is neither blank nor a comment must be the header, and a row with
    another field count is an error, so that a line of either data file is a row or plainly not one."""
    out, head = [], False
    for n, line in enumerate(text.splitlines(True), 1):
        if not line.strip() or line.startswith("#"):
            out.append((line, None))
            continue
        cells = line.rstrip("\n").split("\t")
        if not head:
            if tuple(cells) != columns:
                raise ValueError("%s:%d: the header is not %r" % (where, n, "\t".join(columns)))
            head = True
            out.append((line, None))
            continue
        if len(cells) != len(columns):
            raise ValueError("%s:%d: %d tab-separated field(s), not the header's %d"
                             % (where, n, len(cells), len(columns)))
        out.append((line, cells))
    if not head:
        raise ValueError("%s: no header line" % where)
    return out


def read_sweep_times(path=SWEEP_TIMES_TSV):
    """The readings of the sweep-times file at PATH as (unit, run, minutes, outcome), in file order (table_lines).  A
    time that is not written as a whole number is an error here; sweep() judges the rest of each reading."""
    with open(path, encoding="utf-8") as f:
        lines = table_lines(f.read(), SWEEP_TIMES_COLUMNS, path)
    rows = []
    for unit, run, minutes, outcome in (cells for _line, cells in lines if cells):
        if not re.fullmatch(r"[0-9]+", minutes):
            raise ValueError("%s: the reading of %r in run %r gives %r minutes, which is no whole number"
                             % (path, unit, run, minutes))
        rows.append((unit, run, int(minutes), outcome))
    return tuple(rows)


def sweep_runs(rows=None):
    """{unit: (minutes, run, outcome)}: each unit's row with the run of the reading it came from, derived from its
    readings by best_reading, so no hand-written row can set a weight the rule would not.  ROWS are readings in
    read_sweep_times' shape; with none given they are the sweep-times file's beside this module.  One unit read twice
    in one run, a time that is not a positive whole number of minutes, a row naming no run, and an outcome that is
    neither `finished` nor `cut` are each an error: a weight with no measurement behind it is what the packer must not
    have, and these readings are typed by hand out of job logs."""
    if rows is None:
        rows = read_sweep_times()
    readings = {}
    for unit, run, minutes, outcome in rows:
        if not isinstance(minutes, int) or minutes <= 0 or not run.strip() \
                or outcome not in ("finished", "cut") \
                or any(r == run for _m, r, _f in readings.get(unit, ())):
            raise ValueError("pack.sweep: the reading of %r in run %r is listed twice, gives a time that "
                             "is not a positive whole number of minutes, names no run, or has an outcome that "
                             "is neither finished nor cut" % (unit, run))
        readings.setdefault(unit, []).append((minutes, run, outcome == "finished"))
    return {unit: best_reading(rs) for unit, rs in readings.items()}


def sweep(rows=None):
    """{unit: (minutes, outcome)}: sweep_runs' rows without their runs, which the packer and the hosted cap read.  ROWS
    as sweep_runs takes them."""
    return {unit: (minutes, outcome) for unit, (minutes, _run, outcome) in sweep_runs(rows).items()}


def times(rows=None):
    """{unit: minutes} for the units whose check some run saw finish: the weights the packer deals by.  A unit no
    run ever saw finish has no time of its own, only a floor, so it is not here and the packer gives it a job of
    its own like any other unit it has no time for.  ROWS as sweep() takes them."""
    return {u: m for u, (m, outcome) in sweep(rows).items() if outcome == "finished"}


def too_long_for_hosted(rows, cap=HOSTED_CAP):
    """The units of a `sweep` mapping that no hosted job can check, in name order: those measured above `cap`,
    whether the check finished or the 6-hour limit cut it short, since a floor already above the cap settles it.
    A unit with no row at all is not here: nothing measured says it does not fit."""
    return sorted(u for u, (minutes, _outcome) in rows.items() if minutes > cap)


def cluster_lines(text, where):
    """[(line, its cells or None)] of TEXT, the build cluster's readings (WHERE, their path, names it in an error), as
    table_lines reads a table whose header is CLUSTER_TIMES_COLUMNS: each line as written, with the cells of a row and
    None for a blank line, a comment and the header, and an error for a missing or other header and a row with another
    field count.  A run that is not a `<prefix>/<run>` (RUN_ID), seconds or CPUs that are not a positive whole number,
    and a unit's run listed twice are each an error too, naming the line: these readings are copied by hand out of the
    build cluster's records, and a line is a reading or plainly not one, both here and for the release cut, which
    writes the file again without the rows of the units it does not carry (release_tree.cut_cluster_times)."""
    lines, seen = table_lines(text, CLUSTER_TIMES_COLUMNS, where), set()
    for n, (_line, cells) in enumerate(lines, 1):
        if cells is None:
            continue
        unit, run, seconds, cpus = cells
        if not RUN_ID.fullmatch(run):
            raise ValueError("%s:%d: the run %r is not a <prefix>/<run>" % (where, n, run))
        for name, value in (("seconds", seconds), ("cpus", cpus)):
            if not re.fullmatch(r"[0-9]+", value) or int(value) == 0:
                raise ValueError("%s:%d: %s %r is not a positive whole number" % (where, n, name, value))
        if (unit, run) in seen:
            raise ValueError("%s:%d: the run %s of %s is listed twice" % (where, n, run, unit))
        seen.add((unit, run))
    return lines


def cluster_times(path=CLUSTER_TIMES_TSV):
    """{unit: [(seconds, run, cpus), ...]}: the build cluster's readings in the file at PATH, each unit's in file
    order (cluster_lines says what is refused)."""
    with open(path, encoding="utf-8", newline="") as f:
        lines = cluster_lines(f.read(), path)
    out = {}
    for _line, cells in lines:
        if cells is not None:
            unit, run, seconds, cpus = cells
            out.setdefault(unit, []).append((int(seconds), run, int(cpus)))
    return out


def at_16(seconds, cpus):
    """A build-cluster run's SECONDS on CPUS, 16 or more, projected to the hosted runner's HOSTED_CPUS: the seconds as
    they are on 16, and seconds * cpus / 16 on more, as if its check kept every CPU busy the whole run, so a check
    that did not is projected longer than it would take and never shorter.  cluster_units counts no run on fewer: a
    run on fewer CPUs than the hosted runner has can show that 16 CPUs finish in time, but not that they do not."""
    return seconds * cpus / HOSTED_CPUS if cpus > HOSTED_CPUS else seconds


def cluster_units(libraries, sweep=None, cluster=None, cap=HOSTED_CAP):
    """{unit: reason}, in name order, for each unit of LIBRARIES that a hosted job cannot be planned to check within
    CAP minutes, so that its verdict comes from the build cluster.  LIBRARIES are the units whose proof library the
    job builds, for a proof or a list of top lemmas.  SWEEP is the sweep's rows with their runs (sweep_runs() when None)
    and CLUSTER the build cluster's readings (cluster_times() when None).  The rules, in order: a unit
    too_long_for_hosted names, a reading over CAP whether its check finished or was cut, since a floor over the cap
    settles it; then a unit with no finished sweep reading (none at all, or only cut ones, which are at or under CAP
    here), whose longest build-cluster run on HOSTED_CPUS or more, projected to the runner by at_16, is over CAP * 60
    seconds.  A run on fewer CPUs counts as none (at_16 says why), so a unit with no other run is decided as one with no
    build-cluster run.  No other unit is named: one that neither table reads stays on the hosted runner in a job of its
    own (unmeasured), since nothing measured says it does not fit."""
    rows = sweep_runs() if sweep is None else sweep
    cluster = cluster_times() if cluster is None else cluster
    over = set(too_long_for_hosted({u: (m, o) for u, (m, _run, o) in rows.items()}, cap))
    out = {}
    for unit in sorted(libraries):
        if unit in over:
            minutes, run, outcome = rows[unit]
            out[unit] = ("its hosted check took %d minutes in run %s (%s), over the %d a hosted job may take"
                         % (minutes, run, outcome, cap))
            continue
        finished = unit in rows and rows[unit][2] == "finished"
        counted = [r for r in cluster.get(unit, ()) if r[2] >= HOSTED_CPUS]
        if finished or not counted:
            continue
        seconds, run, cpus = max(counted, key=lambda r: (at_16(r[0], r[2]), r[1]))
        projected = at_16(seconds, cpus)
        if projected > cap * 60:
            out[unit] = ("no finished hosted reading; its longest build-cluster check, %s, took %d s at %d CPUs, "
                         "%d s at %d, over %d" % (run, seconds, cpus, math.ceil(projected), HOSTED_CPUS, cap * 60))
    return out


def corpus_cluster_checks(path):
    """cluster_checks' rows out of the corpus check table at PATH, sorted by unit: (unit, job, day) for each unit with a
    `pass` row, from its last one in file order (rows are only ever added at the end, so that is its newest check of
    record), with the UTC day out of the job's own run name (farm/20261107t182716z-80d517 ran on 2026-11-07).  A
    `fail` or `not-attempted` row names no check of record, so it leaves an earlier `pass` row standing.  The file is
    read as the stream's own reader reads it: blank lines and comments skipped, the first other line the header, and a
    row with another field count an error, as is a header without the unit, job and result columns and a `pass` row
    whose job is not a <prefix>/<run>, which has no day to give."""
    last, head = {}, None
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            if not line.strip() or line.startswith("#"):
                continue
            cells = line.rstrip("\n").split("\t")
            if head is None:
                if not {"unit", "job", "result"} <= set(cells):
                    raise ValueError("%s:%d: the header names no unit, job and result columns" % (path, n))
                head = cells
                continue
            if len(cells) != len(head):
                raise ValueError("%s:%d: %d tab-separated field(s), not the header's %d"
                                 % (path, n, len(cells), len(head)))
            row = dict(zip(head, cells))
            if row["result"] != "pass":
                continue
            if not RUN_ID.fullmatch(row["job"]):
                raise ValueError("%s:%d: the pass row of %r names a job that is not <prefix>/<run>"
                                 % (path, n, row["unit"]))
            last[row["unit"]] = row["job"]
    if head is None:
        raise ValueError("%s: no header line" % path)
    days = []
    for unit, job in sorted(last.items()):
        stamp = job.partition("/")[2]
        days.append((unit, job, "%s-%s-%s" % (stamp[0:4], stamp[4:6], stamp[6:8])))
    return days


def read_cluster_checks(path=CLUSTER_CHECKS_TSV):
    """The rows of the cluster-checks file at PATH as (unit, run, date), in file order (table_lines)."""
    with open(path, encoding="utf-8") as f:
        return tuple(tuple(cells) for _line, cells in table_lines(f.read(), CLUSTER_CHECKS_COLUMNS, path) if cells)


def cluster_checks_text(rows):
    """The cluster-checks file holding ROWS, each (unit, run, date) as corpus_cluster_checks gives them:
    CLUSTER_CHECKS_HEAD, then one tab-separated line a row, in the order given."""
    return CLUSTER_CHECKS_HEAD + "".join("\t".join(row) + "\n" for row in rows)


def cluster_checks(rows=None, table=CORPUS_CHECKS, release=CLUSTER_CHECKS_TSV):
    """{unit: (run, date)}: the last passing check of record on the build cluster of each unit, for the summary of a
    hosted sweep that leaves a unit out, so that a reader of that summary sees at once how old the check that still
    stands for each skipped unit is.  `run` is the job that check ran as, the `<prefix>/<run>` of the stream's
    check-of-record rule 3a, and the date is the UTC day that run started, out of its own name.  ROWS are rows in
    corpus_cluster_checks' shape; with none given they are the corpus check table's at TABLE where that path is there,
    as in this repository, so a pull request that adds rows to the table moves these checks with no other edit; else
    the cluster-checks file's at RELEASE, which the release cut wrote from that table, as in the public repository;
    else none, as in a checkout of tools/ alone.  A path that is there and cannot be read is an error, not an empty
    table.  A unit with no passing check has no row, and the summary says so in those words.  A unit listed twice, a
    run that is not a `<prefix>/<run>`, or a date that is not a UTC day is an error."""
    if rows is None:
        rows = (corpus_cluster_checks(table) if os.path.lexists(table)
                else read_cluster_checks(release) if os.path.lexists(release) else ())
    out = {}
    for unit, run, date in rows:
        if unit in out or not RUN_ID.fullmatch(run) or not DAY.fullmatch(date):
            raise ValueError("pack.cluster_checks: %r is listed twice, names a run that is not <prefix>/<run>, or "
                             "gives a date that is not a UTC day" % (unit,))
        out[unit] = (run, date)
    return out


def full_width(table):
    """The most CPUs the table gives any unit: the runner's own width, which a job asking for it needs no limit for."""
    return max((row[2] for row in table.values()), default=0)


def unmeasured(units, libraries, measured):
    """Those of UNITS in LIBRARIES that `measured` gives no time, in name order: each is dealt a job of its own, and
    `oft plan` names them, since a unit enrolled since the last sweep has no measured time yet.  LIBRARIES are the units
    whose proof library the job builds, for a proof or a list of top lemmas."""
    return sorted(u for u in units if u in libraries and u not in measured)


def jobs_needed(table, measured, cap=CAP, skip=()):
    """The fewest jobs the units `measured` times need for no job holding more than one of them to pass `cap`: one
    for each unit that takes a job to itself, and `cap` minutes of the rest in each of the others.  `skip` is left
    out of the count: a hosted plan does not run those units at all (too_long_for_hosted).  This is a floor, over
    the units the sweep has timed; the plan gives a job to each untimed unit too, so a workflow's --max-jobs stands
    above it (tools/oft/tests/test_workflow_verdicts.py reads weekly.yml's against this)."""
    full = full_width(table)
    measured = {u: m for u, m in measured.items() if u not in skip}
    alone = {u for u, m in measured.items() if m > cap or (u in table and table[u][2] < full)}
    rest = sum(m for u, m in measured.items() if u not in alone)
    return len(alone) + math.ceil(rest / cap)


def shards(units, n, libraries, table, measured, cap=CAP):
    """units dealt into n lists (n >= 1, at most len(units) when units is not empty), each sorted.  LIBRARIES are the
    units whose proof library the job builds, for a proof or a list of top lemmas.  First each unit in `libraries` that
    needs a job to itself, slowest first, when that leaves a job for the other library units: one the table gives fewer
    CPUs than its most, one `measured` puts above `cap`, and one `measured` does not time at all.  Then the other units in
    `libraries` longest first, each to the job with the least time so far among the jobs not given to one of those;
    then the rest each to the job with the fewest units, so no job is empty.  Where there are not jobs enough for one
    each, no unit gets a job to itself and an untimed one counts as the longest timed one (an untimed unit is never a
    middling one: see the module's docstring)."""
    full = full_width(table)
    longest = max(measured.values(), default=1)
    minutes = lambda u: measured.get(u, longest)
    # math.inf for an untimed unit: above any cap, and first among the units dealt a job of their own
    weight = lambda u: measured.get(u, math.inf)
    alone = sorted((u for u in units if u in libraries
                    and ((u in table and table[u][2] < full) or weight(u) > cap)),
                   key=lambda u: (-weight(u), u))
    if len(alone) >= n:
        alone = []
    out = [[] for _ in range(n)]
    load_ = [0] * n
    for i, u in enumerate(alone):
        out[i].append(u)
        load_[i] = math.inf
    for u in sorted((u for u in units if u in libraries and u not in alone), key=lambda u: (-minutes(u), u)):
        i = min(range(n), key=lambda j: (load_[j], j))
        out[i].append(u)
        load_[i] += minutes(u)
    for u in sorted(u for u in units if u not in libraries):
        out[min(range(n), key=lambda j: (len(out[j]), j))].append(u)
    return [sorted(s) for s in out]


def job_cpus(units, table):
    """The CPUs a job may use, for UNITS, whose proof libraries it builds (for proofs or listed top lemmas).  The plan
    passes only those: statements, counterexamples or findings alone never need fewer CPUs.  The result is the fewest
    the table gives any of them, or 0 (every CPU) when it lists none of them or gives each of them the most it gives
    any unit, the runner's full width."""
    full = full_width(table)
    fewest = min([table[u][2] for u in units if u in table], default=0)
    return 0 if fewest >= full else fewest
