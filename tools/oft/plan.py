"""oft plan: which parts of which units a CI run checks, as JSON for its job matrix.

A part is checked when its key (keys.py) has no pass record in the store that --store names, and, for a run that
judges a change against a base, when the key differs from the base's: a change is checked on what it changes.  A
build part that --corpus-checks defers (corpus_passes) is not checked either.  Each part's row says why it is or is
not checked.  `oft plan --contracts` gives the work key of each contract file of one unit instead (contracts.py).

The store is the bucket `theorem-ossv-runs`, under `verdicts/oft-check/`: one record for each pass of a part, at its
key.  This file holds the names of its objects, the fields of a record and their validation, and Store, the client
that reads and creates them (the section after explain).  The store's one writer imports main's copy of this file,
so the format is written in one place."""
import concurrent.futures
import hashlib
import http.client
import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

from . import facts, keys, layout, lemmas, pack, schema

KINDS = ("release", "maintainer", "contributor")
# The files of keys.NOT_THE_CHECKER a plan runs: `python -m oft plan` goes through __main__.py's cmd_plan, whose
# arguments and defaults decide what plan() gets, and this file and pack.py decide which parts are checked and how
# they are packed.  release-check.yml's same_tools keeps them in its comparison, so a push that changes the planner
# is planned with its own planner rather than credited by a merge queue run that planned with its parent's.  The
# list is here, not in keys.py, because keys.py is the checker: a change to it would re-key every unit.  This file
# is in the list, so a change to the list loses the credit too; same_tools also keeps this file by name, so a push
# that drops it from the list (and changes it) cannot keep the credit either.
PLANNER = ("tools/oft/__main__.py", "tools/oft/plan.py", "tools/oft/pack.py")
# The enrollment scripts' place outside tools/ (OSSV-276: tools/enroll/ moves to dev/enroll/): enroll.yml and
# enroll-build.yml run them and no check opens them.  Under tools/ keys.NOT_THE_CHECKER names them; outside it no
# key holds them, so paths_a_check_reads names them here.
ENROLLMENT_SCRIPTS = "dev/enroll/"
# The model gateway's formal model (OSSV-498) and the workflow that builds it.  No check opens the workflow, and no
# check opens the model but that of a whole program whose dependency file names it (tools/oft/dependencies.py), whose
# build key holds the model's theories/ (keys.keys, the component dependency:dev/gateway-model).
GATEWAY_MODEL = "dev/gateway-model/"
GATEWAY_MODEL_WORKFLOW = ".github/workflows/gateway-model.yml"
# The tools that run this repository's evals (OSSV-643: dev/evals/paired-run/) and the workflow that runs the paired
# run's tests: no check opens either.
EVALS = "dev/evals/"
EVALS_WORKFLOW = ".github/workflows/paired-run.yml"
# The shared Rocq build service's release-test workflow (OSSV-299).  `oft check` does not open it, so
# paths_a_check_reads names it here.  The one caller of paths_a_check_reads, pr.yml's elsewhere step, is deleted when
# the proof checks move to the build service, and this name goes with it.
BUILD_SERVICE_WORKFLOW = ".github/workflows/rocq-release.yml"
# The shared licence-record generator (OSSV-400) and its tests: each unit's provenance/evidence/licence/made_from.py
# holds only that unit's data and calls it.  pr.yml's made_from job runs it over each unit's licence evidence, which
# unitpaths.PROOFS_DROP keeps out of every key; no check of a proof opens it, and outside tools/ no key holds it
# (keys.checker lists tools/ alone), so paths_a_check_reads names it here.
LICENCE_GENERATOR = "dev/licence/"
# The OSS Verify stream's operational tools (dev/stream/README.md), which the stream's boxes run and pr.yml's
# stream_tools and cluster_tests jobs check.  No check of a proof opens them, and outside tools/ no key holds them
# (keys.checker lists tools/ alone), so paths_a_check_reads names them here.
STREAM_TOOLS = "dev/stream/"


def rows(root, wanted, change="HEAD", base=None, kind="release", tools=None, store=None, rocqchk=False,
         deferred=None):
    """[(row, components, the base's components or None)] for each (unit, part) of wanted.  root is the tree a check
    job checks, inside a git repository that holds the commits named here.

    change   the commit whose proofs, counterexamples and findings are checked
    base     the commit the change is judged against, or None to check every part with no recorded pass and no deferral
    kind     pr.yml's KIND: for maintainer and contributor the statements are the base's, as pr.yml's check job takes
             them; for release they are the change's own
    tools    the commit of the tools the check jobs run (default: base, else change)
    store    the store of pass records, gs://<bucket>/verdicts/oft-check (parse_store), or None when nothing is
             recorded.  A part with a valid record at its own key is not checked, and its why names the record's
             object (Store.read); a store that cannot be read raises StoreError, and is never read as empty.  A unit
             whose name is not of the form of schema.SCALARS' fuzz-target has no record: the store names a record by
             its unit (record_name), and facts.load takes a project folder's name as it is.  The store is not asked
             for such a unit.  A base still credits its unchanged part, and with no base its part's why says that the
             store cannot name it.
    deferred {(unit, key): the runs of its pass rows} of the corpus check table at the base (corpus_passes), or None.
             A build part that would be checked here is not checked when its unit and its own key are there, and its
             why names those runs (DEFERRED_WHY).  The key holds the checker of the tools that key it (its `checker`
             component, keys.checker of tools), so a pass at that key is a pass under that checker."""
    deferred = deferred or {}
    if kind not in KINDS:
        raise ValueError("no kind %r" % kind)
    if kind != "release" and base is None:
        raise ValueError("a %s change is judged against a base" % kind)
    # before the keys, which take seconds: a store in another folder, and a missing token, fail at once
    reader = Store(parse_store(store)) if store else None
    tools = tools or base or change
    if kind != "release":
        # the check runs the base's tests/, theories/ and sources, but the change's own hand-written dune files are on
        # main once it merges: refuse one that could shadow a theory here, not in every later plan
        keys.check_hand_dune(root, change)
    now = keys.keys(root, wanted, change if kind == "release" else base, change, tools, rocqchk)
    # A unit the change enrols has no key at the base, which does not have its statement folder: keys() refuses a
    # unit at neither of its commits (keys.no_unit), and before OSSV-457 that call answered a key of "-" components
    # for it.  So the base's keys are asked only of the units the base has, and the row of one it has not says so
    # and is checked, as a row with no base key already was.
    at_base = keys.have_unit(root, base, {u for u, _p in wanted}) if base else set()
    before = keys.keys(root, [up for up in wanted if up[0] in at_base], base, base, tools, rocqchk) if base else {}
    unnamed = {u for u, _p in wanted if _UNIT(u)} if reader else set()
    recorded = reader.read({up: now[up][0] for up in wanted if up[0] not in unnamed}) if reader else {}
    out = []
    for unit, part in wanted:
        key, comp = now[(unit, part)]
        old = before.get((unit, part))
        row = {"unit": unit, "part": part, "key": key, "check": False}
        if (unit, part) in recorded:
            row["why"] = "recorded pass: " + recorded[(unit, part)]
        elif old and old[0] == key:
            row["why"] = "unchanged from the base"
        elif part == "build" and deferred.get((unit, key)):
            row["why"] = DEFERRED_WHY + " ".join(sorted(deferred[(unit, key)]))
        else:
            row["check"] = True
            if old:
                row["why"] = "changed: " + ", ".join(n for n in sorted(comp) if old[1].get(n) != comp[n])
            elif base and unit not in at_base:
                row["why"] = "the base has not this unit"
            elif unit in unnamed:
                row["why"] = ("no recorded pass: the store cannot name the records of %s, which is not of the form %s"
                              % (unit, schema.SCALARS["fuzz-target"]))
            else:
                row["why"] = "no recorded pass"
        out.append((row, comp, old[1] if old else None))
    return out


def hosted_skips(skipped, rows, checks, cap=pack.HOSTED_CAP):
    """One sentence per unit of `skipped`, in name order, for the run summary of a hosted sweep: what the sweep
    measured for it, that no hosted job can check it, the words `not checked this week`, and the last passing
    build-cluster check of record `checks` holds for it with the day it ran, so a standing check that has gone stale
    shows as stale.  A unit `checks` has none for says `no build-cluster check found`, which is a different thing from
    an old one and never written as one."""
    out = []
    for unit in skipped:
        minutes, outcome = rows[unit]
        took = "%d minutes" % minutes if outcome == "finished" else "at least %d minutes" % minutes
        run, date = checks.get(unit, ("", ""))
        had = ("last passing build-cluster check of record %s (%s)" % (run, date) if run
               else "no build-cluster check found")
        out.append("%s: not checked this week -- %s on a 16-core runner, over the %d-minute hosted cap; %s."
                   % (unit, took, cap, had))
    return out


def lemma_units(root, change, tree):
    """The whole programs of tree whose proof library lists its top lemmas (lemmas.LIST in lib/ of its proofs folder,
    in either layout) at the commit change, read from git's tree of that commit by one git and only when the tree has a
    whole program, as keys.keys reads the proofs: so that a checkout without the proof libraries, pr.yml's and
    release-check.yml's plan jobs', gives the answer a whole one does.  git ls-tree reads no blob, so a checkout with
    no blob (filter blob:none) fetches none for it."""
    listed = {}
    for h in tree.harnesses():
        if h.whole_program():
            for lay in layout.LAYOUTS:
                listed[lemmas.path(layout.proof_lib_dir(h.project.name, h.name, lay))] = h.project.name + "/" + h.name
    found = keys.ls_tree(root, change, "--", *sorted(listed)) if listed else []
    return {listed[path] for _mode, kind, _oid, path in found if kind == "blob" and path in listed}


def plan(root, change="HEAD", base=None, kind="release", tools=None, store=None, units=None, max_jobs=20,
         rocqchk=False, hosted=False, deferred=None, out=sys.stdout):
    """Print {"all", "units", "check_units", "parts", "jobs"} for the parts rows() checks; units, if given, limits
    the plan to those units (the units named in weekly.yml's dispatch).  parts holds every part's row with its key and
    components.  Each job lists its units, the units whose build it checks (check_units) and those of them with a proof
    of one of their statements (proof_units, which check-units.sh checks with their proofs and the rest on their
    statements) and the whole programs among them with a list of top lemmas at change (lemma_units, which it checks on
    their lemmas too), the projects whose binaries those and the counterexamples need, the units whose counterexamples
    and findings it runs, `cpus`, the CPUs its check may give dune (pack.job_cpus of the union of its proof_units and
    lemma_units: a unit checked on its statements alone never needs fewer; 0 for every CPU), and `checkers`: one
    {"image", "units"} for each checker image of its check_units, the `image` component of each one's build part
    (keys.keys), sorted by image, each with its units in check_units' order, and [] for a job with no build.
    pack.shards deals the units whose proof libraries it builds by their measured time. A job carries no keys (the
    parts do): the workflows pass the jobs as one job output, which grows with the tree, and GitHub allows a job 1 MB
    of outputs (the jobs of a plan of every harness stay under 400,000 characters: test_keys.Plan). With `hosted`, the
    units no hosted job can check
    (pack.too_long_for_hosted) are left out of the plan altogether, and `skipped` holds one sentence about each for
    the run's summary (hosted_skips); without it the plan carries every unit and `skipped` is empty.  `cluster` is
    {unit: reason} for each unit of `units` that pack.cluster_units names among the units with a proof or top lemmas:
    those no hosted job can be planned to check, whose verdict comes from the build cluster. When pr.yml's elsewhere
    step refuses the markers, it fails a merge queue group whose `cluster` holds a unit, and in a pull request's run
    that a merge queue checks after it takes only the units of `cluster` out (drop_units), for the group; in the internal
    repository release-check.yml's plan step takes each out of the hosted plan (drop_units), and its release-check
    job reads the marker on the commit for it (vm_evidence_units).  A plan with no `cluster` was written by tools
    older than that rule.  `deferred` is rows()'s: a part it defers is in parts, with check false, and in no job.  A
    unit whose every part to check is deferred is not in `units`, so it is in no job and not in `cluster`."""
    tree = facts.load(root)
    proved = {st.harness.project.name + "/" + st.harness.name for st in tree.statements() if st.proof}
    wanted = keys.wanted(tree)
    if units is not None:
        wanted = [(u, p) for u, p in wanted if u in units]
    parts = [dict(r, components=c)
             for r, c, _o in rows(root, wanted, change, base, kind, tools, store, rocqchk, deferred)]
    listing = lemma_units(root, change, tree)
    proof_libraries = proved | listing
    of = {}
    for r in parts:
        if r["check"]:
            of.setdefault(r["unit"], set()).add(r["part"])
    chosen = sorted(of)
    rows_ = pack.sweep()
    skipped = [u for u in pack.too_long_for_hosted(rows_) if u in of] if hosted else []
    if skipped:
        chosen = [u for u in chosen if u not in skipped]
        parts = [r for r in parts if r["unit"] not in skipped]
        of = {u: p for u, p in of.items() if u not in skipped}
    said = hosted_skips(skipped, rows_, pack.cluster_checks())
    for line in said:
        print("plan: " + line, file=sys.stderr)
    n = max(1, min(max_jobs, len(chosen)))
    # An untimed proof library gets a job of its own: a silent middling weight for one is what cancelled shard 29 of
    # run 42556340137 (pack.py's docstring).
    table, measured = pack.load(), {u: m for u, (m, o) in rows_.items() if o == "finished" and u not in skipped}
    building = proof_libraries & {u for u in chosen if "build" in of[u]}
    untimed = pack.unmeasured(chosen, building, measured)
    if untimed:
        print("plan: %s with proofs or top lemmas and no measured sweep time in %s, "
              "so each is planned a job of its own: %s"
              % ("1 unit" if len(untimed) == 1 else "%d units" % len(untimed),
                 "tools/oft/templates/sweep-times.tsv", " ".join(untimed)),
              file=sys.stderr)
    # each build part's checker image, as keys.keys gave it in the part's components
    image = {r["unit"]: r["components"]["image"] for r in parts if r["part"] == "build"}
    jobs = []
    for i, shard in enumerate(pack.shards(chosen, n, building, table, measured) if chosen else []):
        build = [u for u in shard if "build" in of[u]]
        cx = [u for u in shard if "counterexamples" in of[u]]
        checkers = {}
        for u in build:
            checkers.setdefault(image[u], []).append(u)
        jobs.append({"index": i, "units": " ".join(shard), "check_units": " ".join(build),
                     "proof_units": " ".join(u for u in build if u in proved),
                     "lemma_units": " ".join(u for u in build if u in listing),
                     "projects": _projects(build, cx),
                     "counterexamples": " ".join(cx),
                     "findings": " ".join(u for u in shard if "findings" in of[u]),
                     "cpus": pack.job_cpus([u for u in build if u in proof_libraries], table),
                     "checkers": [{"image": k, "units": " ".join(checkers[k])} for k in sorted(checkers)]})
    cluster = {u: why for u, why in pack.cluster_units(proof_libraries).items() if u in chosen}
    json.dump({"all": bool(parts) and all(r["check"] for r in parts), "units": chosen,
               "check_units": [u for u in chosen if "build" in of[u]], "parts": parts, "jobs": jobs,
               "skipped": said, "cluster": cluster}, out)
    out.write("\n")
    return 0


def _projects(build, cx):
    """A job's `projects`: the projects whose binaries check-units.sh fetches for its check_units' builds and its
    counterexamples (BUILD and CX).  A unit's findings run on its project's unpatched binaries, which check-units.sh
    fetches from the job's findings by itself."""
    return " ".join(sorted({u.split("/")[0] for u in build + cx}))


# The fields that every job of a plan lists units in, each a space-separated list, as plan() writes them; a job of a
# plan an older plan() wrote has no lemma_units, so drop_units reads that field only where the job has it.
JOB_UNIT_FIELDS = ("units", "check_units", "proof_units", "counterexamples", "findings")


def drop_units(plan, units):
    """PLAN, a plan as plan() writes it, with UNITS taken out: out of its `units` and `check_units` and out of each
    job's JOB_UNIT_FIELDS, its `lemma_units` and its `checkers`.  Each job's `projects` and `cpus` are computed again
    from what the job keeps, as plan() computes them: the projects of its check_units and counterexamples (_projects),
    and pack.job_cpus of the union of its proof_units and lemma_units; a checker image left with no unit goes from
    `checkers`, since pr.yml's legs step makes one route job for each image there (a job of a plan older than `checkers`
    gets none, and one older than `lemma_units` gets none of that either). A job left with no unit goes, and the jobs
    left are numbered again from 0.
    `parts`, and every other field of the plan and of a job, stay as they were.  `oft plan-drop` runs it on a plan.json.

    pr.yml's elsewhere step takes out only the units whose verdict comes from the build cluster (`cluster`), in the
    run of a pull request that a merge queue checks after it, when the step refuses the run's marker; release-check.yml
    takes out the build cluster's units.  The plan is not dealt again: `oft plan --units` with 2 units took 151 s in a
    Legion pod, and the plan job has 15 minutes on one CPU.  A dropped unit only shortens its job, so no job grows
    toward the time a hosted job may run; a job that keeps one unit is not merged with another."""
    gone = set(units)
    table = pack.load()
    jobs = []
    for job in plan["jobs"]:
        fields = JOB_UNIT_FIELDS + (("lemma_units",) if "lemma_units" in job else ())
        kept = {field: [u for u in job[field].split() if u not in gone] for field in fields}
        if not kept["units"]:
            continue
        checkers = {} if "checkers" not in job else {"checkers": [
            {"image": c["image"], "units": " ".join(us)} for c in job["checkers"]
            for us in [[u for u in c["units"].split() if u not in gone]] if us]}
        jobs.append(dict(job, index=len(jobs), **{field: " ".join(us) for field, us in kept.items()},
                         projects=_projects(kept["check_units"], kept["counterexamples"]),
                         cpus=pack.job_cpus({*kept["proof_units"], *kept.get("lemma_units", ())}, table), **checkers))
    return dict(plan, units=[u for u in plan["units"] if u not in gone],
                check_units=[u for u in plan["check_units"] if u not in gone], jobs=jobs)


def explain(root, unit, change="HEAD", base=None, kind="release", tools=None, store=None, rocqchk=False,
            deferred=None, out=sys.stdout):
    """Each part of unit: its key, whether a run would check it and why, and every component's id; a component that
    differs from the base's is marked *."""
    wanted = [(u, p) for u, p in keys.wanted(facts.load(root)) if u == unit]
    if not wanted:
        print("%s: nothing to check (no such harness, or no published build, counterexample or finding)" % unit,
              file=out)
        return 1
    for row, comp, old in rows(root, wanted, change, base, kind, tools, store, rocqchk, deferred):
        print("%s %s %s: %s, %s" % (row["unit"], row["part"], row["key"], "checked" if row["check"] else "not checked",
                                     row["why"]), file=out)
        for name in sorted(comp):
            print("  %s %-15s %s" % ("*" if old and old.get(name) != comp[name] else " ", name, comp[name]), file=out)
    return 0


# The store of pass records (OSSV-839, R5 and R7): one JSON object for each pass of a part, at
# STORE_PREFIX + units/<project>/<harness>/<part>/<key>.json (record_name), in the bucket `theorem-ossv-runs`, under
# `verdicts/oft-check/`.  Its one writer creates each record once, where no object of its name exists
# (ifGenerationMatch=0), so no record is ever replaced.  Beside each record it creates the check's log (log_name),
# and it creates the same body under STORE_PREFIX + commits/<commit>/ (commit_index_name), so that the records of one
# commit can be listed.  `oft plan --store` reads the records under units/ and nothing else.
STORE_PREFIX = "verdicts/oft-check/"
# The host of the Cloud Storage JSON API.  Each address is built from it with urllib.parse, so this file writes out
# no address (lint's link rule refuses one in released text).
API_HOST = "storage.googleapis.com"
# The variable that carries the access token of the principal that reads the store (and, for the writer, creates in
# it).  The token comes from the environment alone, never from an argument, which `ps` shows to every user.
STORE_TOKEN_ENV = "OFT_STORE_TOKEN"
# Tests only: the scheme and host of a stand-in of the API on 127.0.0.1 (tests/test_plan_store.py), in place of
# https and API_HOST.  Nothing else sets it.
STORE_API_ENV = "OFT_STORE_API"
# A request that gets 429, a 5xx or no answer is tried STORE_TRIES times in all, STORE_RETRY_PAUSE seconds apart.
# STORE_TIMEOUT (seconds) bounds each try, so a store that stops answering gives no answer, never a wait without end.
STORE_TRIES = 3
STORE_RETRY_PAUSE = 10
STORE_TIMEOUT = 60
# The reads of one plan run on this many threads: a plan reads one object for each part (2,205 parts on internal
# main after its pull request 3120).
STORE_THREADS = 16
# The most bytes the reader takes of a record.  A record is a few kilobytes, so a larger object is no record.
RECORD_CAP = 1 << 20
# The value of a record's `schema` field
RECORD_SCHEMA = "oss-fuzz-theorems/oft-check-record/1"
# What Store.create finds (its docstring)
CREATED, PRESENT_OWN, PRESENT_OTHER = "created", "present-own-bytes", "present-other-bytes"
# A bucket's name: 3 to 63 lower-case letters, digits, dots, dashes and underscores
_BUCKET = r"[a-z0-9][a-z0-9._-]{1,61}[a-z0-9]"
# --store: gs://<bucket>/verdicts/oft-check, with or without a / at its end
_STORE_URL = re.compile(re.escape("gs://") + "(?P<bucket>" + _BUCKET + ")/" + re.escape(STORE_PREFIX[:-1]) + "/?")


def _shown(value):
    """value as a message shows it: its repr, cut to 80 characters."""
    text = repr(value)
    return text if len(text) <= 80 else text[:77] + "..."


# The checks of a record's fields.  Each takes a field's value and gives "" when the value has the field's form, else
# the reason it has not.
def _matching(pattern, what):
    """The check of a string that pattern matches whole."""
    rx = re.compile(pattern)
    return lambda v: "" if isinstance(v, str) and rx.fullmatch(v) else "%s is not %s" % (_shown(v), what)


def _equal_to(want):
    """The check of the one value want, of its type."""
    return lambda v: "" if type(v) is type(want) and v == want else "%s is not %s" % (_shown(v), _shown(want))


def _count(v):
    """The check of a GitHub id or attempt: an integer above 0, never a bool or a string of digits."""
    return "" if type(v) is int and v > 0 else "%s is not an integer above 0" % _shown(v)


def _text(v):
    """The check of one line of printable text: an image's name, a command."""
    return "" if isinstance(v, str) and v and v.isprintable() else "%s is not one line of printable text" % _shown(v)


def _components(v):
    """The check of the components of a key, as keys.keys gives them: each component's name and its id, as strings."""
    good = isinstance(v, dict) and bool(v) and all(isinstance(n, str) and isinstance(i, str) for n, i in v.items())
    return "" if good else "%s is not a mapping of component names to ids" % _shown(v)


def _part(v):
    """The check of a part: one of keys.PARTS."""
    return "" if isinstance(v, str) and v in keys.PARTS else "%s is not one of %s" % (_shown(v), ", ".join(keys.PARTS))


_UNIT = _matching(schema.SCALARS["fuzz-target"], "a fuzz target, <project>/<harness>")
_SHA256 = _matching(schema.SCALARS["sha256"], "64 lower-case hex digits")
_COMMIT = _matching(schema.SCALARS["commit"], "a commit, 40 lower-case hex digits")
# A Kubernetes Job's name (a DNS subdomain of at most 63 characters) and the UID Kubernetes gave the Job.  The writer
# (dev/stream/bin/ossv-verdicts) reads a route Job's name and UID by these two patterns, so it takes no name that a
# record's check refuses.
JOB_NAME_PATTERN = r"[a-z0-9]([-a-z0-9.]{0,61}[a-z0-9])?"
UID_PATTERN = r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"
_JOB = _matching(JOB_NAME_PATTERN, "a Kubernetes Job's name")
_UID = _matching(UID_PATTERN, "a Kubernetes UID")

# The fields of a record's source for each kind of source (R5), each with its check.  `job`: a build-cluster Job that
# the writer created through the CI route, by its name and UID, with the SHA-256 of the wrapper and of the n6 pod
# script that it ran, its command, and the facts Job whose facts it read.  `hosted`: a GitHub-hosted job of the
# writer's run, by its run, attempt and job id, with the same digests, command and facts Job.  `merge-group`: a merge
# group's check job, by its run, attempt and check job id, which OSSV-832's work at the push records.
SOURCE_FIELDS = {
    "job": {"kind": _equal_to("job"), "job": _JOB, "uid": _UID, "wrapper_sha256": _SHA256,
            "n6_pod_sha256": _SHA256, "command": _text, "facts_job": _JOB, "facts_uid": _UID},
    "hosted": {"kind": _equal_to("hosted"), "run_id": _count, "run_attempt": _count, "job_id": _count,
               "wrapper_sha256": _SHA256, "n6_pod_sha256": _SHA256, "command": _text, "facts_job": _JOB,
               "facts_uid": _UID},
    "merge-group": {"kind": _equal_to("merge-group"), "run_id": _count, "run_attempt": _count,
                    "check_job_id": _count},
}


def _problems(body, fields, optional):
    """The problems of the mapping body against the fields `fields`, each of which it must hold, and `optional`, each
    of which it may hold: a field that neither names, a missing field, and a value whose check refuses it."""
    allowed = dict(fields, **optional)
    out = ["%s: no field of that name is allowed" % n for n in body if n not in allowed]
    out += ["%s: missing" % n for n in fields if n not in body]
    for name, check in allowed.items():
        why = check(body[name]) if name in body else ""
        if why:
            out.append("%s: %s" % (name, why))
    return out


def _source(v):
    """The check of a record's source: a mapping of a kind that SOURCE_FIELDS names, with exactly that kind's fields."""
    kind = v.get("kind") if isinstance(v, dict) else None
    if not isinstance(kind, str) or kind not in SOURCE_FIELDS:
        return "%s is not a source of a kind SOURCE_FIELDS names (%s)" % (_shown(v), ", ".join(SOURCE_FIELDS))
    return "; ".join(_problems(v, SOURCE_FIELDS[kind], {}))


# The fields of a record, each with its check: the one place the field set is written.  The writer makes a body with
# record_body, and every reader takes one through validate_record, which refuses a body that lacks a field of
# RECORD_FIELDS or holds a field that neither RECORD_FIELDS nor RECORD_OPTIONAL names.  OSSV-832 adds its optional
# fields, `from` and `rerecorded_by`, to RECORD_OPTIONAL with their checks, and changes nothing else.
RECORD_FIELDS = {
    "schema": _equal_to(RECORD_SCHEMA),
    "unit": _UNIT,                  # <project>/<harness>
    "part": _part,
    "key": _SHA256,                 # keys.key_of(components)
    "components": _components,      # the components of the key, as keys.keys gives them
    "checker": _SHA256,             # keys.checker: components["checker"]
    "image": _text,                 # the image the check ran in: components["image"]
    "commit": _COMMIT,              # the commit that was checked
    "source": _source,              # SOURCE_FIELDS
    "writer_run_id": _count,        # the writer's run on GitHub Actions
    "writer_run_attempt": _count,   # and its attempt
    "result": _equal_to("pass"),    # the writer records no fail
    "log_sha256": _SHA256,          # the SHA-256 of the log beside the record (log_name)
}
RECORD_OPTIONAL = {}


def validate_record(body, unit, part, key):
    """The problems of body, a record as json.loads reads it, as the record of a pass of PART of UNIT at KEY, the
    names of its object (record_name): a list of one sentence for each problem, empty when there is none.  It is
    strict: each field of RECORD_FIELDS, each in the form its check asks, and no field that neither RECORD_FIELDS nor
    RECORD_OPTIONAL names; the key is keys.key_of of the components; the checker, the image, the unit
    and the part are the components' own; and the unit, the part and the key are the name's."""
    if not isinstance(body, dict):
        return ["the record is a %s, not an object" % type(body).__name__]
    problems = _problems(body, RECORD_FIELDS, RECORD_OPTIONAL)
    if problems:
        return problems
    comp = body["components"]
    if keys.key_of(comp) != body["key"]:
        problems.append("key: %s, and the key of the record's components is %s" % (body["key"], keys.key_of(comp)))
    for name in ("checker", "image", "unit", "part"):
        if body[name] != comp.get(name):
            problems.append("%s: %s, and the record's components say %s"
                            % (name, _shown(body[name]), _shown(comp.get(name))))
    for name, want in (("unit", unit), ("part", part), ("key", key)):
        if body[name] != want:
            problems.append("%s: %s, and the object's name says %s" % (name, _shown(body[name]), _shown(want)))
    return problems


def record_body(unit, part, key, components, commit, source, writer_run_id, writer_run_attempt, log_sha256,
                **optional):
    """The bytes of the record of a pass of PART of UNIT at KEY, which the writer creates at record_name(unit, part,
    key) and at commit_index_name(commit, unit, part, key): JSON in the order of RECORD_FIELDS, with the checker and
    the image of components, the result `pass`, and the optional fields `optional` (each one RECORD_OPTIONAL names).
    ValueError for a body that validate_record refuses, so the writer makes no record that a reader refuses."""
    other = sorted(set(optional) - set(RECORD_OPTIONAL))
    if other:
        raise ValueError("no record field %s: RECORD_OPTIONAL does not name it" % ", ".join(other))
    comp = components if isinstance(components, dict) else {}
    body = {"schema": RECORD_SCHEMA, "unit": unit, "part": part, "key": key, "components": components,
            "checker": comp.get("checker"), "image": comp.get("image"), "commit": commit, "source": source,
            "writer_run_id": writer_run_id, "writer_run_attempt": writer_run_attempt, "result": "pass",
            "log_sha256": log_sha256, **optional}
    problems = validate_record(body, unit, part, key)
    if problems:
        raise ValueError("not a record of a pass of %s of %s: %s" % (part, unit, "; ".join(problems)))
    return (json.dumps(body, indent=2) + "\n").encode("utf-8")


def _record_problems(data, unit, part, key):
    """validate_record of the bytes data as a record, with the problems of the bytes themselves: more than RECORD_CAP
    of them, not UTF-8, or any refusal of read_json: text that is not JSON, a field named twice (json.loads would keep
    the last), an integer of more digits than int() converts, or lists or objects nested past Python's recursion limit.
    The bytes are decoded as UTF-8 here, before read_json, so a record in UTF-16 or UTF-32, which json.loads would
    decode from bytes, is refused."""
    if len(data) > RECORD_CAP:
        return ["more than %d bytes" % RECORD_CAP]
    try:
        body = read_json(data.decode("utf-8"))
    except ValueError as e:   # UnicodeDecodeError among them, and each refusal of read_json
        return ["cannot be read as JSON: %s" % e]
    return validate_record(body, unit, part, key)


def once_each(pairs):
    """json.loads's object_pairs_hook: an object, refused (ValueError) when it names a field twice, where json.loads
    alone would keep the last."""
    names = [name for name, _value in pairs]
    if len(set(names)) != len(names):
        raise ValueError("a field named twice: %s" % ", ".join(sorted({n for n in names if names.count(n) > 1})))
    return dict(pairs)


def read_json(data):
    """The value of the JSON text data, read by json.loads with once_each as its object_pairs_hook.  data is a str, or
    bytes, which json.loads decodes as UTF-8, UTF-16 or UTF-32.  It is the one JSON reader of the store's records
    (_record_problems) and of each JSON input of the store's writer, dev/stream/bin/ossv-verdicts.  ValueError for
    each of these, so a reader that refuses ValueError refuses all of them, and none ends in a traceback:

      text that is not JSON (json.JSONDecodeError), and bytes that json.loads cannot decode (UnicodeDecodeError);
      an object that names a field twice (once_each): json.loads alone keeps the last of the two values, so a reader
        would take one value of an input that gives two;
      an integer of more digits than int() converts;
      lists or objects nested deeper than Python's recursion limit, where json.loads raises RecursionError."""
    try:
        return json.loads(data, object_pairs_hook=once_each)
    except RecursionError:
        raise ValueError("the JSON is nested too deep, past Python's recursion limit") from None


def _path(unit, part, key):
    """<project>/<harness>/<part>/<key> of a part's objects.  ValueError for a unit, a part or a key that the
    record's own checks refuse, so that no name leaves its folder."""
    for name, check, value in (("unit", _UNIT, unit), ("part", _part, part), ("key", _SHA256, key)):
        why = check(value)
        if why:
            raise ValueError("%s: %s" % (name, why))
    return "%s/%s/%s" % (unit, part, key)


def record_name(unit, part, key):
    """The object name of the record of a pass of PART of UNIT at KEY:
    verdicts/oft-check/units/<project>/<harness>/<part>/<key>.json."""
    return STORE_PREFIX + "units/" + _path(unit, part, key) + ".json"


def log_name(unit, part, key):
    """The object name of the log of that check, beside its record: the same name, ending in .log."""
    return STORE_PREFIX + "units/" + _path(unit, part, key) + ".log"


def commit_index_name(commit, unit, part, key):
    """The object name of the same record under the commit that was checked, which the writer creates for each record
    it creates, so that the records of one commit can be listed:
    verdicts/oft-check/commits/<commit>/<project>/<harness>/<part>/<key>.json."""
    why = _COMMIT(commit)
    if why:
        raise ValueError("commit: " + why)
    return STORE_PREFIX + "commits/" + commit + "/" + _path(unit, part, key) + ".json"


def parse_store(url):
    """The bucket of --store, which must be gs://<bucket>/verdicts/oft-check.  ValueError, a usage error, for any
    other form, a store in another folder and a commit of the branch check-results among them, so that no other
    folder is read."""
    m = _STORE_URL.fullmatch(url) if isinstance(url, str) else None
    if not m:
        raise ValueError("--store %s: the store is gs://<bucket>/%s, and no other folder is read"
                         % (_shown(url), STORE_PREFIX[:-1]))
    return m.group("bucket")


class StoreError(Exception):
    """The store could not be read, or a create could not be done.  A plan that meets one fails with its message, and
    never reads the store as empty."""


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    """No redirect is followed: the API gives none, and a redirect would carry the token to another address."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _quote(text):
    """text as one segment of a path, with each / of an object name as %2F."""
    return urllib.parse.quote(text, safe="")


def _transient(status):
    """Whether an answer is one to try again: 429, a 5xx, or no answer (None)."""
    return status is None or status == 429 or 500 <= status <= 599


class Store:
    """The store of pass records in the bucket `bucket` (parse_store), read and created through the Cloud Storage JSON
    API as the principal of the access token in STORE_TOKEN_ENV.  Each request goes to https and API_HOST (in tests,
    to STORE_API_ENV), carries `Authorization: Bearer <token>`, follows no redirect, and is tried as _tries says.
    StoreError at once when the variable holds no token, so nothing is requested without one."""

    def __init__(self, bucket):
        if not re.fullmatch(_BUCKET, bucket):
            raise ValueError("%s is no bucket's name" % _shown(bucket))
        self.bucket = bucket
        self.where = "gs://" + bucket + "/" + STORE_PREFIX[:-1]
        token = os.environ.get(STORE_TOKEN_ENV, "")
        if not token:
            raise StoreError("no access token in %s: %s is not read without one" % (STORE_TOKEN_ENV, self.where))
        if not re.fullmatch(r"[\x21-\x7e]+", token):
            raise StoreError("%s holds a space, a control character or a character outside ASCII, which no access "
                             "token holds; it is not shown" % STORE_TOKEN_ENV)
        self._authorization = "Bearer " + token
        api = urllib.parse.urlsplit(os.environ.get(STORE_API_ENV, ""))
        self._scheme, self._host = (api.scheme, api.netloc) if api.netloc else ("https", API_HOST)
        self._open = urllib.request.build_opener(_NoRedirect).open

    def _once(self, method, path, query, data, cap, content_type):
        """(status, at most cap + 1 bytes of the body) of one request.  The status is None when no answer came: a
        refused or broken connection, a timeout, or an answer cut short."""
        url = urllib.parse.urlunsplit((self._scheme, self._host, path, urllib.parse.urlencode(query), ""))
        request = urllib.request.Request(url, data=data, method=method,
                                         headers={"Authorization": self._authorization})
        if content_type:
            request.add_header("Content-Type", content_type)
        try:
            with self._open(request, timeout=STORE_TIMEOUT) as answer:
                return answer.status, answer.read(cap + 1)
        except urllib.error.HTTPError as e:
            e.close()
            return e.code, b""
        except (urllib.error.URLError, OSError, http.client.HTTPException):
            return None, b""

    def _tries(self, method, path, query, data=None, cap=RECORD_CAP, content_type=None):
        """(status, body, lost) of a request tried up to STORE_TRIES times, STORE_RETRY_PAUSE seconds apart, while it
        gets 429, a 5xx or no answer: the last answer, and whether a try got one of those (lost: that try may have
        done what it asked, and its answer was lost)."""
        lost = False
        for n in range(STORE_TRIES):
            if n:
                time.sleep(STORE_RETRY_PAUSE)
            status, body = self._once(method, path, query, data, cap, content_type)
            if not _transient(status):
                return status, body, lost
            lost = True
        return status, body, lost

    @staticmethod
    def _said(status, grant):
        """What an answer other than the one wanted says, for a message: grant is "read" or "create"."""
        if status is None:
            return "no answer after %d tries %d s apart" % (STORE_TRIES, STORE_RETRY_PAUSE)
        if _transient(status):
            return "%d after %d tries %d s apart" % (status, STORE_TRIES, STORE_RETRY_PAUSE)
        if status in (401, 403):
            return "%d: the token in %s has no grant to %s it" % (status, STORE_TOKEN_ENV, grant)
        return "%d" % status

    def check(self):
        """StoreError unless a list of STORE_PREFIX + units/ answers 200 (Decision 13 of OSSV-839's plan).  A read of
        one object answers 404 when the object is missing, and also when the bucket is, so without this list a store
        in a missing bucket would read as a store with no record."""
        status, _body, _lost = self._tries("GET", "/storage/v1/b/%s/o" % _quote(self.bucket),
                                           {"prefix": STORE_PREFIX + "units/", "maxResults": "1"})
        if status != 200:
            said = "404: no such bucket" if status == 404 else self._said(status, "read")
            raise StoreError("the list of %s/units/: %s" % (self.where, said))

    def _get(self, name, cap):
        """The bytes of the object `name` (at most cap + 1 of them), or None when the store answers 404 (no object).
        StoreError for any other answer, a refusal (401 or 403) among them, and for no answer after the tries."""
        status, body, _lost = self._tries("GET", "/storage/v1/b/%s/o/%s" % (_quote(self.bucket), _quote(name)),
                                          {"alt": "media"}, cap=cap)
        if status == 200:
            return body
        if status == 404:
            return None
        raise StoreError("%s: %s" % (name, self._said(status, "read")))

    def read(self, wanted):
        """{(unit, part): the object name of its record} for each (unit, part): key of wanted that has a record at its
        own key, record_name(unit, part, key).  First check(); then one media read of each part's own name, on
        STORE_THREADS threads, and of no other name, so no object outside STORE_PREFIX + units/ is read.  A read
        that answers 404 is no record.  StoreError, naming the object, for a body that validate_record refuses for
        that name and for each answer _get refuses: a store that cannot be read is never read as empty."""
        names = {up: record_name(up[0], up[1], key) for up, key in wanted.items()}
        self.check()

        def one(up):
            data = self._get(names[up], RECORD_CAP)
            if data is None:
                return None
            problems = _record_problems(data, up[0], up[1], wanted[up])
            if problems:
                raise StoreError("%s: not a record of a pass of %s of %s at its key: %s"
                                 % (names[up], up[1], up[0], "; ".join(problems)))
            return names[up]

        found = {}
        with concurrent.futures.ThreadPoolExecutor(STORE_THREADS) as pool:
            futures = {pool.submit(one, up): up for up in sorted(names)}
            try:
                for done in concurrent.futures.as_completed(futures):
                    name = done.result()
                    if name:
                        found[futures[done]] = name
            except BaseException:
                pool.shutdown(cancel_futures=True)
                raise
        return found

    def create(self, name, data):
        """Create the object `name`, a name under STORE_PREFIX, holding the bytes data, only where no object of that
        name exists (ifGenerationMatch=0), and say what the store holds at that name afterwards:

          CREATED        this call made the object: the create answered 200, or a try of it got 429, a 5xx or no
                         answer and the object now holds exactly data (that try made it, and its answer was lost)
          PRESENT_OWN    the object was there before this call, with exactly data: a call with these bytes made it,
                         and the bytes of a record hold the writer's run and attempt
          PRESENT_OTHER  the object is there with other bytes, which this call leaves as they are

        A create that answers 412 or 403 reads the object back (the writer may read the store).  A create that gets
        429, a 5xx or no answer is tried as _tries says, and then read back.  StoreError, naming the object, when the
        read back finds no object (after a 403: the token has no grant to create), for every other answer, and for
        each answer _get refuses.  So the writer applies its own rules to the three answers (OSSV-839's plan, the
        second state table under t1): after CREATED or PRESENT_OWN of a record it goes on with the log and the
        commit index; after PRESENT_OTHER of a record it creates nothing more for that part and counts it recorded;
        after PRESENT_OTHER of a log it fails, naming the part."""
        if not name.startswith(STORE_PREFIX):
            raise ValueError("%s: the store's objects are under %s" % (name, STORE_PREFIX))
        status, _body, lost = self._tries(
            "POST", "/upload/storage/v1/b/%s/o" % _quote(self.bucket),
            {"uploadType": "media", "ifGenerationMatch": "0", "name": name}, data=data,
            content_type="application/json" if name.endswith(".json") else "text/plain")
        if status == 200:
            return CREATED
        if status not in (403, 412) and not _transient(status):
            raise StoreError("%s: %s" % (name, self._said(status, "create")))
        there = self._get(name, len(data))
        if there is None:
            raise StoreError("%s: %s, and the store holds no object of that name"
                             % (name, self._said(status, "create")))
        if there != data:
            return PRESENT_OTHER
        return CREATED if lost else PRESENT_OWN


# pr.yml's checked-elsewhere step: a merge queue group whose every pull request carries the queue check's VM evidence
# comment runs no check job when nothing a planned part's check reads moved between the tree its check of record ran
# on and the group head.  These answer that, with the base's tools, and they are here and not in check.py or keys.py
# because keys.NOT_THE_CHECKER leaves plan.py out of every key, so a change to them re-checks no fuzz target.
# release-check.yml's release-check job, in the internal repository, reads the marker on its commit for each unit of
# the plan's `cluster` alone, with the commit's own tools (vm_evidence_units).
KEY_LINE = re.compile(r"(?P<unit>[^/\s]+/[^/\s]+) (?P<key>[0-9a-f]{64})")
# The parts of a unit an evidence line can record, and so the parts a pull request may have checked elsewhere.
# This tuple is the ONE place that set is written: vm_evidence_keys below refuses a plan that marks any other part
# to check, and the queue check that measures a pull request before it is enqueued asks the base's tools for it
# (its evidence_names) before it sends the first build-cluster job, so the set that queue check spends build-cluster
# time under and the set the gate accepts are one.
#   `findings` is not in it.  No plan has carried a findings part to this route, and a part whose key no evidence
# line records can only end in the refusal below; naming it costs a word here when one appears.  Until 2026-11-11
# `counterexamples` was not in it either, and #2479's plan -- 2,175 units with the parts [build] and the eight
# FFmpeg decoder targets of OSSV-367 with [build, counterexamples] -- was refused after 41,043 s and 2,042
# build-cluster jobs, with nothing enqueued (the report on OSSV-373, 2026-11-11 06:33Z).
HANDLED_PARTS = ("build", "counterexamples")
# The id of a checker, as keys.checker gives it and as a marker's `<!-- vm-evidence-checker id=<64 hex> -->` line
# carries it (vm_evidence_checker).
CHECKER_ID = re.compile(r"[0-9a-f]{64}")
# Ruling 16 (OSS Verify, 2026-11-01): main's checker at pull request 449's merge (2026-10-31), under which the VM
# checks of record ran, and at pull request 549's commit (2026-11-01) (keys.checker of each).
ONLY_CHECKER = ("6d15b1f1a2bd82ec4dc93752b90672434f1e5658f5fbdac8184de52595a5334b",
                "416c41fb27ae28c1701639ba9ca83898fdecb78b26faa0dd744ba0b8575ef544")
# Ruling 20 (OSS Verify, 2026-11-01, amended the same day and on 2026-11-02, when the train dropped the reading
# change and with it the one-reading-per-pair rule of rules.py): what the W2 train moves in every unit's key and
# nothing else.  keys.VERSION, which the train raises to 3; the dune-path component, which it adds; the checker
# id, since the train changes 9 files of the checker (keys.checker of the train's tools, and main's before it,
# which is ONLY_CHECKER[1]); and the theories id, since the train adds theories/Premises.v.  Each is pinned, so a
# later change to the checker or to theories/ gives an id these do not name and ends ruling 20 by itself
# (_before_the_train returns None).  Never re-pin these to extend it: a new pair needs the OSS Verify lead's
# ruling.  test_keys.VmEvidence reads them back at the commit that wrote them, so such a change fails nothing.
BEFORE_THE_TRAIN = "2"
AFTER_THE_TRAIN_CHECKER = "f1800c27cab27dded55e606b4f2a99f33b7d7a0bc873e25fde0ca176356b10c1"
AFTER_THE_TRAIN_THEORIES = ("dff080d6cdccfdb3e9c481ed95ddeead6e386b734e1fcda96fa810071f0e4adc"
                            " 613a5ee83381ddf6fd5239404cb75c65641a85f50f5416e91578101b90ba607c")
BEFORE_THE_TRAIN_THEORIES = ("e2114ed52f49c4031474bd34d719b0ce02a0723acca8851559f189a939124e3a"
                             " 6ceebc312f26592ba54bab60eb6dd0abe8a334c0a925b6f5e5a6d8c9f7c3a52d")


def _before_the_train(comp):
    """The components comp as they were before the W2 train, or None when they are not this train's: its version
    component back at BEFORE_THE_TRAIN, no dune-path component, the checker id back at main's (ONLY_CHECKER[1])
    and the theories id back at BEFORE_THE_TRAIN_THEORIES (ruling 20).

    A part whose checker or theories id is not the train's is no part this ruling knows,
    and gets None: the two ids are pinned exactly, so only the tree the ruling was granted for is read back, and
    the first later change to the checker or to theories/ ends it.  Every other component is comp's own.  The
    difference lives here, in the file the pull request after N6 removes, and keys.py knows of no formula but
    today's."""
    if comp.get("checker") != AFTER_THE_TRAIN_CHECKER or comp.get("theories") != AFTER_THE_TRAIN_THEORIES:
        return None
    was = {"version": BEFORE_THE_TRAIN, "checker": ONLY_CHECKER[1], "theories": BEFORE_THE_TRAIN_THEORIES}
    return {name: was.get(name, value) for name, value in comp.items() if name != "dune-path"}


def ruling_16_allows(comp, recorded):
    """Whether a part whose key here differs from the key `recorded` may still be skipped: ruling 16 allows one
    difference, the checker component alone, and only from ONLY_CHECKER[0] to ONLY_CHECKER[1].  True exactly when
    this part's checker is the second and the key of these components with the first is the recorded one, which no
    other difference survives.

    The exception ends with the event it was granted for: it is removed, with this function and its callers' lines,
    by the pull request that follows the VM corpus run N6 passing on post-train main (OSS Verify's Legion controller
    tracks it).
    Its callers are rulings_allow below, which vm_evidence_keys and the plan job's elsewhere step in
    .github/workflows/pr.yml call over the same parts to find the key that takes a queue entry out, and which
    vm_evidence_units calls to judge the markers a release check reads.
    Until then a unit checked of record under the older checker is not re-checked for the checker alone."""
    old, new = ONLY_CHECKER
    return comp.get("checker") == new and keys.key_of(dict(comp, checker=old)) == recorded


def ruling_20_allows(comp, recorded):
    """Whether a part whose key here differs from the key `recorded` may still be skipped under ruling 20 (the OSS
    Verify lead, 2026-11-01, amended the same day; it mirrors ruling 16): the recorded key is the key these very
    components give as they stood before the W2 train.  A check of record that ran before the train measured the
    same tree, and the train moves three things in every unit's key without touching what any check reads: the
    key's formula (keys.VERSION 3 and the dune-path component), the checker id (the train changes 9 files of the
    checker), and the theories id (the train adds theories/Premises.v, a pure addition: no existing theory moves,
    so no proof of a merged unit reads anything new).  _before_the_train takes those three back, pinned, and
    nothing of what a check reads is forgiven: one changed proof file, statement, image, axiom list, project row or
    dune-project moves a component, and no ruling brings the two keys together again.

    Ruling 16 holds inside it, for a check of record that ran under main's older checker as well: it is asked of
    the same pre-train components, so the two exceptions meet in one place and neither repeats the other's rule.

    One thing the keys do not carry: until N6 passes, a hand-written dune file of a unit's build path merged after
    the train is not built with the proofs a pre-train marker covers, since that marker's check of record ran
    before it; check_hand_dune bounds such a file to one that can only fail a build, and N6 is the backstop.

    What stands behind it is N6: the build-cluster corpus run of record on post-train main re-checks every unit merged
    under this ruling, so a key this accepts is a check deferred to N6, never a check dropped.  It ends as ruling
    16 does, and with it: the pull request that follows N6 passing (OSS Verify's Legion controller tracks it) removes
    both, these functions, the table below and its callers' lines.  Nothing of either is in keys.py."""
    pre = _before_the_train(comp)
    return pre is not None and (keys.key_of(pre) == recorded or ruling_16_allows(pre, recorded))


# The exceptions a key that differs from its evidence line may still stand under, in the order they are asked: each
# a name for the message vm_evidence_keys writes (and the line vm_evidence_units writes) and the predicate that
# answers.  Ruling 16 comes first, since it forgives the checker alone and so says the less of the two.
RULINGS = (("ruling 16's checker pair", ruling_16_allows), ("ruling 20's pre-train tree", ruling_20_allows))


def rulings_allow(comp, recorded):
    """The name RULINGS gives the first exception that lets a part whose key differs from `recorded` be skipped, or
    "" when none does, so one call answers for every ruling and the step that reports names the one it used."""
    return next((name for name, allows in RULINGS if allows(comp, recorded)), "")


def _generated_readme(path):
    """Whether path is a README.md `oft generate` renders and no check reads: a fuzz target's,
    projects/<p>/<h>/README.md (the statement folder is the same in both layouts, layout.statement_dir, so there is
    nothing for layout.canonical to move), or its project's, projects/<p>/README.md.  No key holds either: the
    statement folder's component drops its README.md (unitpaths.HARNESS_DROP, "generated, and no check reads it"),
    and a project's component is its project.yaml and its fuzz targets' harness.yaml alone
    (unitpaths.project_files: "Its README.md, directly in projects/<p>/, is generated, and no check reads it";
    keys._project: "a proof re-renders the README, which no check reads").
    A folder of projects/<p>/ that is no fuzz target's (layout.NOT_A_HARNESS) has no README of this kind."""
    parts = path.split("/")
    if parts[0] != "projects" or parts[-1] != "README.md":
        return False
    return len(parts) == 3 or (len(parts) == 4 and parts[2] not in layout.NOT_A_HARNESS)


def paths_a_check_reads(changed):
    """Of the paths changed, those whose change can move a verdict the keys do not already hold.  Ten kinds cannot:
    a file of a unit's own proofs folder in either layout (layout.is_change and layout.canonical), which only that
    unit's build reads -- a check reads no file of another unit, so every proof library a unit's check may read is in
    that folder (tools/oft/unitpaths.py) -- and whose id that unit's build key holds, so vm_evidence_keys catches any
    change to it, but for what unitpaths.PROOFS_DROP leaves out of that key (the build record's prose, its licence
    evidence and its evidence index), which no rule a check runs and no build opens, so a change there can
    move no verdict either;
    CHANGELOG.md, which no check opens; a file of tools/ that no check opens
    (keys.not_the_checker); a file of dev/enroll/, the enrollment scripts (ENROLLMENT_SCRIPTS), which enroll.yml and
    enroll-build.yml run and no check opens; a file of dev/licence/, the shared licence-record generator
    (LICENCE_GENERATOR), which no check opens; a file of dev/stream/, the stream's operational tools (STREAM_TOOLS),
    which the stream's boxes run, pr.yml's stream_tools and cluster_tests jobs check, and no check of a proof opens; a
    file of dev/gateway-model/, the gateway's formal model (GATEWAY_MODEL), which no check opens but that of a unit
    whose dependency file names it, whose build key holds the model's theories/ (keys.keys, the component
    dependency:dev/gateway-model), so vm_evidence_keys asks a marker for that unit's new key and catches any change to
    them, as it does for a unit's proofs folder, or its workflow (GATEWAY_MODEL_WORKFLOW), which no check opens; a
    file of dev/evals/, the tools
    that run the evals (EVALS), or the paired run's workflow (EVALS_WORKFLOW), which no check opens; the build
    service's release-test workflow (BUILD_SERVICE_WORKFLOW), which `oft check` does not open; and a fuzz target's or
    a project's generated README.md, which no key holds and no check opens (_generated_readme), and which a proof
    re-renders with its statement's new status.
    Everything else counts, a statement, theories/, the shared proof library common/ (a change brings it, but it is
    no unit's own: every unit that opts in to it reads it),
    toolchain/, .github/, release.yaml, dune-project, a counterexample, a finding and a projects/<p>/unpatched.yaml
    among them: a counterexamples or findings part is checked in CI, and no VM evidence line records its key.

    An empty path (a trailing newline of the changed list) is no path and counts for nothing."""
    out = []
    for path in changed:
        if not path or path == "CHANGELOG.md" or path in (GATEWAY_MODEL_WORKFLOW, EVALS_WORKFLOW) \
                or path == BUILD_SERVICE_WORKFLOW or keys.not_the_checker(path) \
                or path.startswith((ENROLLMENT_SCRIPTS, LICENCE_GENERATOR, STREAM_TOOLS, GATEWAY_MODEL, EVALS)) \
                or _generated_readme(path):
            continue
        parts = layout.canonical(path).split("/") if layout.is_change(path) else []
        if len(parts) > 4 and parts[0] == "projects" and parts[3] == "proofs":
            continue
        out.append(path)
    return out


def vm_evidence_checker(checker, lines):
    """Why the group's evidence markers do not stand for runs under the checker `checker`, or "" when each marker
    names exactly it.  `checker` is keys.checker of the merge tree this group checks, read with the base's tools;
    `lines` are `<pull request> <id>...` lines, one per pull request of the group, carrying the ids that pull
    request's marker gave on its `<!-- vm-evidence-checker id=<64 hex> -->` lines, in the marker's own order.

    A key says nothing about the tools that computed it.  On 2026-11-06 a lane posted markers whose keys were
    computed with main's tools while its build-cluster runs had executed the pull request heads' older tools, from
    before #2109 moved keys.checker (main's was 7e50363e1a34, the runs' were 924ec654, ec73f922 and 746226f8): the keys
    matched although no run had used main's checker.  So a marker names the checker its run actually used, and a
    marker with no such line, with more than one, or with another id leaves the group its checks (the OSS Verify
    lead, 2026-11-06 18:10Z).  Reading no pull request at all refuses too, so that a group whose markers were
    never read cannot pass here."""
    if not CHECKER_ID.fullmatch(checker or ""):
        return "the checker of the tree this group checks is no checker id: %r" % checker
    seen = 0
    for line in lines:
        fields = line.split()
        if not fields or not fields[0].isdigit() or not all(CHECKER_ID.fullmatch(f) for f in fields[1:]):
            return "a checker line is not one pull request and the ids its marker named: %r" % line.strip()
        pull, ids = fields[0], fields[1:]
        if len(ids) != 1:
            return ("pull request %s's evidence comment names %d checker ids%s, and the tree this group checks "
                    "has checker %s" % (pull, len(ids), (": " + " ".join(ids)) if ids else "", checker))
        if ids[0] != checker:
            return ("pull request %s's evidence comment names checker %s and the tree this group checks has "
                    "checker %s" % (pull, ids[0], checker))
        seen += 1
    if not seen:
        return "no pull request of this group was read for the checker its marker names"
    return ""


def evidence_unit(unit, part):
    """The name an evidence key line carries for PART of UNIT.

    A unit's `build` is named by the unit alone, which is what every marker written before 2026-11-11 carries and
    what `<!-- vm-evidence-key unit=<p>/<h> key=<64 hex> -->` has always meant; any other handled part is
    `<unit>:<part>`.  A unit id holds no `:` (the check-of-record reader's UNIT_ID), so no part name can be read
    as a unit, and `<unit>:<part>` still matches KEY_LINE here and the `unit=(?<unit>[^ ]+)` capture pr.yml's
    elsewhere step takes the key lines with, so the marker's shape and the workflow that reads it are unchanged.

    Rule 3a's own reading is unchanged too: it dates a unit's proofs from the sentence of a check-of-record
    paragraph that names the unit, and the queue check's marker writes no check-of-record sentence for a part
    that is not a build (its marker_text)."""
    return unit if part == "build" else "%s:%s" % (unit, part)


def vm_evidence_keys(planned, lines, checker, checker_lines):
    """(True, what was measured) when every part planned marks for checking is of a kind an evidence line can
    record and carries here the key an evidence line recorded for it, and every marker names the checker the
    group's tree holds, else
    (False, why).  planned is `oft plan`'s parts, lines the `<name> <key>` lines of the group's evidence comments,
    checker keys.checker of the merge tree this group checks and checker_lines the `<pull request> <id>...` lines
    vm_evidence_checker reads.

    The checker is asked first, since a key alone does not say which tools computed it (vm_evidence_checker).
    A part's content key holds everything its check reads (keys.py), so equal keys say that nothing moved between
    the tree the check of record ran on and this one.  An evidence line records ONE PART's key, under the name
    evidence_unit gives it, so a plan that marks a part of a kind no evidence line can record (HANDLED_PARTS)
    leaves the group its checks, and so does a planned part with no line of its own, or two
    lines for one part that disagree (two pull requests of one group touching it).  A key that differs is false
    here too, but the workflow answers it before this function, except for a unit two pull requests recorded,
    which it leaves here: the plan step fails for the group's last entry, whose pull request recorded that key, so
    the queue takes that entry out instead of checking a tree its owner never measured
    (.github/workflows/pr.yml, the plan job's elsewhere step)."""
    refused = vm_evidence_checker(checker, checker_lines)
    if refused:
        return False, refused
    recorded = {}
    for line in lines:
        m = KEY_LINE.fullmatch(line.strip())
        if not m:
            return False, "an evidence line is not one unit and one key: %r" % line.strip()
        if recorded.setdefault(m.group("unit"), m.group("key")) != m.group("key"):
            return False, "%s has two evidence lines of its own, with different keys" % m.group("unit")
    parts = [p for p in planned if p.get("check")]
    if not parts:
        return False, "the plan marks no part to check"
    other = sorted({p["part"] for p in parts} - set(HANDLED_PARTS))
    if other:
        return False, "the plan marks %s to check, which no evidence line records" % ", ".join(other)
    by_ruling = {name: [] for name, _allows in RULINGS}
    for part in parts:
        unit, key, comp = part["unit"], part["key"], part["components"]
        named = evidence_unit(unit, part["part"])
        was = recorded.get(named)
        if was is None:
            return False, "%s has no key line in its pull request's evidence comment" % named
        if was == key:
            continue
        ruling = rulings_allow(comp, was)
        if ruling:
            by_ruling[ruling].append(named)
            continue
        return False, "%s: its key at this group head is %s and its evidence comment recorded %s" % (named, key, was)
    return True, _parts_line(len(parts), by_ruling)


def _parts_line(count, by_ruling):
    """The log's line for COUNT parts that each carry the key their check of record ran on, with one
    `; k by <ruling>: <names>` part for each ruling of BY_RULING ({name: [evidence names]}, in RULINGS' order) that let
    a part stand: vm_evidence_keys' line in pr.yml's plan log, and vm_evidence_units' in release-check.yml's
    release-check log.  The stream's check-of-record reader's KEYS_LINE and RULING_PART read it, so its words stay."""
    return ("%d part(s), each with the key its check of record ran on" % count
            + "".join("; %d by %s: %s" % (len(units), name, " ".join(units))
                      for name, units in by_ruling.items() if units))


def _read_for(marker):
    """How a reason names what MARKER was read for: its pull request, or the commit a release check reads."""
    return "commit %s" % marker.get("head") if marker.get("pr") is None else "pull request %s" % marker["pr"]


def _other_checker(marker, checker):
    """Why MARKER stands for no run under CHECKER, or "" when its checker lines name exactly that id: a marker with
    no checker line, with two or more, or with another id.  A key says nothing about the tools that computed it: on
    2026-11-06 a lane posted markers whose keys were computed with main's tools while its build-cluster runs had
    executed the pull request heads' older tools, and the keys matched although no run had used main's checker.  So a
    marker names the checker its run used, and only that one stands (the OSS Verify lead, 2026-11-06 18:10Z)."""
    ids = list(marker.get("checkers") or ())
    if len(ids) != 1:
        return "%s's marker names %d checker ids%s" % (_read_for(marker), len(ids),
                                                       (": " + " ".join(ids)) if ids else "")
    return "" if ids[0] == checker else "%s's marker names checker %s" % (_read_for(marker), ids[0])


def vm_evidence_units(planned, markers, checker, base_checker):
    """The verdict of each unit with a part to check: whether a marker's check of record stands for it here, so that
    no check job of this run checks it, and when none does, why, and whose marker falls short.  release-check.yml's
    release-check job, in the internal repository, asks it for the units of the plan's `cluster` alone, of the marker
    on its commit; no other workflow or tool calls it.  A pull request's run and a merge queue group are judged by
    vm_evidence_keys, one answer for the whole run.

    planned       `oft plan`'s parts (plan.json's `parts`); the parts it marks to check are the ones judged
    markers       the markers read, in order (a release check reads one, for its commit): {"pr": <n> or None for a
                  commit's, "head", "url": None when the comment reader found no marker, "mode", "keys": [(name,
                  key), ...] of its key lines, "checkers": [id, ...] of its checker lines, "why": the reader's
                  reason when it found none}
    checker       keys.checker of the tree this run checks, base_checker that of its base, each with the base's
                  tools (a release check gives its commit's own, by its own tools, as both)

    Returns {"units": {unit: {"covered", "by", "reason", "short"}}, "parts_line": text}, the units in plan order.

    A part is covered by a marker that names exactly one checker, `checker`, and has a key line under the name
    evidence_unit gives the part whose key is the part's key here, or one a ruling allows (rulings_allow).  A
    unit is covered when each of its parts to check is, by one marker or by several; `by` is then the index of
    each marker that covers one of its parts, and it is empty for a unit not covered.  The answer is per unit, since
    a release check asks it of the long units its hosted jobs do not check, and checks every other unit on them.  A
    part of a kind no marker records (HANDLED_PARTS) is never covered.

    A change whose tree has another keys.checker than its base's has no unit covered: a marker names the checker
    its run ran, which is the change's own, and a change is not judged by its own checker; its route is the
    migration pin (tools/oft/migration-pin.yaml).  A checker that is no checker id covers nothing either.

    Otherwise an uncovered unit's reason is that of its uncovered part whose class comes first in this order, the
    first such part in plan order among equals:
      no marker                 a marker was not read: each such pull request or commit, with its why
      a part no marker records  the part is of no kind of HANDLED_PARTS
      another checker           only markers whose checker lines name no checker, two or more, or another one have
                                a key line that would cover it
      a key that differs        a key line names another key and no ruling allows it: both keys
      no key line               no marker has a key line for it
    `short` names the pull requests whose markers leave the unit uncovered: each whose marker was not read, whose
    checker lines are wrong where its key line would cover a part, or whose key line names another key; and for a
    part no such marker touches, every pull request read, since which one's change moved it is not known here.  It
    is empty for a covered unit, and when the checker decides, since no marker can cover a unit then.

    parts_line is the log's line for the parts of the covered units, in vm_evidence_keys' words (_parts_line): `N
    part(s), each with the key its check of record ran on`, with `; k by <ruling>: <names>` for each ruling used; ""
    when no unit is covered.  A covered part of a unit not covered is not counted: no check job checks that unit
    either, since release-check.yml, the one caller, took it out of its hosted plan, and its release-check job fails
    for it."""
    rows = [p for p in planned if p.get("check")]
    units = list(dict.fromkeys(p["unit"] for p in rows))

    def none_covered(reason):
        return {"units": {u: {"covered": False, "by": [], "reason": reason, "short": []} for u in units},
                "parts_line": ""}

    for what, given in (("the tree this run checks", checker), ("its base", base_checker)):
        if not CHECKER_ID.fullmatch(given or ""):
            return none_covered("the checker of %s is no checker id: %r" % (what, given))
    if checker != base_checker:
        return none_covered("the change moves keys.checker from %s to %s; a change is not judged by its own checker, "
                            "and its route is the migration pin" % (base_checker[:12], checker[:12]))
    unread = [i for i, m in enumerate(markers) if not m.get("url")]
    # each marker read: why its checker lines do not name this tree's checker alone ("" when they do), and the keys
    # its key lines give each name
    refused = {i: _other_checker(m, checker) for i, m in enumerate(markers) if m.get("url")}
    recorded = {i: {} for i in refused}
    for i in refused:
        for name, key in markers[i].get("keys") or ():
            recorded[i].setdefault(name, []).append(key)
    everyone = list(range(len(markers)))

    def judge(row, named):
        """The markers that cover ROW, each with the ruling it needed ("" for an equal key), and, when none does,
        (the place of its class in the order above, its reason, the markers at fault)."""
        key, cover, wrong, differs = row["key"], [], [], []
        for i in (refused if row["part"] in HANDLED_PARTS else ()):
            said = recorded[i].get(named, [])
            allowed = "" if key in said else next(filter(None, (rulings_allow(row["components"], k) for k in said)), "")
            if key not in said and not allowed:
                differs += [(i, k) for k in said]
            elif refused[i]:
                wrong.append(i)
            else:
                cover.append((i, allowed))
        stale = [i for i, _k in differs]
        if cover:
            return cover, None
        if unread or not markers:
            return [], (0, "no marker was read" + ("" if not unread else " for " + "; ".join(
                "%s (%s)" % (_read_for(markers[i]), markers[i].get("why") or "no reason given") for i in unread)),
                unread + wrong + stale)
        if row["part"] not in HANDLED_PARTS:
            return [], (1, "the plan marks %s to check, a part no marker records" % named, everyone)
        if wrong:
            return [], (2, "%s has its key only in a marker of another checker than this tree's %s: %s"
                        % (named, checker, "; ".join(refused[i] for i in wrong)), wrong + stale)
        if differs:
            return [], (3, "%s has a key that differs: its key here is %s and %s" % (named, key, "; ".join(
                "%s's marker recorded %s" % (_read_for(markers[i]), k) for i, k in differs)), stale)
        return [], (4, "%s has no key line in the marker%s of %s" % (
            named, "s" if len(markers) > 1 else "", ", ".join(_read_for(m) for m in markers)), everyone)

    judged, of = [], {unit: [] for unit in units}
    for row in rows:
        named = evidence_unit(row["unit"], row["part"])
        cover, miss = judge(row, named)
        judged.append((row, named, cover))
        of[row["unit"]].append((cover, miss))
    verdicts = {}
    for unit, parts in of.items():
        missed = [miss for _cover, miss in parts if miss]
        if missed:
            fault = sorted({i for _class, _why, at in missed for i in at})
            verdicts[unit] = {"covered": False, "by": [], "reason": min(missed, key=lambda m: m[0])[1],
                              "short": list(dict.fromkeys(markers[i]["pr"] for i in fault
                                                          if markers[i].get("pr") is not None))}
        else:
            verdicts[unit] = {"covered": True, "by": sorted({i for cover, _miss in parts for i, _ruling in cover}),
                              "reason": "", "short": []}
    counted, by_ruling = 0, {name: [] for name, _allows in RULINGS}
    for row, named, cover in judged:
        if verdicts[row["unit"]]["covered"]:
            counted += 1
            if all(ruling for _i, ruling in cover):
                by_ruling[cover[0][1]].append(named)
    return {"units": verdicts, "parts_line": _parts_line(counted, by_ruling) if counted else ""}


# The corpus check table, and CORPUS_BEFORE_JOB, the rows it held when pr.yml's corpus_rows job came: their count, and
# the sha256 of their cells, each row's cells joined by tabs and ended by a newline, in table order, as UTF-8.  That
# job recomputes each row a pull request adds before it merges and refuses a change to a row the base has, so only
# the rows after those were recomputed, and the table must begin with those rows (corpus_passes).  pr.yml's elsewhere
# step names the same rows in a copy of its own (before_job_rows, before_job_sha256).
CORPUS_TABLE = "dev/stream/data/corpus-checks.tsv"
CORPUS_COLUMNS = ("run", "run_commit", "unit", "key", "job", "result")
CORPUS_BEFORE_JOB = (4346, "ca15cf5704b2638bfb79046f6c72faa49f6cfdb79acabd7771e2f431beaa4d00")
# a deferred part's why, then the runs of its pass rows
DEFERRED_WHY = "deferred: %s records a pass of this key in run(s) " % CORPUS_TABLE
# a run_commit as the table's writer writes it and the check-of-record tool reads it: a full commit id
COMMIT_ID = re.compile(schema.SCALARS["commit"])
# what is said of a pass row whose run_commit is no commit of the clone (held_commits), then those run_commits
UNHELD_WHY = "a run_commit that is not the full id of a commit this clone holds or could fetch from origin"
# what is said of a pass row whose job is not a build-cluster run, `<prefix>/<run>` with the prefix `cluster/` or the
# build cluster's old word (pack.RUN_ID), then those jobs
NO_RUN_WHY = "a job that is not a build-cluster run, cluster/<run> or a run recorded under the old word"
# the seconds the fetches of held_commits may take, together
FETCH_SECONDS = 120


class NotRecomputed(ValueError):
    """The corpus check table does not begin with the rows it held when the corpus_rows job came (CORPUS_BEFORE_JOB),
    so no row of it can be told to be one the corpus_rows job recomputed (corpus_passes)."""


def held_commits(repo, ids):
    """The ids of IDS that name a commit of the git repository at REPO: each a full commit id (COMMIT_ID) whose object
    there is a commit, not a tree, a blob or a tag.  A short id or a ref name is none, though git resolves it, and so
    is any other text; no id but a full commit id is handed to git, so a cell of the table never reaches `git fetch`'s
    command line as an option.

    Each full id REPO does not hold is first asked of its `origin` by that id, in ONE `git fetch`, then each alone
    when that one failed (an id origin has not got fails the whole fetch), all within FETCH_SECONDS.  A row's commit
    is often on no branch: a rows pull request merges through the queue, which squashes, so only a ref such as
    refs/ossv/queue-check/<pr>/<sha> holds it.  In a shallow clone, as pr.yml's plan job checks out head/ one commit
    deep, the fetch is one commit deep too: without a depth it would bring the commit's whole history.  For the same
    reason git never fetches a missing object on its own here (GIT_NO_LAZY_FETCH): in a partial clone, looking an
    object up would fetch it with all of its history.  An id still not held after the fetches is none."""
    ids = list(dict.fromkeys(i for i in ids if COMMIT_ID.fullmatch(i)))
    look = dict(os.environ, GIT_NO_LAZY_FETCH="1")

    def commits(asked):
        if not asked:
            return set()
        done = subprocess.run(["git", "-C", repo, "cat-file", "--batch-check=%(objectname) %(objecttype)"],
                              input="".join(i + "\n" for i in asked), capture_output=True, text=True, env=look)
        if done.returncode != 0:
            raise ValueError("git cat-file --batch-check in %s: %s" % (repo, done.stderr.strip()))
        return {i for i, line in zip(asked, done.stdout.splitlines()) if line == i + " commit"}

    held = commits(ids)
    absent = [i for i in ids if i not in held]
    if not absent:
        return held
    shallow = subprocess.run(["git", "-C", repo, "rev-parse", "--is-shallow-repository"], capture_output=True,
                             text=True).stdout.strip() == "true"
    deadline = time.monotonic() + FETCH_SECONDS

    def fetched(asked):
        left = deadline - time.monotonic()
        if left <= 0:
            return False
        try:
            return subprocess.run(["git", "-C", repo, "fetch", "--quiet", "--no-tags"]
                                  + (["--depth=1"] if shallow else []) + ["origin"] + asked, capture_output=True,
                                  env=dict(os.environ, GIT_TERMINAL_PROMPT="0"), timeout=left).returncode == 0
        except subprocess.TimeoutExpired:
            return False

    if not fetched(absent) and len(absent) > 1:
        for i in absent:
            fetched([i])
    return held | commits(absent)


def corpus_passes(table, before, where, repo):
    """({(unit, key): {run, ...}} of the `pass` rows of TABLE, the corpus check table's text, after its first rows,
    those BEFORE names by their count and the sha256 of their cells (CORPUS_BEFORE_JOB's form), each whose job is a
    build-cluster run and whose run_commit names a commit of the git repository at REPO (held_commits);
    {(unit, key): {run_commit, ...}} of the other `pass` rows after them of a
    build-cluster run, whose run_commit names no such commit; {(unit, key): {job, ...}} of the `pass` rows after them
    whose job is not a build-cluster run).  A run_commit is the commit the row's run checked, so a row at no commit
    REPO holds or can fetch says nothing of a tree.  A job is a build-cluster run when it is `<prefix>/<run>` with the
    prefix `cluster/`, or the build cluster's old word in a row recorded before the rename (pack.RUN_ID), the only job
    the check-of-record tool reads a row's check of record from.  The table's writer
    refuses both kinds of row, but the table is a file a change can edit, so it is held to them here too.  TABLE is
    read by pack.table_lines, so a line that is no row, no comment and no blank (a row with no job cell among them) is a
    ValueError that names WHERE; a TABLE whose first rows are fewer than BEFORE's count, or hash to another sha256, is
    NotRecomputed: no tool read those rows back, and only a row after them was recomputed."""
    rows = [cells for _line, cells in pack.table_lines(table, CORPUS_COLUMNS, where) if cells]
    count, sha256 = before
    first = rows[:count]
    if len(first) < count or hashlib.sha256("".join("\t".join(cells) + "\n" for cells in first)
                                            .encode("utf-8")).hexdigest() != sha256:
        raise NotRecomputed("the base table does not begin with the %d row(s) it held at the commit that added the "
                            "corpus_rows job (#2636)" % count)
    later, no_run = [], {}
    for cells in rows[count:]:
        _run, _commit, unit, key, job, result = cells
        if result != "pass":
            continue
        if pack.RUN_ID.fullmatch(job):
            later.append(cells)
        else:
            no_run.setdefault((unit, key), set()).add(job)
    held = held_commits(repo, [commit for _run, commit, _unit, _key, _job, _result in later])
    passed, unheld = {}, {}
    for run, commit, unit, key, _job, _result in later:
        if commit in held:
            passed.setdefault((unit, key), set()).add(run)
        else:
            unheld.setdefault((unit, key), set()).add(commit)
    return passed, unheld, no_run
