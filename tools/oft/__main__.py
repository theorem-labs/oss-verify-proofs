"""./oft <command> ...  (see tools/oft/README.md)"""
import argparse
import json
import os
import re
import sys
import tempfile

# The packages tools/oft/requirements.txt pins are no part of the interpreter: ./oft runs with the ones the
# environment has, else in a virtual environment of its own that it builds once from that file (./oft, and
# tools/oft/README.md).  Where it reaches a missing one anyway, the run must say which requirement it is and
# where it was looked for.  `oft lint` imports idna only to map a host, and does it in a worker process
# (lint.forked_map), which re-raises it here: a bare ModuleNotFoundError there named neither.
# {import name: the distribution requirements.txt pins}; tools/oft/tests/test_wrapper.py holds it to that file.
REQUIREMENTS = {"idna": "idna", "yaml": "PyYAML"}


def _missing_requirement(e):
    """The message for a ModuleNotFoundError about a pinned requirement: the requirement, the line of
    requirements.txt that pins it, every directory that was looked in, and the two ways to install it.  None for an
    error about anything else, which is a fault of the tools and must keep its traceback."""
    named = e.name
    if not named:
        # an exception that came back from a worker process without its name attribute (concurrent.futures)
        found = re.search(r"No module named '([^']+)'", str(e))
        named = found.group(1) if found else ""
    top = named.split(".")[0]
    if top not in REQUIREMENTS:
        return None
    dist = REQUIREMENTS[top]
    req = os.path.join(os.path.dirname(os.path.abspath(__file__)), "requirements.txt")
    pin = None
    try:
        with open(req, encoding="utf-8") as f:
            pin = next((l.rstrip().rstrip("\\").rstrip() for l in f
                        if re.match(r"%s\s*==" % re.escape(dist), l, re.I)), None)
    except OSError:
        pass
    said = ["oft: the pinned requirement %s is not installed: `import %s` found nothing." % (dist, top)]
    if pin:
        said.append("%s pins it as `%s`." % (req, pin))
    said.append("Looked in:")
    said += ["  %s%s" % (p or os.getcwd(), "" if os.path.isdir(p or os.getcwd()) else "   (no such directory)")
             for p in sys.path]
    said += ["Install it in one of the two ways ./oft reads (tools/oft/README.md):",
             "  - have `uv` on PATH and run ./oft again: it builds the pinned environment once, under "
             "${OFT_VENV_ROOT:-${XDG_CACHE_HOME:-$HOME/.cache}/oft-venv}, and every later run reuses it with no "
             "network. Building it needs a network once.",
             "  - or install the pinned packages yourself and put them on PYTHONPATH:",
             '      python3 -m pip install --require-hashes --target "$HOME/oft-pydeps" -r '
             "tools/oft/requirements.txt",
             '      PYTHONPATH="$HOME/oft-pydeps" ./oft ...']
    return "\n".join(said)


try:
    from . import (approvals, change_ledger, check, check_run, classify, contracts, fetch, generate, ledger, lint,
                   lps_impact, nsrename, plan, port, prove, release_tree, render, revisions, schema, symbols)
except ModuleNotFoundError as _e:
    _said = _missing_requirement(_e)
    if _said is None:
        raise
    sys.exit(_said)


def _root(a):
    return os.path.abspath(a.root)


# --jobs: a number of processes, 1 or more.  One definition, in lps_impact, which every subcommand's --jobs and
# --proof-jobs take their type from.
_processes = lps_impact.positive("number of processes")


def _gib(s):
    """--max-rss-gib: a number of GiB above 0."""
    try:
        n = float(s)
    except ValueError:
        n = 0
    if not n > 0:
        raise argparse.ArgumentTypeError("%r is not a number of GiB above 0" % s)
    return n


def _post_check(s):
    """--post-check and --post-check-optional: OWNER/REPO@SHA, a GitHub repository and the full id of a commit of it,
    as (repository, id)."""
    got = check_run.target(s)
    if got is None:
        raise argparse.ArgumentTypeError("not OWNER/REPO@SHA, a GitHub repository and the full commit id (40 "
                                         "lower-case hex digits) of its pull request's head: %r" % s)
    return got


def _pull_request(s):
    """--pull-request: the URL of a pull request on GitHub (check_run.PULL_REQUEST)."""
    if check_run.PULL_REQUEST.fullmatch(s) is None:
        raise argparse.ArgumentTypeError("not https://github.com/OWNER/REPO/pull/N: %r" % s)
    return s


def cmd_generate(a):
    return generate.run(_root(a), check=a.check, shared=a.shared)


def _changed(path):
    """The paths the file of --changed lists, one per line; None with no file."""
    if not path:
        return None
    with open(path, encoding="utf-8") as f:
        return [l.strip() for l in f if l.strip()]


def _lint_refusal(a):
    """Why the flags of `oft lint` do not go together (plan D6), or None."""
    if a.projects:
        given = [flag for flag, value in (("--changed", a.changed), ("--base", a.base), ("--pr-kind", a.pr_kind),
                                          ("--changed-only", a.changed_only), ("--pending-base", a.pending_base))
                 if value is not None]
        given += ["--skeleton"] * a.skeleton + ["--cross-project"] * a.cross_project
        if given:
            return ("--project takes no %s: its input files (oft lint-inputs) hold what --changed, --pr-kind, "
                    "--changed-only and --pending-base give its rules, and --base, --skeleton and --cross-project "
                    "are the cross-project mode's" % ", ".join(given))
        if a.inputs is None:
            return "--project needs --inputs DIR, the folder of the input files that oft lint-inputs writes"
    elif a.inputs is not None:
        return "--inputs is the per-project mode's: name its projects with --project"
    return None


class _Stdout:
    """The report of `oft lint` when --report names the file of its own standard output (`--report /dev/stdout >
    out.txt`, or the path of out.txt itself): written through sys.stdout, after the lines the lint printed.  A second
    open() of that file would start at its own offset 0, and "w" would empty it: the report would be written over
    those lines, and over what a `>>` file held before.  It is written as UTF-8, as the file opened by path would be
    (the text layer is flushed first, so the order of the lines holds).  close() flushes sys.stdout and leaves it
    open."""

    def write(self, text):
        sys.stdout.flush()
        return sys.stdout.buffer.write(text.encode("utf-8"))

    def close(self):
        sys.stdout.flush()
        sys.stdout.buffer.flush()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()


def _open_output(path):
    """(file, None), file the file at path (the value of --report) opened for writing, or (None, `--report PATH:
    why`) when it cannot be opened.  `oft lint` opens its report before the run, as argparse.FileType does, and
    refuses one it cannot open as a usage error (exit 2), not after a run of minutes that then fails to write; it
    writes the report through the file after the run.  What open() takes is taken (/dev/stdout, the /dev/fd/N of a
    pipe, a file that may be written in a folder that may not), and what it refuses is refused (a folder, a path below
    a file, a link into no folder); the file is made, or emptied, here.  A path that names the file of this process's
    standard output is not opened again: its file is a _Stdout."""
    try:
        if os.path.samestat(os.stat(path), os.fstat(sys.stdout.fileno())):
            return _Stdout(), None
    except (OSError, ValueError):
        # not stdout: no file at path (open() then makes it or says why not), or a sys.stdout with no file descriptor
        # (a StringIO's fileno() raises io.UnsupportedOperation, both an OSError and a ValueError)
        pass
    try:
        return open(path, "w", encoding="utf-8"), None
    except OSError as e:   # IsADirectoryError, NotADirectoryError, FileNotFoundError and PermissionError among them
        return None, "--report %s: %s" % (path, e.strerror or e)


def cmd_lint(a):
    refusal, report = _lint_refusal(a), None
    if not refusal and a.report:
        # an output path it cannot open is a usage error too, refused before the run (_open_output)
        report, refusal = _open_output(a.report)
    if refusal:
        print("oft lint: %s" % refusal, file=sys.stderr)
        return 2
    try:
        return _run_lint(a, report)
    finally:
        if report is not None:
            report.close()


def _run_lint(a, report):
    """The run of `oft lint` whose flags _lint_refusal took: prints its lines, writes the report into report, the open
    file of --report (None with none), and returns the exit status."""
    mode = "project" if a.projects else "cross" if a.cross_project else "whole"
    pending, expired, donors, parts = [], [], [], {}
    try:
        found = lint.run(_root(a), changed=_changed(a.changed), pr_kind=a.pr_kind, base=a.base, skeleton=a.skeleton,
                         release=a.release, changed_only=a.changed_only, jobs=a.jobs,
                         pending=pending, max_rss_gib=a.max_rss_gib, pending_base=a.pending_base, expired=expired,
                         donors=donors, projects=a.projects, cross=a.cross_project, inputs=a.inputs, parts=parts)
    except lint.Refused as e:
        # a usage error: an input file it cannot take, or a name that is no project of the tree
        print("oft lint: %s" % e, file=sys.stderr)
        return 2
    except lint.ChangedOnlyError as e:
        print("FAIL oft lint --changed-only: %s" % e)
        return 1
    except lint.ResourceStop as e:
        print("FAIL %s" % e)
        return lint.MAX_RSS_EXIT
    for f in found:
        print(f)
    # the licence findings of the fuzz targets that lint-exceptions.yaml lists as licence-pending: reported, not
    # failed; one line per fuzz target with its count (a whole tree has tens of thousands), each one with --list-pending
    if a.list_pending:
        for f in pending:
            print("pending %s" % f)
    else:
        for unit, n in lint.pending_by_unit(pending):
            print("pending %s: %d licence finding(s) (--list-pending prints each)" % (unit, n))
    # the donor `Read from:` line of a relocated proof file, which the rule exempts because the file names the pinned
    # build of its own fuzz target too: counted and reported, never failed and never silent, as a pending licence
    # finding is; one line per fuzz target with its count, each one with --list-donors
    if a.list_donors:
        for f in donors:
            print("donor %s" % f)
    else:
        for unit, n in lint.donors_by_unit(donors):
            print("donor %s: %d exempt `Read from:` line(s) (--list-donors prints each)" % (unit, n))
    # an expired licence-pending entry that this change does not touch: a warning, here and on GitHub's checks page
    for f in expired:
        print("expired %s" % f)
        print("::warning file=%s::%s" % (f.where, f.msg))
    summary = "oft lint: %d finding(s)" % len(found)
    if pending:
        summary += "; %d pending licence finding(s) in %d unit(s) that %s lists, which do not fail" % (
            len(pending), len({lint.finding_unit(f) for f in pending}), lint.EXCEPTIONS)
    if donors:
        summary += ("; %d exempt donor `Read from:` line(s) in %d unit(s), which do not fail"
                    % (len(donors), len({lint.finding_unit(f) for f in donors})))
    if expired:
        summary += ("; %d expired licence-pending entr(ies) that this change does not touch, which do not fail"
                    % len(expired))
    print(summary)
    if report is not None:
        # the lines above go first, so that --report /dev/stdout gives them and then the report
        sys.stdout.flush()
        report.write(lint.canonical_json(lint.report(mode, parts)))
    return 1 if found else 0


def cmd_lint_inputs(a):
    # a DIR it cannot make or make files in is a usage error, refused before the tree is read: it is made here, with
    # its parents, and a file is made in it and removed, so that the system says what it allows and nothing guesses
    why = None
    try:
        os.makedirs(a.out, exist_ok=True)
    except OSError as e:
        # a file at the path fails makedirs with no more than "File exists"
        why = "is not a folder" if os.path.exists(a.out) else "the folder cannot be made (%s)" % (e.strerror or e)
    else:
        try:
            with tempfile.TemporaryFile(dir=a.out):
                pass
        except OSError as e:
            why = "no file can be made in the folder (%s)" % (e.strerror or e)
    if why:
        print("oft lint-inputs: --out %s: %s" % (a.out, why), file=sys.stderr)
        return 2
    try:
        written = lint.write_inputs(_root(a), a.out, projects=a.projects, changed=_changed(a.changed),
                                    pr_kind=a.pr_kind, changed_only=a.changed_only, pending_base=a.pending_base,
                                    jobs=a.jobs)
    except lint.Refused as e:
        print("oft lint-inputs: %s" % e, file=sys.stderr)
        return 2
    except lint.ChangedOnlyError as e:
        print("FAIL oft lint-inputs --changed-only: %s" % e)
        return 1
    except lint.IndexUnreadable as e:
        print("FAIL oft lint-inputs: git could not list this checkout's files (%s)" % (str(e) or "no message"))
        return 1
    except lint.ResourceStop as e:
        print("FAIL %s" % e)
        return lint.MAX_RSS_EXIT
    print("oft lint-inputs: %d input file(s) in %s" % (len(written), a.out))
    return 0


def cmd_ledger(a):
    try:
        found = ledger.run(_root(a), a.base, a.tip)
    except ledger.LedgerError as e:
        print("FAIL %s" % e)
        return 1
    for f in found:
        print(f)
    print("oft ledger: %d finding(s)" % len(found))
    return 1 if found else 0


def cmd_fetch(a):
    return fetch.cli(_root(a), a)


def cmd_verify_sha(a):
    return fetch.verify_sha(_root(a), a.projects)


def cmd_check(a):
    return check.cli(_root(a), a)


def cmd_plan(a):
    if a.contracts:
        ignored = [flag for flag, given in (("--pr-kind", a.pr_kind != "release"), ("--tools", a.tools),
                                            ("--store", a.store), ("--units", a.units), ("--rocqchk", a.rocqchk),
                                            ("--hosted", a.hosted), ("--corpus-checks", a.corpus_checks))
                   if given]
        if ignored:
            print("oft plan: --contracts reads only --change and --base, not %s" % ", ".join(ignored),
                  file=sys.stderr)
            return 2
        return contracts.run(_root(a), a.contracts, change=a.change, base=a.base)
    if a.store:
        # a store in another folder is a usage error, before the tree is read (plan.parse_store)
        try:
            plan.parse_store(a.store)
        except ValueError as e:
            print("oft plan: %s" % e, file=sys.stderr)
            return 2
    deferred = None
    if a.corpus_checks is not None:
        try:
            with open(a.corpus_checks, encoding="utf-8") as f:
                deferred, unheld, no_run = plan.corpus_passes(f.read(), plan.CORPUS_BEFORE_JOB, plan.CORPUS_TABLE,
                                                              _root(a))
        except (OSError, ValueError) as e:
            print("plan: %s defers nothing: %s" % (plan.CORPUS_TABLE, e), file=sys.stderr)
        else:
            for found, why, shown in ((no_run, plan.NO_RUN_WHY, repr), (unheld, plan.UNHELD_WHY, str)):
                if found:
                    cells = " ".join(sorted(shown(cell) for cell in set().union(*found.values())))
                    print("plan: %s: the pass rows at %d unit key(s) defer nothing, each with %s: %s"
                          % (plan.CORPUS_TABLE, len(found), why, cells), file=sys.stderr)
    units = None
    if a.units:
        with open(a.units, encoding="utf-8") as f:
            units = {l.strip() for l in f if l.strip()}
    try:
        if a.explain:
            return plan.explain(_root(a), a.explain, change=a.change, base=a.base, kind=a.pr_kind, tools=a.tools,
                                store=a.store, rocqchk=a.rocqchk, deferred=deferred)
        return plan.plan(_root(a), change=a.change, base=a.base, kind=a.pr_kind, tools=a.tools, store=a.store,
                         units=units, max_jobs=a.max_jobs, rocqchk=a.rocqchk, hosted=a.hosted, deferred=deferred)
    except plan.StoreError as e:
        # a store that cannot be read fails the plan, and is never read as empty
        print("oft plan: %s" % e, file=sys.stderr)
        return 1


def cmd_plan_drop(a):
    with open(a.plan, encoding="utf-8") as f:
        planned = json.load(f)
    with open(a.units, encoding="utf-8") as f:
        units = {l.strip() for l in f if l.strip()}
    json.dump(plan.drop_units(planned, units), sys.stdout)
    sys.stdout.write("\n")
    return 0


def cmd_release_tree(a):
    root = _root(a)
    if os.path.lexists(os.path.join(root, ".jj")) and not os.path.lexists(os.path.join(root, ".git")):
        print("oft release-tree: run this in a git checkout", file=sys.stderr)
        return 1
    return release_tree.run(root, kept_public=a.kept_public, public_tree=a.public_tree, proof_reads=a.proof_reads)


def cmd_port_layout(a):
    return port.layout_cli(_root(a), commit=a.commit, dry_run=a.dry_run, out=sys.stdout)


def cmd_port_branch(a):
    return port.port_branch(_root(a), a.branch, os.path.abspath(a.worktree), layout_commit=a.layout_commit,
                            namespace_commit=a.namespace_commit, onto=a.onto, out=sys.stdout)


def cmd_rename_namespace(a):
    if a.verify:
        if a.to or a.opam_stem or a.check:
            print("oft rename-namespace: --verify takes no --to, --opam-stem or --check", file=sys.stderr)
            return 1
        try:
            return nsrename.verify_cli(_root(a), a.verify[0], a.verify[1], jobs=a.jobs, out=sys.stdout)
        except nsrename.Error as e:
            print("oft rename-namespace --verify: %s" % e, file=sys.stderr)
            return 1
    if not a.to or not a.opam_stem:
        print("oft rename-namespace: --to NAME and --opam-stem STEM, or --verify A B", file=sys.stderr)
        return 1
    return nsrename.rename_tree(_root(a), a.to, a.opam_stem, check=a.check, jobs=a.jobs, out=sys.stdout)


def cmd_approvals(a):
    return approvals.write(_root(a), a.list, approved_by=a.approved_by, date=a.date)


def cmd_lps_impact(a):
    root = _root(a)
    if os.path.lexists(os.path.join(root, ".jj")) and not os.path.lexists(os.path.join(root, ".git")):
        print("oft lps-impact: run this in a git checkout", file=sys.stderr)
        return 1
    return lps_impact.cli(root, a)


def cmd_revisions(a):
    return revisions.run(_root(a), os.path.abspath(a.previous), write_pins=a.write_pins,
                         earlier=[os.path.abspath(p) for p in a.earlier], out=sys.stdout,
                         write_revisions=a.write_revisions, repin_changed=a.repin_changed)


def cmd_symbols(a):
    return symbols.run(_root(a), a.unstripped, a.stripped, a.lines, a.harness, a.build, out=sys.stdout,
                       map_path=a.map)


def cmd_lines(a):
    return symbols.run_lines(_root(a), a.unstripped, a.stripped, a.lines, a.harness, a.build, out=sys.stdout)


def _binary_fact_options(p, symbols=False):
    """The options of `oft symbols` (symbols) and `oft lines`, which each write a fact of one build from its unstripped
    twin.  `oft symbols` also writes a whole program's fact, which needs the link map and may have no line table."""
    p.add_argument("--unstripped", required=True, metavar="U",
                   help="the build's unstripped twin, the same link without --strip-all, which has the symbol table")
    p.add_argument("--stripped", required=True, metavar="S",
                   help="the build's published binary, whose sha256 harness.yaml pins")
    if symbols:
        p.add_argument("--lines", metavar="L",
                       help="the output of `llvm-dwarfdump --debug-line U`, run in the toolchain image of "
                            "release.yaml; a fuzz target needs it, and a whole program with no line table takes none "
                            "(each function's lines are then -)")
        p.add_argument("--map", metavar="M",
                       help="lld's link map of the build (ld.lld -Map=M), which gives each function its object file: "
                            "a whole program (harness.yaml's whole_program: true) needs it, and a fuzz target takes "
                            "none")
    else:
        p.add_argument("--lines", required=True, metavar="L",
                       help="the output of `llvm-dwarfdump --debug-line U`, run in the toolchain image of "
                            "release.yaml")
    p.add_argument("--harness", required=True, metavar="PROJECT/HARNESS")
    p.add_argument("--build", required=True, choices=schema.BUILDS)


def cmd_classify(a):
    return classify.run(a.base, a.head, a.json, out=sys.stdout)


def cmd_prove(a):
    posts = ([(repo, sha, False) for repo, sha in a.post_check]
             + [(repo, sha, True) for repo, sha in a.post_check_optional])
    token = None
    if posts:
        if not os.environ.get("GH_TOKEN"):
            print("FAIL oft prove: %s needs a token in GH_TOKEN" % ("--post-check" if a.post_check
                                                                    else "--post-check-optional"))
            return 1
        try:
            token = check_run.Token(os.environ["GH_TOKEN"])
        except ValueError:
            print("FAIL oft prove: GH_TOKEN holds whitespace, a control character or a non-ASCII character; it is not "
                  "shown")
            return 1
    r = prove.run(_root(a), a.unit, a.base, a.head, a.json, out=sys.stdout)
    if r is None:
        return 1
    if not posts:
        return 0
    sys.stdout.flush()   # the report comes before the lines about its check runs, in a log that holds both
    return check_run.run(r, posts, token, os.environ.get("GITHUB_API_URL") or check_run.API, err=sys.stderr,
                         pull_request=a.pull_request)


def cmd_change_ledger(a):
    return change_ledger.cli(_root(a), a, out=sys.stdout)


def main(argv=None):
    p = argparse.ArgumentParser(prog="oft", description="the tools of oss-fuzz-theorems")
    p.add_argument("--root", default=".", help="the repository root (default: .)")
    sub = p.add_subparsers(dest="cmd", required=True)

    g = sub.add_parser("generate", help="render every generated file from the facts")
    g.add_argument("--check", action="store_true", help="compare instead of writing")
    # the shared generated files (tools/oft/paths.py SHARED) are rendered from the whole tree, so a pull request neither
    # carries nor compares them: --shared-only renders them in a checkout, and each release renders its cut whole
    scope = g.add_mutually_exclusive_group()
    scope.add_argument("--skip-shared", dest="shared", action="store_const", const=False, default=None,
                       help="do not render or compare the shared generated files (tools/oft/paths.py SHARED): no "
                            "pull request carries them")
    scope.add_argument("--shared-only", dest="shared", action="store_const", const=True,
                       help="render the shared generated files alone (the internal repository's main holds none of "
                            "them)")
    g.set_defaults(fn=cmd_generate)

    li = sub.add_parser("lint", help="the repository's rules (tools/oft/README.md)")
    li.add_argument("--changed", help="a file listing the paths a pull request changes")
    li.add_argument("--base",
                    help="trusted base tree for finding-ledger deletions in a pull-request change")
    # pr.yml's KIND.  Not given (None): lint.run reads it as maintainer, and the per-project mode refuses a given one
    li.add_argument("--pr-kind", choices=plan.KINDS)
    li.add_argument("--skeleton", action="store_true",
                    help="accept a tree with no facts yet (no release.yaml, no projects/)")
    li.add_argument("--release", action="store_true",
                    help="what only a release must satisfy: complete "
                         "build records (the rest of rule records: every lint compares each build record with its "
                         "project.yaml's pins and judges the sources of the port patches), and, read from GitHub, the "
                         "model the checker image pins (model) and every pinned commit on a branch or tag of its "
                         "public repository (pins)")
    li.add_argument("--changed-only", metavar="BASE",
                    help="run the per-file text rules only over the files that differ from commit BASE, or over "
                         "every file when a fact (a file tools/oft/paths.py classes as facts), a finding's "
                         "finding.yaml, a build record, a project's NOTICE (projects/<project>/NOTICE), a "
                         ".gitattributes, tools/oft/lint-exceptions.yaml, %s, a licence text lint pins (%s) or the "
                         "running tools differ from it (the rules over the whole tree still run); --root must be the "
                         "top of a Git checkout or an internal Jujutsu workspace"
                         % (lint.THIRD_PARTY, render.join_words(sorted(lint.PINNED_VERBATIM))))
    li.add_argument("--jobs", type=_processes,
                    help="processes for the per-file text rules, 1 or more (default: every CPU this process may "
                         "run on, but no more than the available memory holds at %g GiB each, "
                         "for %d files or more to read)" % (lint.WORKER_GIB, lint.PARALLEL_FILES))
    li.add_argument("--max-rss-gib", type=_gib, default=lint.MAX_RSS_GIB,
                    help="the resident memory each process may hold, in GiB (default %g): a process that holds "
                         "more stops the run, which exits %d" % (lint.MAX_RSS_GIB, lint.MAX_RSS_EXIT))
    li.add_argument("--pending-base", metavar="DIR",
                    help="a git checkout of the base commit, which may be sparse (with --changed): the "
                         "licence-pending entries of its HEAD's tools/oft/lint-exceptions.yaml, read through git, are "
                         "the ones a pull request that changes proof files may have")
    li.add_argument("--list-pending", action="store_true",
                    help="print each pending licence finding, not one line per fuzz target with its count")
    li.add_argument("--list-donors", action="store_true",
                    help="print each exempt donor `Read from:` line of a relocated proof file, not one line per "
                         "fuzz target with its count")
    li.add_argument("--project", dest="projects", action="append", metavar="PROJECT",
                    help="run the per-project mode for PROJECT, a project of the tree (repeat for each): the rules "
                         "whose findings read one project's files, with what the rest of the tree and the flags give "
                         "them read from PROJECT's input file in --inputs; it takes --release, --jobs, "
                         "--max-rss-gib, --list-pending, --list-donors and --report, and no other flag")
    li.add_argument("--inputs", metavar="DIR",
                    help="with --project: the folder of the input files that `oft lint-inputs` wrote from this tree, "
                         "DIR/<PROJECT>.json for each PROJECT")
    li.add_argument("--cross-project", action="store_true",
                    help="run the cross-project mode: every rule that the per-project mode does not run, and the "
                         "per-project rules of a project folder that is no subject (a symbolic link, or a folder that "
                         "git's exclude files leave out of walk), with every other flag as the whole lint takes it "
                         "(the whole lint is the two modes together)")
    li.add_argument("--report", metavar="FILE",
                    help="also write the findings, pending and donor lines and expired entries of each part of the "
                         "run, each project's and the cross-project one, to FILE as JSON (format %r); FILE is opened "
                         "for writing, and so emptied, before the run, and a FILE that cannot be opened for writing "
                         "is refused there, and the command exits 2; the file of the command's own stdout (as "
                         "/dev/stdout) is not emptied: the report follows the lines printed" % lint.REPORT_FORMAT)
    li.set_defaults(fn=cmd_lint)

    lin = sub.add_parser("lint-inputs", help="write the input file of `oft lint --project` for each project of the "
                                             "tree: what its rules read of the rest of the tree and of the flags")
    lin.add_argument("--out", required=True, metavar="DIR",
                     help="the folder of the input files, DIR/<PROJECT>.json (made when missing); a DIR that cannot "
                          "be made or written in is refused before the tree is read, and the command exits 2")
    lin.add_argument("--project", dest="projects", action="append", metavar="PROJECT",
                     help="only PROJECT, a project of the tree (repeat for each; default: every one)")
    lin.add_argument("--changed", help="as oft lint's: a file listing the paths a pull request changes")
    lin.add_argument("--pr-kind", choices=plan.KINDS,
                     help="as oft lint's: with contributor, no input file names the fuzz targets whose build record "
                          "lists Anthropic's licence texts, and a file under that licence is not held to one")
    lin.add_argument("--changed-only", metavar="BASE",
                     help="as oft lint's: whether the per-file text rules read every file, and each project's files "
                          "that differ from commit BASE; --root must be the top of a Git checkout or an internal "
                          "Jujutsu workspace")
    lin.add_argument("--pending-base", metavar="DIR",
                     help="as oft lint's (with --changed): a git checkout of the base commit, whose licence-pending "
                          "entries a pull request that changes proof files may have")
    lin.add_argument("--jobs", type=_processes,
                     help="processes that read the projects' text files, 1 or more (default: as oft lint's)")
    lin.set_defaults(fn=cmd_lint_inputs)

    le = sub.add_parser("ledger", help="the findings ledger over a change's history: every record a commit had from "
                                       "its anchor on is in the tip, with its anchor's evidence")
    le.add_argument("--base", required=True, help="the commit the change is judged from (its history is BASE..TIP)")
    le.add_argument("--tip", default="HEAD", help="the commit judged (default: HEAD)")
    le.set_defaults(fn=cmd_ledger)

    f = sub.add_parser("fetch", help="download a project's binaries and check every SHA-256")
    fetch.add_arguments(f)
    f.set_defaults(fn=cmd_fetch)

    v = sub.add_parser("verify-sha", help="check fetched binaries against harness.yaml")
    v.add_argument("projects", nargs="+")
    v.set_defaults(fn=cmd_verify_sha)

    c = sub.add_parser("check", help="build and check statements, proofs and counterexamples")
    check.add_arguments(c)
    c.set_defaults(fn=cmd_check)

    pl = sub.add_parser("plan", help="the parts of units a CI run checks, as JSON for its job matrix")
    pl.add_argument("--change", default="HEAD",
                    help="the commit whose proofs, counterexamples and findings are checked (default: HEAD)")
    pl.add_argument("--base", help="the commit the change is judged against: a part whose key is the base's is not "
                                   "checked (default: none, every part with no recorded pass is)")
    pl.add_argument("--pr-kind", choices=plan.KINDS, default="release",
                    help="the kind of change (pr.yml's KIND): for maintainer and contributor the statements are the "
                         "base's, as pr.yml's check job takes them (default: release, the change's own)")
    pl.add_argument("--tools", help="the commit of the tools the check jobs run (default: --base, else --change)")
    pl.add_argument("--store", metavar="gs://<bucket>/verdicts/oft-check",
                    help="the store of pass records: a part whose key has a valid pass record there is not checked, "
                         "and its why names the record. The access token comes from OFT_STORE_TOKEN. A store that "
                         "cannot be read fails the plan. Without --store nothing is recorded")
    pl.add_argument("--units", metavar="FILE", help="only the units FILE lists, one per line")
    pl.add_argument("--max-jobs", type=int, default=20)
    pl.add_argument("--rocqchk", action="store_true", help="the check jobs run rocqchk")
    pl.add_argument("--hosted", action="store_true",
                    help="plan for GitHub-hosted runners: leave out each unit whose measured check is longer than "
                         "any hosted job may run (templates/sweep-times.tsv against pack.HOSTED_CAP) and put a "
                         "sentence about each in the plan's `skipped`, for the run's summary")
    pl.add_argument("--corpus-checks", metavar="FILE",
                    help="the corpus check table, dev/stream/data/corpus-checks.tsv, as the base holds it: a build "
                         "part that would be checked is not, when a `pass` row after the rows the table held when "
                         "pr.yml's corpus_rows job came (plan.CORPUS_BEFORE_JOB, whose rows no tool read back) names "
                         "its unit at its own key, its job is a build-cluster run (<prefix>/<run>), and its run_commit "
                         "is the full id of a commit of --root's repository (fetched from origin by that id when the "
                         "clone lacks it). A table that cannot be read, or that does not begin with those rows, defers "
                         "nothing")
    what = pl.add_mutually_exclusive_group()
    what.add_argument("--explain", metavar="PROJECT/HARNESS",
                      help="print each part of one unit, whether it is checked and why, and every input of its key")
    what.add_argument("--contracts", metavar="PROJECT/HARNESS",
                      help="print the work key of each contract file of one unit at --change, as JSON: which "
                           "contracts need an agent; never a basis for verdict reuse. It holds the contract, the "
                           "files of the proof library it requires, the proof environment, the masked bytes or size "
                           "of what it names from Symbols.v and, for a function, the targets of the symbol fact "
                           "(what the immediates its mask zeroed point at, so that a call or a read of another "
                           "symbol changes the key), and no address; with --base, which inputs differ")
    pl.set_defaults(fn=cmd_plan)

    pd = sub.add_parser("plan-drop", help="a plan's jobs without some units, whose verdict comes from elsewhere, as "
                                          "JSON on standard output")
    pd.add_argument("--plan", required=True, metavar="FILE", help="the plan, as `oft plan` wrote it")
    pd.add_argument("--units", required=True, metavar="FILE",
                    help="the units to take out of its jobs, one per line; each job's projects and cpus follow what "
                         "it keeps, a job left with no unit goes, the jobs are numbered again from 0, and the plan's "
                         "parts stay as they were")
    pd.set_defaults(fn=cmd_plan_drop)

    rt = sub.add_parser("release-tree", help="keep, in place, each proof that nothing holds back (a held project, fuzz "
                                             "target or statement, or a refutation), and render again")
    rt.add_argument("--kept-public", action="append", default=[], metavar="PROJECT/HARNESS",
                    help="a fuzz target whose folder projects/<project>/<harness> holds public main's bytes (the "
                         "platform release's cut, `release keep-public`): the plan of the proofs folders removes "
                         "nothing there, and the checks of a file where only a directory belongs, of what the release "
                         "discloses and of the generated files do not read that folder, whose only check is that "
                         "byte-equality; repeatable")
    rt.add_argument("--public-tree", metavar="TREE",
                    help="public main's head H, a tree-ish that the checkout's git holds (the platform release's cut): "
                         "the search of what the release discloses reads no file whose blob H holds at the same path, "
                         "as git diff compares them, and reads every render and write of the cut")
    rt.add_argument("--proof-reads", metavar="FILE", help="proof read records with the index's modes and blob ids")
    rt.set_defaults(fn=cmd_release_tree)

    po = sub.add_parser("port-layout", help="move an old-layout tree (proofs/, counterexamples/, findings/, patches/) "
                                            "to the per-project layout, or refuse it whole and move nothing")
    how = po.add_mutually_exclusive_group()
    how.add_argument("--dry-run", action="store_true", help="print each move and move nothing")
    how.add_argument("--commit", metavar="REV",
                     help="port the tree of commit REV of --root's repository instead, in a temporary index, and print "
                          "the id of the ported tree (no checkout, no blob read)")
    po.set_defaults(fn=cmd_port_layout)

    pb = sub.add_parser("port-branch", help="port a branch made on the old layout onto the per-project layout, or "
                                            "made before the Rocq namespace rename onto the renamed tree, or both, "
                                            "in a worktree; pushes nothing, prints the commands that would")
    pb.add_argument("branch", help="the branch: a local one, else origin's")
    pb.add_argument("--layout-commit", metavar="LC",
                    help="the commit that moved the base to the per-project layout: its tree is its first parent's "
                         "ported (port-layout --commit)")
    pb.add_argument("--namespace-commit", metavar="NC",
                    help="the commit that renamed the base's Rocq namespace: its tree is its first parent's renamed "
                         "(rename-namespace); with --layout-commit too, the layout is ported first")
    pb.add_argument("--onto", default=port.ONTO, metavar="REF",
                    help="the base merged after the port, which holds LC and NC (default: %(default)s)")
    pb.add_argument("--worktree", required=True, metavar="DIR",
                    help="where the port happens: a new worktree of the branch's tip when DIR does not exist or is "
                         "empty, else the worktree an earlier run left, which goes on from its HEAD")
    pb.set_defaults(fn=cmd_port_branch)

    rn = sub.add_parser("rename-namespace", help="rename the Rocq namespace and the opam stem in every file, the "
                                                 "stored proof encodings among them (tools/oft/nsrename.py), or "
                                                 "compare a commit with the rename of another")
    rn.add_argument("--to", metavar="NAME", help="the new namespace")
    rn.add_argument("--opam-stem", metavar="STEM", help="the new opam stem (packages rocq-STEM-<project>)")
    rn.add_argument("--check", action="store_true", help="run the refusals and the before-gate; write nothing")
    rn.add_argument("--verify", nargs=2, metavar=("A", "B"),
                    help="compare commit B of --root's repository with the rename of commit A, each by its "
                         "release.yaml's names; exit 0 only with no problem")
    rn.add_argument("--jobs", type=_processes, help="processes (default: every CPU)")
    rn.set_defaults(fn=cmd_rename_namespace)

    ap = sub.add_parser("approvals", help="write approvals.yaml from the proofs of the fuzz targets a file lists")
    ap.add_argument("list", metavar="FILE",
                    help="one <project>/<harness> per line, then a tab and the review record for a submission")
    ap.add_argument("--approved-by", required=True, help="the GitHub login of who approves the entries")
    ap.add_argument("--date", required=True, help="the date of the approval, YYYY-MM-DD")
    ap.set_defaults(fn=cmd_approvals)

    lx = sub.add_parser("lps-impact", help="check every unit in a checker image built from an LPS commit, and say "
                                           "what each unit's first error is")
    lps_impact.add_arguments(lx)
    lx.set_defaults(fn=cmd_lps_impact)

    r = sub.add_parser("revisions", help="each statement's revision and proof against the previous release")
    r.add_argument("previous", help="a checkout of the previous release")
    r.add_argument("--write-pins", action="store_true",
                   help="set the pin of each proof that carries forward to its statement's fingerprint here")
    r.add_argument("--repin-changed", action="store_true",
                   help="as --write-pins, and also set the pin of each re-checked or new proof that holds its "
                        "statement's fingerprint in the previous release to its fingerprint here: only for a change "
                        "whose re-check is the next corpus run (a change to the code of Shapes.v), never to silence a "
                        "proof that failed.  Against a commit that is not a release (a proof branch's base before "
                        "that change), only the pins count: the revision errors and the exit status compare with that "
                        "commit, not with a release, so ignore them and never add --write-revisions there")
    r.add_argument("--write-revisions", action="store_true",
                   help="set each statement's revision in harness.yaml to the one it must have, then name the "
                        "render to run next.  The previous checkout and each OLDER must be releases: one that holds a "
                        "file `oft release-tree` removes (approvals.yaml, review.md, ...) is refused.  A new "
                        "statement's revision is never lowered: name with --earlier the release that has it, or, if no "
                        "release has it, remove its revision: line")
    r.add_argument("--earlier", nargs="+", default=[], metavar="OLDER",
                   help="checkouts of the releases before the previous one, strictly newest first (by date, then by "
                        "release): a statement the previous release left out (held or private) is compared with the "
                        "newest of them that has it")
    r.set_defaults(fn=cmd_revisions)

    sy = sub.add_parser("symbols", help="write a build's symbol fact, projects/<p>/<h>/symbols/<build>.tsv, from its "
                                        "unstripped twin")
    _binary_fact_options(sy, symbols=True)
    sy.set_defaults(fn=cmd_symbols)

    li = sub.add_parser("lines", help="write the line fact of a build without UBSan, projects/<p>/<h>/lines/"
                                      "<build>.tsv, from its unstripped twin and its line table, for the tool check "
                                      "of live: code")
    _binary_fact_options(li)
    li.set_defaults(fn=cmd_lines)

    cl = sub.add_parser("classify", help="the class of each function between two builds' symbol facts: identical, "
                                         "moved, changed, added or removed")
    cl.add_argument("base", metavar="BASE.tsv", help="the symbol fact of the base build")
    cl.add_argument("head", metavar="HEAD.tsv", help="the symbol fact of the head build")
    cl.add_argument("--json", action="store_true", help="print the rows and the counts as JSON")
    cl.set_defaults(fn=cmd_classify)

    pv = sub.add_parser("prove", help="a change's functions, contracts and source lines in one report: the class of "
                                      "each function of each build between --base and --head, the state of each "
                                      "contract (changed contract, removed, needs work, unknown, data changed or "
                                      "unchanged) and why, and the source lines of each changed function")
    pv.add_argument("unit", metavar="PROJECT/HARNESS")
    pv.add_argument("--base", required=True, metavar="REF", help="the commit the change is judged against")
    pv.add_argument("--head", default="HEAD", metavar="REF", help="the commit of the change (default: HEAD)")
    pv.add_argument("--json", action="store_true",
                    help="print the report as JSON: every function with its class, every contract with its state, "
                         "why, the work-key components that differ and the class and source lines of each function "
                         "it names")
    pv.add_argument("--post-check", type=_post_check, metavar="OWNER/REPO@SHA", action="append", default=[],
                    help="also post the report as the check run 'theorem/prove: PROJECT/HARNESS' on commit SHA of the "
                         "GitHub repository OWNER/REPO, the head of its pull request: action_required when a contract "
                         "needs work, is a changed contract, is removed or is unknown, neutral when the others are all "
                         "data changed, else success.  May be given more than once: each is posted, and a refusal "
                         "stops no other.  The token is GH_TOKEN, a GitHub App installation token with checks: write "
                         "on OWNER/REPO; the API is GITHUB_API_URL (default %s)" % check_run.API)
    pv.add_argument("--post-check-optional", type=_post_check, metavar="OWNER/REPO@SHA", action="append", default=[],
                    help="as --post-check, after every --post-check, except that GitHub's refusal with 403 or 404 (the "
                         "App is not installed on OWNER/REPO, or may not write its checks) is a warning, not a "
                         "failure")
    pv.add_argument("--pull-request", type=_pull_request, metavar="URL",
                    help="the pull request whose head --head is, when the check goes on another commit (its code "
                         "repository's): the summary says first that the report is of the head of that unmerged pull "
                         "request")
    pv.set_defaults(fn=cmd_prove)

    cg = sub.add_parser("change-ledger", help="what one change, or one fuzz target, cost, from the records that "
                                              "hold it: its agent sessions' tokens, cost and hours, its VM time and "
                                              "check time, and its proof edits (changes/<change>/ and "
                                              "changes/targets/<project>/<harness>/, tools/oft/change_ledger.py)")
    cgs = cg.add_subparsers(dest="ledger_cmd", required=True)
    ct = cgs.add_parser("tag", help="record an agent session that worked on a step of CHANGE in "
                                    "changes/CHANGE/sessions.tsv, or on a step of a fuzz target (--target) in "
                                    "changes/targets/PROJECT/HARNESS/sessions.tsv; a session counts in one step of "
                                    "one change (and in one step of one fuzz target: the two are separate), unless "
                                    "each of its tags gives a window (--from, --until) and no two windows overlap",
                        description="It is not a pure writer: it opens and parses --transcript, checks that the "
                                    "file's own session entry is --session, and refuses a window that holds no "
                                    "entry of it. So the transcript must be on the disk of the machine that runs "
                                    "this command, and a path string alone is not enough. With --target it then "
                                    "writes one local file and reaches no network and no repository, so it runs "
                                    "with no credential, and it says what it did on one line and in its exit "
                                    "status: 0 and `tagged now`; 3 and `already tagged`, when this fuzz target "
                                    "already counts this session in a window that shares a moment with this one, "
                                    "which writes nothing and is no error, so a settle step may run again from "
                                    "another machine; 1 and `FAIL oft change-ledger: refused: <reason>` when it "
                                    "writes nothing because something is wrong (a fuzz target this repository "
                                    "does not have, a session this change already counts, a transcript it cannot "
                                    "read). The status is 3, not 2, because argparse exits 2 on a usage error and "
                                    "prints nothing, so a caller that reads the status alone must not confuse "
                                    "the two.")
    ct.add_argument("change", metavar="CHANGE", nargs="?",
                    help="the change the session worked on; leave it out and give --target instead")
    ct.add_argument("--target", metavar="PROJECT/HARNESS",
                    help="the fuzz target the session worked on, instead of a CHANGE: its ledger is "
                         "changes/targets/PROJECT/HARNESS/, and the target must be one this repository has "
                         "(projects/PROJECT/HARNESS/harness.yaml), else the tag is refused")
    ct.add_argument("--step", required=True, help="the step of the change or fuzz target the session worked on")
    ct.add_argument("--session", required=True, metavar="ID", help="the omp session id, as its transcript records it")
    ct.add_argument("--host", required=True, help="the machine the session ran on")
    ct.add_argument("--transcript", required=True, metavar="PATH",
                    help="the session's omp transcript (.jsonl), on the disk of the machine running this command: "
                         "it is opened and parsed, and its own session entry must be --session")
    ct.add_argument("--vm", action="append", default=[], metavar="NAME",
                    help="a VM the session drove, whose samples count in its time span (repeat for each)")
    ct.add_argument("--from", dest="since", metavar="TIME",
                    help="count only the transcript's entries at or after TIME (ISO 8601 with a time zone): with "
                         "--until, the window of a session that worked on several steps or changes, tagged once for "
                         "each")
    ct.add_argument("--until", metavar="TIME",
                    help="count only the transcript's entries before TIME (ISO 8601 with a time zone)")
    cc = cgs.add_parser("check", help="record a check run for a step of CHANGE in changes/CHANGE/checks.tsv, by its "
                                      "GNU time -v log or by its build-cluster run; sum reads its seconds and its "
                                      "verdict")
    cc.add_argument("change", metavar="CHANGE")
    cc.add_argument("--step", required=True, help="the step of the change the check belongs to")
    log = cc.add_mutually_exclusive_group(required=True)
    log.add_argument("--time-log", metavar="PATH", help="the check's `time -v` output")
    log.add_argument("--cluster-run", metavar="DIR",
                     help="the directory `ossv-job fetch cluster/RUN DIR` wrote for the check's build-cluster run: "
                          "its result.json (exit_code, duration_s) and its job.log")
    cn = cgs.add_parser("no-work", help="record in changes/CHANGE/no-work.tsv that a step of CHANGE needed no work, "
                                        "so its row reads 0 rather than not measured")
    cn.add_argument("change", metavar="CHANGE")
    cn.add_argument("--step", required=True, help="the step of the change that needed no work")
    cn.add_argument("--why", required=True, metavar="TEXT",
                    help="what shows it needed no work, on one line (such as: oft prove finds no function changed)")
    cs = cgs.add_parser("sum", help="write ledger.tsv, session-totals.tsv, gaps.tsv, inputs.tsv and, with a saved "
                                    "prediction (prove.json), contracts.tsv, from the records of CHANGE (in "
                                    "changes/CHANGE/) or of a fuzz target (--target, in "
                                    "changes/targets/PROJECT/HARNESS/); create journal.md when it is missing",
                        description="A fuzz target with no tagged session is refused (exit 1, `FAIL oft "
                                    "change-ledger: refused: ...`) and nothing is written, because an empty ledger "
                                    "read as 0 hours would make a settled target look free. It writes local files "
                                    "and reaches no network; with --base it reads this checkout's git history for "
                                    "the unit's figures.")
    cs.add_argument("change", metavar="CHANGE", nargs="?",
                    help="the change to sum; leave it out and give --target instead")
    cs.add_argument("--target", metavar="PROJECT/HARNESS",
                    help="the fuzz target to sum, instead of a CHANGE: its records are in "
                         "changes/targets/PROJECT/HARNESS/, and with --base it is also the unit the git figures are "
                         "about")
    cs.add_argument("--unit", metavar="PROJECT/HARNESS",
                    help="the fuzz target whose proof lines, function classes, contracts and proof edits count")
    cs.add_argument("--base", metavar="REF", help="the commit the change started from (with --unit)")
    cs.add_argument("--head", default="HEAD", metavar="REF", help="the commit of the change (default: HEAD)")
    cs.add_argument("--vm-samples", action="append", default=[], metavar="FILE",
                    help="a TSV of VM samples with the columns vm, time (or run_ts) and type (or machine_type), such "
                         "as notes/compute-ledger.tsv or notes/idle-stop.tsv (repeat for each); without one, "
                         "vcpu_hours is not measured")
    cs.add_argument("--vm-deletions", action="append", default=[], metavar="FILE",
                    help="a compute inventory that records each VM deletion as gone=MM-DDTHH:MMZ in its labels "
                         "(repeat for each): a deletion less than 45 minutes after a VM life's last sample ends the "
                         "life there; without one, the time after a life's last sample is not measured")
    cg.set_defaults(fn=cmd_change_ledger)

    a = p.parse_args(argv)
    return a.fn(a)


def run(argv=None):
    """main(), with a requirement a command imports only when it needs it reported as the install it is: idna,
    which `oft lint` imports to map a host, is imported in one of lint.forked_map's worker processes, and the pool
    re-raises it here.  SystemExit then carries the message instead of a traceback through concurrent.futures."""
    try:
        return main(argv)
    except ModuleNotFoundError as e:
        said = _missing_requirement(e)
        if said is None:
            raise
        raise SystemExit(said) from None


if __name__ == "__main__":
    # `oft check` reports each step as it finishes, and a CI job cut off at its time limit keeps only what was written
    # out by then. With no terminal (a container, a pipe) Python buffers output in blocks, so every line is written as
    # it is printed instead.
    sys.stdout.reconfigure(line_buffering=True)
    sys.stderr.reconfigure(line_buffering=True)
    sys.exit(run())
