#!/usr/bin/env python3
"""The writer of the tool tests' timing tables, each package's test-times.tsv that gen.py's split reads, from the record
of a build of the tool tests on the build service.

  make_times.py RECORD [--root DIR] [--targets FILE]
      write the table of each package of the tree at DIR (by default this file's) with a case that ran in RECORD.
      FILE lists the targets that the build was asked to run, `//<package>:<target>`, one a line; without it each
      target ran. A refusal writes nothing and exits 1, naming its cause.
  make_times.py --drop-gone TEST [--root DIR]
      drop from the table of TEST, a test file by its path from DIR, each row of a case that the file has no more, and
      print each: a row of a case that pytest --collect-only does not name, and the setup row of a class of no case.
      Such a row can bound a part of gen.py's split that holds no case, whose action fails. pytest runs through
      run_test.py with the folder, the import path and the options that the file's action has, in this Python, which
      needs the packages of the file's group; no outside row and no run input is laid. A collection that fails or
      names no case drops nothing and exits 1. One that passes can still miss a case that the file has, where a list
      of parameters depends on a program, a package or a file that this machine lacks: so read the rows that it prints.

RECORD is the folder of the build's record:
  builds/summary.txt          a line for each build of the record, in the order they ran, its first word the build's
                              folder; a later build's phases of a case replace an earlier build's
  builds/<build>/actions.tsv  a header, then a row of each test action of the build: its column `target` is
                              `root//<package>:<target>`
  builds/<build>/cases.tsv    `<id><TAB><setup><TAB><call><TAB><teardown><TAB><target><TAB><verdict>` for each case
                              that a line of pytest's --durations=0 in an action's output names: the id as pytest names
                              it from the target's working folder, the seconds of each phase and the target's name
  builds/<build>/ran.tsv      `<package><TAB><id>` for each case that an action of the package ran
  out/actions.tsv             a header, then a row of each remote action of the record's builds with its execution
                              record: its columns `chunk` (its build), `target`, `category`, `rec_exec_s` (the worker's
                              seconds from the action's start to its end), `result` and `exit_code`

A package's table holds:
  - a row of each case that ran of a test file of the package, which leaves out an inner pytest's ids in a test's output
    and a script's case, whose id names script_case.py: the seconds of its setup, call and teardown in the action of
    the target whose test file the id names (two packages can each hold a target of one name); 0.00 for a case with no
    durations line, since pytest hides a phase under 0.005 s;
  - `<file>::<Class>::setup`, the class's setUpClass seconds, where they are at least SETUP_MIN_S. setUpClass runs in
    the setup phase of the first case of the class that each worker runs. In each target, the case of the class with
    the largest setup carried it, and so did each other case whose setup passes the plain setup by half the class's
    setup. The plain setup is the median setup of the cases that did not carry it; the class's setup is the median
    setup of those that did, less the plain setup. Each case that carried it keeps only the plain setup, and gen.py
    adds the row each time that a worker starts the class;
  - `<file>::overhead`, for each file of which a target that runs its cases, the whole file or a part of its split,
    executed with exit 0: the 75th percentile, linear between the sorted values, of the gaps of those targets, at
    least 0.00; a file with one such target keeps its gap. A target's gap is the largest, over each of its executions
    with exit 0, of its seconds less the makespan that gen.py plans for the target's cases by the rows above;
  - `//<package>:<target>`, the label of a target of a file's cases that split never cuts, its `<name>-cases` or a
    run-input target `<name>.<case>`, for each such target that executed with exit 0: its own gap, at least 0.00,
    which gen.py plans the target with in place of its file's row;
  - the table's old rows of each file with no case that ran, of each case that did not run of a file of which a
    target of FILE has no action, such as its -cases target, and each old `<file>::overhead` row and target's row that
    no new row replaces."""

import argparse
import collections
import os
import posixpath
import statistics
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen  # noqa: E402

SETUP_MIN_S = 0.5
RUN_TEST = os.path.join(HERE, "run_test.py")
HEADER = ("# The seconds of each test of this package's targets, which gen.py's split reads: <id><TAB><seconds>, the id"
          " as pytest names it from the target's working folder.\n")
TEST_CATEGORIES = ("py_test", "python_run_input_test")


def _lines(path):
    try:
        with open(path, encoding="utf-8") as f:
            return f.read().splitlines()
    except OSError as e:
        raise gen.GenError("%s: %s" % (path, e.strerror)) from None


def _fields(path, n):
    """[(line number, the line's fields)] of each line of the table at path, each with at least n fields."""
    out = []
    for k, line in enumerate(_lines(path), 1):
        if line:
            fields = line.split("\t")
            if len(fields) < n:
                raise gen.GenError("%s:%d: %r has no %d fields" % (path, k, line, n))
            out.append((k, fields))
    return out


def _named(path, columns):
    """[{column: value}] of each row of the table at path, whose first line names its columns."""
    rows = _fields(path, 1)
    head = rows[0][1] if rows else []
    missing = [c for c in columns if c not in head]
    if missing:
        raise gen.GenError("%s: its header names no column %s" % (path, ", ".join(missing)))
    return [dict(zip(head, fields)) for _, fields in rows[1:]]


def _seconds(path, k, text):
    try:
        return float(text)
    except ValueError:
        raise gen.GenError("%s:%d: %r is no seconds" % (path, k, text)) from None


def _label(target, path):
    package, colon, name = target.removeprefix("root").lstrip("/").partition(":")
    if not colon or not name:
        raise gen.GenError("%s: %r is no target `//<package>:<target>`" % (path, target))
    return package, name


def _names(tree):
    """{package: {the name of a file's whole target: the test file}} of each test file of tree that runs its cases under
    pytest, not as a script."""
    out = collections.defaultdict(dict)
    declarations = tree.declarations()
    for test in gen.discover(tree):
        if "script" not in (declarations.get(test) or {}):
            package = gen.row_of(tree, test).package
            out[package][gen._target_name(package, test)] = test
    return out


def _test_of(names, target):
    """(the test file of target, by names, its package's {whole target name: test file}, and whether target runs that
    file's cases as the whole file or a part of its split `<name>-<k>`, not as its `<name>-cases` or a run-input target
    `<name>.<case>`); (None, False) for a target of no file of names."""
    if target in names:
        return names[target], True
    for k in range(len(target) - 1, 0, -1):
        if target[k] in "-." and target[:k] in names:
            return names[target[:k]], target[k] == "-" and target[k + 1:].isdigit()
    return None, False


def _own(row):
    """Whether row is the id of a target's own overhead row, the label that gen.own_row gives it."""
    return row.startswith("//")


def _class_setup(members, setup, part):
    """(the class's setup seconds, the cases that carried it, the plain case setup) of a class's members, each with its
    setup phase and its target (None for a case with no durations line)."""
    in_part = collections.defaultdict(list)
    for m in members:
        if part[m] is not None:
            in_part[part[m]].append(m)
    carriers = {max(ms, key=lambda m: setup[m]) for ms in in_part.values()}

    def estimate():
        plain = [setup[m] for m in members if m not in carriers]
        base = statistics.median(plain) if plain else 0.0
        return (statistics.median(setup[m] for m in carriers) - base if carriers else 0.0), base

    extra, base = estimate()
    more = {m for m in members if m not in carriers and part[m] is not None and setup[m] - base >= extra / 2}
    if more and extra > 0:
        carriers |= more
        extra, base = estimate()
    return extra, carriers, base


def _p75(values):
    """The 75th percentile of values, linear between the sorted values."""
    return statistics.quantiles(values, n=4, method="inclusive")[2] if len(values) > 1 else values[0]


def tables(tree, record, asked=()):
    """({<package>/test-times.tsv: text} of each package of tree with a case that ran in the record at record, the lines
    of its summary): asked, the labels `//<package>:<target>` of the targets that the build was asked to run."""
    summary = os.path.join(record, "builds", "summary.txt")
    builds = [line.split()[0] for line in _lines(summary) if line.strip()]
    names = _names(tree)
    rels = {}

    def rel_of(test):
        if test not in rels:
            cwd = gen._root_path(gen.runner(tree, test).cwd)
            rels[test] = posixpath.relpath(test, cwd) if cwd else test
        return rels[test]

    phases, part_of, ran = {}, {}, collections.defaultdict(set)
    actions, held = {}, collections.defaultdict(list)
    for build in builds:
        folder = os.path.join(record, "builds", build)
        path = os.path.join(folder, "actions.tsv")
        actions[build] = [_label(row["target"], path) for row in _named(path, ("target",))]
        packages = collections.defaultdict(list)
        for package, name in actions[build]:
            packages[name].append(package)
        path = os.path.join(folder, "cases.tsv")
        for k, (case, setup, call, teardown, name, *_) in _fields(path, 5):
            key = gen.case_key(case)
            seconds = tuple(_seconds(path, k, s) for s in (setup, call, teardown))
            for package in packages.get(name, ()):
                test = _test_of(names[package], name)[0]
                if test is not None and rel_of(test) == key.split("::")[0]:
                    phases[(package, key)] = seconds
                    part_of[(package, key)] = name
                    held[(build, package, name)].append(key)
        for _, (package, case, *_) in _fields(os.path.join(folder, "ran.tsv"), 2):
            ran[package].add(gen.case_key(case))

    path = os.path.join(record, "out", "actions.tsv")
    executed = collections.defaultdict(list)
    for k, row in enumerate(_named(path, ("chunk", "target", "category", "rec_exec_s", "result", "exit_code")), 2):
        if row["category"] in TEST_CATEGORIES and row["result"] == "executed" and row["exit_code"] == "0":
            executed[(row["chunk"], _label(row["target"], path))].append(_seconds(path, k, row["rec_exec_s"]))

    ran_labels = {"//%s:%s" % a for acts in actions.values() for a in acts}
    unran = collections.defaultdict(set)
    for label in asked:
        if label not in ran_labels:
            package, name = _label(label, "--targets")
            test = _test_of(names[package], name)[0]
            if test is not None:
                unran[package].add(rel_of(test))

    out, written, old_of = {}, [], {}
    for package, cases in sorted(ran.items()):
        own = {rel_of(test) for test in names[package].values()}
        measured, dropped = {}, 0
        for case in sorted(cases):
            if case.split("::")[0] in own:
                measured[case] = phases.get((package, case), (0.0, 0.0, 0.0))
            else:
                dropped += 1
        if not measured:
            continue
        classes = collections.defaultdict(list)
        for case in measured:
            parts = case.split("[")[0].split("::")
            if len(parts) >= 3:
                classes["::".join(parts[:2])].append(case)
        rows = {case: sum(p) for case, p in measured.items()}
        setups = {}
        for unit, members in classes.items():
            extra, carriers, plain = _class_setup(members, {m: measured[m][0] for m in members},
                                                  {m: part_of.get((package, m)) for m in members})
            if extra < SETUP_MIN_S:
                continue
            setups[unit + "::setup"] = extra
            for m in carriers:
                rows[m] -= max(0.0, measured[m][0] - plain)
        files = {case.split("::")[0] for case in measured}
        old = old_of[package] = gen._table(tree, package)
        kept = {k: v for k, v in old.items() if not _own(k) and (
            k.split("::")[0] not in files or (k not in rows and k.split("::")[0] in unran[package]))}
        # The overhead is the gap to what gen.py plans, so the makespan reads each row as the table's text gives it.
        out[package] = {k: float("%.2f" % v) for k, v in {**kept, **rows, **setups}.items()}
        written.append((package, len(rows), len(setups), len(kept), dropped))

    gaps = collections.defaultdict(lambda: collections.defaultdict(list))
    counts = collections.Counter()
    for build in builds:
        for package, name in actions[build]:
            test, whole = _test_of(names[package], name)
            if test is None:
                counts["script"] += 1
            elif (build, (package, name)) not in executed:
                counts["failed"] += 1
            elif package in out:
                table = out[package]
                ids = sorted({i for i in held[(build, package, name)] if i in table})
                span = gen.makespan(ids, table, gen.xdist_of(tree, test))
                row = rel_of(test) + "::overhead" if whole else gen.own_row(package, name)
                for seconds in executed[(build, (package, name))]:
                    gaps[(package, row)][name].append(seconds - span)
                    counts["part" if whole else "own"] += 1
    texts, lines = {}, []
    for package, n_rows, n_setups, n_kept, dropped in written:
        table = out[package]
        new = {row: max(0.0, round(_p75([max(g) for g in parts.values()]), 2))
               for (p, row), parts in gaps.items() if p == package}
        n_own = sum(map(_own, new))
        table.update(new)
        old_overheads = {k: v for k, v in old_of[package].items()
                         if (k.endswith("::overhead") or _own(k)) and k not in table}
        table.update(old_overheads)
        texts[posixpath.join(package, gen.TIMES)] = HEADER + "".join(
            "%s\t%.2f\n" % (k, v) for k, v in sorted(table.items()))
        lines.append("%s: %d case rows, %d class setup rows, %d file overhead rows, %d target overhead rows, %d old "
                     "rows kept, %d old overhead rows kept, %d ids of no test file of the package dropped" % (
                         package, n_rows, n_setups, len(new) - n_own, n_own, n_kept, len(old_overheads), dropped))
    lines.append("%d part executions measured, %d executions of a target that split never cuts (a -cases or run-input "
                 "target) measured, %d failed actions, %d actions of a script target" % (
                     counts["part"], counts["own"], counts["failed"], counts["script"]))
    return texts, lines


def _collected(tree, test, row, rel):
    """The ids of the cases of test, the file rel from the folder of its row, as pytest names them without running
    them; a collection that fails or names none is refused with pytest's output."""
    with tempfile.TemporaryDirectory(prefix="make-times-") as tmp:
        argv = [sys.executable, "-B", RUN_TEST, "--cwd", tree.path(gen._root_path(row.cwd)),
                "--path", *(tree.path(gen._root_path(p)) for p in row.pythonpath), "--out", os.path.join(tmp, "out")]
        argv += ["--whole-tree"] if tree.whole_tree() else []
        done = subprocess.run([*argv, "--", *row.options, "--collect-only", rel], capture_output=True, text=True,
                              env={**os.environ, "TMPDIR": tmp})
    ids = [line for line in done.stdout.splitlines() if line.startswith(rel + "::")]
    if done.returncode or not ids:
        raise gen.GenError(
            "%s%s%s: %s, so no row is dropped. The collection needs the packages of the file's group:\n"
            "  uv run --isolated --project buck2/python --frozen --only-group %s python -I buck2/python/make_times.py "
            "--drop-gone %s" % (done.stdout, done.stderr, test, "pytest names no case of it" if not done.returncode
                                else "its collection exits %d" % done.returncode, row.group, test))
    return ids


def drop_gone(tree, test):
    """({the table of the test file test: its text without the rows of the cases that the file has no more}, the lines
    that name them); no text where it holds none."""
    row = gen.runner(tree, test)
    cwd = gen._root_path(row.cwd)
    rel = posixpath.relpath(test, cwd) if cwd else test
    path = posixpath.join(row.package, gen.TIMES)
    lines = (tree.text(path) or "").splitlines(True)
    held = [line.split("\t")[0] for line in lines if line.startswith(rel + "::")]
    if not held:
        return {}, ["%s: no row of %s" % (path, test)]
    alive = set(map(gen.case_key, _collected(tree, test, row, rel)))
    alive |= {"::".join(i.split("::")[:2]) + "::setup" for i in alive} | {rel + "::overhead"}
    gone = {i for i in held if gen.case_key(i) not in alive}
    if not gone:
        return {}, ["%s: pytest names the case of each of the %d rows of %s, so none is dropped" % (
            path, len(held), test)]
    return {path: "".join(line for line in lines if line.split("\t")[0] not in gone)}, [
        "%s: dropped %s" % (path, i) for i in held if i in gone] + [
        "%d of the %d rows of %s dropped. A program, a package or a file that this machine lacks can hide a case that "
        "the file still has: read the rows above." % (len(gone), len(held), test),
        "Then python3 -I buck2/python/gen.py --package %s" % row.package]


def main(argv=None, out=None, rows=None):
    out = out or sys.stdout
    a = argparse.ArgumentParser(prog="buck2/python/make_times.py", description=__doc__.split("\n\n")[0])
    given = a.add_mutually_exclusive_group(required=True)
    given.add_argument("record", nargs="?")
    given.add_argument("--drop-gone", metavar="TEST")
    a.add_argument("--root", default=gen.REPO)
    a.add_argument("--targets")
    args = a.parse_args(argv)
    try:
        tree = gen.Tree(args.root, rows=rows or gen.ROWS)
        if args.drop_gone:
            texts, summary = drop_gone(tree, args.drop_gone)
        else:
            asked = [line.strip() for line in _lines(args.targets) if line.strip()] if args.targets else ()
            texts, summary = tables(tree, args.record, asked)
        gen._write(tree.root, texts)
    except gen.GenError as e:
        for line in str(e).splitlines():
            print(line, file=out)
        return 1
    for line in summary:
        print(line, file=out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
