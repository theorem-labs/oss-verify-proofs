#!/usr/bin/env python3
"""tests/mutate.py: a vacuous statement kind must fail the controls.

    python3 tests/mutate.py [--scripted] [--part K/M]
        (from the repository root, in the checker image; tests/check.sh runs it)

The ordinary suite mutates the statement kinds in theories/Shapes.v and the shapes in theories/ClassifierShapes.v.
In the temporary tree prepared by tests/scripted/check.sh, --scripted mutates the two halts shapes in the toy's
ScriptedShapes.v. Each mutation makes its kind vacuous (true of every program) in a scratch copy and requires
`dune build --root . theories tests` of that copy to FAIL, at a file other than the mutated one (theories/Premises.v,
a refutation or a library of them under tests/proofs/, tests/toy/Controls.v).  It requires the same build of an
unmutated copy to pass.  It exits 1 if any kind's mutation is not caught, if a mutation does not apply to the text of
its file exactly once, or if the unmutated copy does not build.

Each copy builds theories/ first and then tests/, and each of the two builds stops at its first error (dune
--stop-on-first-error), since one failure outside the mutated file decides the verdict.  A file that does not require
the mutated file has the same inputs as in the unmutated copy, which must build, so it fails in no copy; and dune
compiles no file that requires the mutated file before that file.  So an error in the mutated file is still the first
error found, and the verdict is the one the whole build of the copy gives.  Only the list of files a caught mutation's
line names is shorter: the first file that fails, not every one.

In each ordinary-suite copy, the unmutated one included, the proofs in Shapes.v and ClassifierShapes.v are replaced by Admitted.
Those lemmas (`_is_lps`, `_mono`, `_of_classifier`; ClassifierShapes.v's `_is_copy` lemmas and its bridges from the
exact forms) are facts about the shapes, not controls, and a mutation breaks some of them; the change being simulated
arrives with them restated.  An Admitted lemma can let a file that uses it compile, never make one fail, so a failure
downstream is the mutation's doing.  (Nothing here is ever checked as a proof: the copies are deleted.)

The mutations include the ones the reviews of these controls used, and, for each other agreement and halting shape
and each classifier shape but the bounds, a premise that contradicts the shape's input predicate.

Each mutated file is written into a temporary copy, which is deleted when its build ends.

With --part K/M (0 <= K < M) it builds the unmutated copy and only the mutations whose index in MUTATIONS (with
--scripted, SCRIPTED_MUTATIONS) is K modulo M, each as the run with no --part builds it, at the same width; so the parts
0/M .. M-1/M build each mutation once, and CI can run them side by side (tests/check.sh --part mutate:K/M).  Its closing
line counts its share, and it exits 1 as above for what it builds.  A part that holds no mutation (M larger than the
number of kinds) builds nothing and exits 0.
"""
import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.getcwd()
COPY = ("theories", "tests", "toolchain", "dune-project")
SHAPES = "theories/Shapes.v"
CLASSIFIER_SHAPES = "theories/ClassifierShapes.v"
SPLIT_SHAPES = "tests/toy/ebreak/ScriptedShapes.v"
CGROUP_ROOT = "/sys/fs/cgroup"

CONTRADICTS = {
    "valid_input": "in_abort_terminal inp = true",          # valid_input pins in_abort_terminal to false
    "valid_input_abort": "in_abort_terminal inp = false",   # valid_input_abort pins it to true
    "valid_input_hwcap_rv64gc": "in_hwcap inp <> hwcap_rv64gc",
    "valid_input_abort_hwcap_rv64gc": "in_hwcap inp <> hwcap_rv64gc",
}
# valid_fin_input f is valid_input (to_proc_input f), which pins in_abort_terminal to false
FIN_CONTRADICTS = "in_abort_terminal (to_proc_input f) = true"
NO_VALID_INPUT = "forall f : FinProcInput, valid_fin_input f -> %s ->" % FIN_CONTRADICTS


def premise(pred, extra):
    """Add the premise `extra` after the shape's `pred inp ->` line."""
    line = "    %s inp ->\n" % pred
    return (line, line + "    %s ->\n" % extra)


BOUND = ("(sum_weights w l <= b * M)%Q", "(sum_weights w l <= b * M + (if Qle_bool b 0 then 0 else M))%Q")
DECIDE_C = ("exists C : Image, image_wf C /\\ ", "exists C : Image, ")

# (file, kind, what the mutation does, (old text, new text) inside the kind's Definition in that file)
MUTATIONS = [(SHAPES,) + m for m in [
    ("halts_within_budget", "a premise contradicting valid_input",
     premise("valid_input", CONTRADICTS["valid_input"])),
    ("halts_may_fail", "the premise valid_input_abort inp (a reviewer's)",
     premise("valid_input", "valid_input_abort inp")),
] + [
    (kind, "a premise contradicting " + pred, premise(pred, CONTRADICTS[pred]))
    for kind, pred in (("agrees", "valid_input"), ("agrees_in", "valid_input"),
                       ("agrees_abort_modelled", "valid_input_abort"),
                       ("agrees_in_abort_modelled", "valid_input_abort"),
                       ("agrees_rv64gc", "valid_input_hwcap_rv64gc"),
                       ("agrees_in_rv64gc", "valid_input_hwcap_rv64gc"),
                       ("agrees_abort_modelled_rv64gc", "valid_input_abort_hwcap_rv64gc"))
] + [
    ("disagrees_at_most", "true at every b > 0 (a reviewer's)", BOUND),
    ("disagrees_at_most_rv64gc", "true at every b > 0", BOUND),
    ("agreement_decidable", "the image_wf C conjunct dropped (a reviewer's)", DECIDE_C),
    ("agreement_decidable_rv64gc", "the image_wf C conjunct dropped", DECIDE_C),
    ("classifier_rejects_at_most", "true at every b > 0", BOUND),
]] + [(CLASSIFIER_SHAPES,) + m for m in [
    ("classifier_total3", "a premise contradicting valid_fin_input",
     ("    valid_fin_input f ->\n", "    valid_fin_input f ->\n    %s ->\n" % FIN_CONTRADICTS)),
    ("classifies_good_inputs_sound", "a premise no valid finite input meets",
     ("  sound C (", "  %s\n  sound C (" % NO_VALID_INPUT)),
    ("classifies_patch_diff_sound", "a premise no valid finite input meets",
     ("  sound C (", "  %s\n  sound C (" % NO_VALID_INPUT)),
    ("maybe_empty", "a premise no valid finite input meets",
     ("Prop := forall f, ~ maybe_input C f.", "Prop :=\n  %s ~ maybe_input C f." % NO_VALID_INPUT)),
    ("maybe_at_most", "true at every b > 0", BOUND),
]]

SCRIPTED_MUTATIONS = [(SPLIT_SHAPES,) + m for m in [
    (kind, "a premise contradicting valid_input", premise("valid_input", CONTRADICTS["valid_input"]))
    for kind in ("halts_within_budget_not_counting", "halts_within_budget_counting")
]]


def definition_span(text, kind):
    start = text.index("\nDefinition %s " % kind) + 1
    end = text.find("\n\n", start)
    return start, end if end >= 0 else len(text)   # a Definition may end its file


def mutate(text, kind, old, new):
    start, end = definition_span(text, kind)
    block = text[start:end]
    if block.count(old) != 1:
        raise ValueError("the mutation of %s matches %d times in its Definition" % (kind, block.count(old)))
    return text[:start] + block.replace(old, new) + text[end:]


def admit_all(text):
    return re.sub(r"Proof\..*?Qed\.", "Admitted.", text, flags=re.S)


def build(label, texts, jobs):
    """Build a copy in which each file of texts (a path under the root) has its text there: theories/, then tests/,
    each stopping at its first error (the module's docstring says why the verdict is the whole build's).  (passed, the
    files dune reports errors in, its output)."""
    d = tempfile.mkdtemp(prefix="mutate-%s-" % label)
    try:
        for p in COPY:
            src, dst = os.path.join(ROOT, p), os.path.join(d, p)
            if os.path.isdir(src):
                shutil.copytree(src, dst, ignore=shutil.ignore_patterns("_build", "__pycache__"))
            else:
                shutil.copy2(src, dst)
        for path, text in texts.items():
            with open(os.path.join(d, path), "w", encoding="utf-8") as f:
                f.write(text)
        out = ""
        for target in ("theories", "tests"):
            r = subprocess.run(["dune", "build", "--root", ".", "--stop-on-first-error", "-j", str(jobs), target],
                               cwd=d, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               env=dict(os.environ, DUNE_CACHE="disabled"))
            out += r.stdout.decode("utf-8", "replace")
            if r.returncode != 0:
                break
        files = sorted(set(re.findall(r'^File "\./([^"]+)"', out, re.M)))
        return r.returncode == 0, files, out
    finally:
        shutil.rmtree(d, ignore_errors=True)


def cpu_quota(root):
    """The CPUs the quota of the cgroup at root allows, rounded up, or None: tools/oft/check.py's _cpu_quota, written
    out here (width() says why).  cgroup v2's cpu.max (`<quota> <period>`, quota `max` when there is none), else
    cgroup v1's cpu.cfs_quota_us and cpu.cfs_period_us (quota -1 when there is none)."""
    def ceil_div(quota, period):
        return -(-quota // period) if quota > 0 and period > 0 else None
    try:
        with open(os.path.join(root, "cpu.max")) as f:
            quota, period = f.read().split()
        return None if quota == "max" else ceil_div(int(quota), int(period))
    except (OSError, ValueError):
        pass
    for v1 in (os.path.join(root, "cpu"), os.path.join(root, "cpu,cpuacct")):
        try:
            with open(os.path.join(v1, "cpu.cfs_quota_us")) as f:
                quota = int(f.read())
            with open(os.path.join(v1, "cpu.cfs_period_us")) as f:
                period = int(f.read())
        except (OSError, ValueError):
            continue
        return None if quota == -1 else ceil_div(quota, period)
    return None


def width():
    """oft check's width, as tools/oft/check.py's _jobs reads it: OFT_JOBS when it is a positive integer, else the
    cgroup's CPU quota, at most the CPUs this process may run on, at least 1.  In the release gate's pod OFT_JOBS is
    the pod's CPU limit (dev/stream/bin/ossv-gate-job, pod_width), where a count of the CPUs gives the node's cores.
    Written out here, not imported: loading tools/oft/check.py loads PyYAML, which the checker image does not hold
    (the controls job puts it on PYTHONPATH for oft check, and this file runs without it, as its usage line says).
    tests/test_mutate.py holds this equal to _jobs, and holds that it runs with no yaml to import."""
    cpus = len(os.sched_getaffinity(0))
    env = os.environ.get("OFT_JOBS", "").strip()
    if env.isdigit() and int(env) > 0:
        return min(int(env), cpus)
    quota = cpu_quota(CGROUP_ROOT)
    return cpus if quota is None else max(1, min(quota, cpus))


def plan(cores):
    """(copies built at once, jobs each) for a width of `cores`.  A copy's build is mostly one chain (Images.v,
    Shapes.v, then Premises.v or ClassifierShapes.v and what requires it), which does not keep many jobs busy, so up to
    four copies build at once, and together they run no more jobs than the width."""
    parallel = max(1, min(4, cores))
    return parallel, max(1, cores // parallel)


def part(value):
    """--part's K/M as (K, M), for 0 <= K < M, written with no leading zero."""
    m = re.fullmatch(r"(0|[1-9][0-9]*)/([1-9][0-9]*)", value)
    if not m or int(m.group(1)) >= int(m.group(2)):
        raise argparse.ArgumentTypeError("%r is not K/M with 0 <= K < M" % value)
    return int(m.group(1)), int(m.group(2))


def main(argv=()):
    parser = argparse.ArgumentParser(prog="tests/mutate.py", description="A vacuous statement kind must fail.",
                                     allow_abbrev=False)
    parser.add_argument("--scripted", action="store_true",
                        help="mutate the two halts shapes of the toy's ScriptedShapes.v (tests/scripted/check.sh)")
    parser.add_argument("--part", type=part, metavar="K/M", help="build only the mutations whose index is K modulo M")
    args = parser.parse_args(list(argv))
    suite = SCRIPTED_MUTATIONS if args.scripted else MUTATIONS
    mutations, suffix = suite, ""   # with --part: its share, and its name for the closing line
    if args.part is not None:
        k, m = args.part
        mutations, suffix = suite[k::m], " (part %d/%d)" % (k, m)
        if not mutations:
            print("part %d/%d holds no mutation: there are %d kinds" % (k, m, len(suite)))
            return 0
    # the files of the whole suite, so that a part's copies are the ones the run with no --part builds
    originals = {}
    for path in dict.fromkeys(m[0] for m in suite):
        with open(os.path.join(ROOT, path), encoding="utf-8") as f:
            originals[path] = f.read()
    parallel, jobs = plan(width())
    base = {path: admit_all(text) for path, text in originals.items()}
    texts = []
    for path, kind, what, (old, new) in mutations:
        try:
            mutated = admit_all(mutate(originals[path], kind, old, new))
        except ValueError as e:
            print("BROKEN  %s: %s" % (kind, e))
            return 1
        texts.append((path, kind, what, {**base, path: mutated}))
    with concurrent.futures.ThreadPoolExecutor(parallel) as pool:
        base_run = pool.submit(build, "base", base, jobs)
        runs = [(p, k, w, pool.submit(build, k, t, jobs)) for p, k, w, t in texts]
        ok, files, out = base_run.result()
        if not ok:
            print("BROKEN  the unmutated copy does not build:\n" + out[-3000:])
            return 1
        print("PASS    unmutated copy builds")
        caught = 0
        for path, kind, what, fut in runs:
            ok, files, out = fut.result()
            outside = [f for f in files if f != path]
            name = "%s (%s)" % (kind, os.path.basename(path))
            if not ok and outside and path not in files:
                caught += 1
                print("CAUGHT  %s, %s: the build fails at %s" % (name, what, ", ".join(outside)))
            elif not ok:
                print("MISSED  %s, %s: the build fails only at %s\n%s" % (name, what, ", ".join(files) or "?", out[-2000:]))
            else:
                print("MISSED  %s, %s: the copy builds" % (name, what))
    print("mutations caught: %d of %d kinds%s" % (caught, len(mutations), suffix))
    return 0 if caught == len(mutations) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
