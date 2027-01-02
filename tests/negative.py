#!/usr/bin/env python3
"""tests/negative.py: the negative controls (tests/negative/), each through `oft check`.

    PYTHONPATH=tools python3 tests/negative.py WORK        (from the repository root; tests/check.sh runs it)

Each folder of tests/negative/ holds a proof that must be refused, and a claim.yaml: the step that must refuse it
(refused_at) and a string that the refusal must hold (because).  A unit's proof is read from its folder under projects/,
so this makes a small tree in WORK/view, where each control is the proof of plain_halts of a whole program
toy/<control>, all of them the toy exit0.  Each is then checked by the command that CI runs on a proof
(tools/oft/ci/check-units.sh): `oft check --parts statements,proofs` with the unit's facts.  Exit status 0 accepts the
proof, and 1 with one failed step refuses it.  Any other end is no verdict.  WORK/<control>.log keeps what it printed.

It prints one line for each control, REFUSED for one refused as its claim.yaml says, FAIL for one that oft check
accepted and BROKEN for one refused for another reason, and last `refused:<how many were REFUSED>`.  It exits 0 when
each control was refused, and 1 otherwise.
"""
import io
import os
import re
import shutil
import subprocess
import sys

from oft import check, claims, facts, generate, yamlio

CONTROLS = 7   # the folders of tests/negative/: a control that is gone must not pass for one that was refused
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
NAMESPACE = "OSSVerify"
STATEMENT = "plain_halts"
REFUSED_ONE = "oft check: 1 step(s) passed, 1 failed;"   # the statements passed and the proof did not
# what a refusal says of each step that a claim.yaml names (tools/oft/check.py, check_proof and wrapper_assumptions)
STEPS = {"wrapper": "the wrapper does not type-check: ", "assumptions": "relies on what the kernel did not check: ",
         "axioms": "axioms outside the allowlist: "}
# Stand-ins for release.yaml and for the library that the schemas ask for: no control depends on a commit or an image.
RELEASE = {"namespace": NAMESPACE,
           "semantics": {"name": "none", "version": "none", "commit": "0" * 40,
                         "repository": "https://github.com/theorem-labs/rocq-linux-process-semantics"},
           "images": {"checker": "none@sha256:" + "0" * 64}}
LIBRARY = {"repository": "https://github.com/theorem-labs/oss-verify-proofs", "commit": "0" * 40, "licence": "MIT"}


def write(view, rel, text):
    path = os.path.join(view, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def stage(names, view, facts_dir):
    """The tree of the units toy/<name>, as `oft generate` renders one, and the facts of each."""
    shutil.copytree(os.path.join(ROOT, "theories"), os.path.join(view, "theories"))
    shutil.copytree(os.path.join(ROOT, "toolchain"), os.path.join(view, "toolchain"))
    with open(os.path.join(ROOT, "dune-project"), encoding="utf-8") as f:
        project = f.read()
    stem = re.search(r"\(name rocq-(.+)-core\)", project)[1]
    write(view, "dune-project", "".join(re.findall(r"^\((?:lang|using) .*\n", project, re.M)) + "".join(
        "(package (name rocq-%s-%s) (allow_empty))\n" % (stem, package) for package in ("core", "toy", "toy-proofs")))
    write(view, "projects/toy/project.yaml", yamlio.dump(
        {"schema": "oss-fuzz-theorems/project/1", "project": "toy", "language": "c", "status": "available",
         "release": "private", "library": {"name": "toy", **LIBRARY}}))
    for name in names:
        elf = os.path.join(view, "projects", "toy", "bin", name, "exit0")
        os.makedirs(os.path.dirname(elf))
        subprocess.run([sys.executable, os.path.join(HERE, "toy", "make_elf.py"), "exit0", elf], check=True)
        write(view, "projects/toy/%s/harness.yaml" % name, yamlio.dump(
            {"schema": "oss-fuzz-theorems/harness/1", "project": "toy", "harness": name,
             "rocq": "%s.toy.%s" % (NAMESPACE, name), "origin": "oss-verify", "whole_program": True,
             "summary": "The toy exit0.", "library": LIBRARY, "licence": "MIT",
             "builds": {"plain": {"file": "exit0", "bytes": os.path.getsize(elf),
                                  "sha256": facts.sha256_file(elf), "segments": [1]}},
             "statements": {STATEMENT: {"kind": "halts", "builds": ["plain"], "reading": "budget", "exits": [0, 2],
                                        "status": "open"},
                            # what the control wrong_statement states: another statement of its unit
                            "plain_halts_may_fail": {"kind": "halts", "builds": ["plain"], "reading": "may-fail",
                                                     "exits": "any", "status": "open"}}}))
        proof = os.path.join("projects", "toy", name, "proofs", STATEMENT)
        shutil.copytree(os.path.join(HERE, "negative", name), os.path.join(view, proof),
                        ignore=shutil.ignore_patterns("claim.yaml"))
        write(view, os.path.join(proof, "proof.yaml"), yamlio.dump(
            {"schema": "oss-fuzz-theorems/proof/1", "proves": "toy/%s/%s" % (name, STATEMENT),
             "fingerprint": "0" * 64}))
    tree = facts.load(view)
    if tree.errors != ["release.yaml: missing"]:
        sys.exit("negative.py: the staged tree does not load:\n%s" % "\n".join(tree.errors))
    tree.release = dict(RELEASE, opam_stem=stem)
    for h in tree.harnesses():
        for rel, text in (
                ("dune", generate.harness_dune(h)),
                ("Images.v", claims.images_v(NAMESPACE, "toy", h.name, h.data)),
                ("images/dune", claims.images_dune(NAMESPACE, "toy", h.name, h.data)),
                ("Statements.v", generate.statements_v(h)),
                ("proofs/dune", generate.barrier_dune()),
                ("proofs/%s/dune" % STATEMENT, generate.proof_dune(tree, "toy/%s/%s" % (h.name, STATEMENT)))):
            write(view, os.path.join(h.dir, rel), text)
    said = io.StringIO()
    if check.write_facts(tree, ["toy/" + name for name in names], facts_dir, said):
        sys.exit("negative.py: %s%s" % (said.getvalue(), "\n".join(tree.errors)))


def judge(name, claim, rc, said):
    """The line of the control `name`: claim is its claim.yaml, and rc and said are the exit status and the output of
    oft check."""
    if rc == 0:
        return "FAIL    negative/%s was ACCEPTED" % name
    m = re.search(r"^FAIL .*?(?=^COMPILED )", said, re.M | re.S)
    refusal = m.group() if m else ""
    if (rc == 1 and "\n" + REFUSED_ONE in said and
            refusal.startswith("FAIL projects/toy/%s/proofs/%s: " % (name, STATEMENT)) and
            STEPS[claim["refused_at"]] in refusal and claim["because"] in refusal):
        return "REFUSED negative/%s at %s (%s)" % (name, claim["refused_at"], claim["because"])
    if rc != 1 or not refusal:   # no verdict: the log goes with the container, so the line shows its end
        refusal = "\n".join(said.split("\n")[-20:])
    return "BROKEN  negative/%s was not refused at %s because '%s' (exit %d)\n  | %s" % (
        name, claim["refused_at"], claim["because"], rc, refusal.rstrip().replace("\n", "\n  | "))


def verdict(name, view, facts_dir, work):
    """The line of the control `name`, from CI's check of it."""
    r = subprocess.run([sys.executable, "-m", "oft.check", "--root", view, "--facts-from", facts_dir, "toy/" + name,
                        "--parts", "statements,proofs"],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    write(work, name + ".log", r.stdout)
    return judge(name, yamlio.load_file(os.path.join(HERE, "negative", name, "claim.yaml")), r.returncode, r.stdout)


def main(work):
    names = sorted(e.name for e in os.scandir(os.path.join(HERE, "negative")) if e.is_dir())
    if len(names) != CONTROLS:
        sys.exit("negative.py: tests/negative/ holds %d controls, not %d (CONTROLS)" % (len(names), CONTROLS))
    view, facts_dir = os.path.join(work, "view"), os.path.join(work, "facts")
    stage(names, view, facts_dir)
    lines = [verdict(name, view, facts_dir, work) for name in names]
    refused = sum(line.startswith("REFUSED") for line in lines)
    print("\n".join(lines))
    print("refused:%d" % refused)
    return 0 if refused == CONTROLS else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
