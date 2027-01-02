#!/usr/bin/env python3
"""Makes the unit check's records, records/unit-*, from a build of a scratch tree on the build service.

    make_unit_records.py make --work DIR --run NAME [--lock FILE] [--part main|jobs]
    make_unit_records.py publish --work DIR

Run `make` as make_rule_records.py's `make` is run: BUILD_SERVICE_ENDPOINT set by the token route's `start`, and
`buck2/bin/buck2` with its release (BUCK2_CACHE). It lays in DIR/tree a scratch Buck2 project of this tree's
configuration, platforms, rules, toolchain and tools/oft, the files of FACTS_TOPS, which hold the shared proof library
common/ that a unit's proofs may use, and the facts files of the ffmpeg project alone
(of projects/ffmpeg every file but the `.v` files and the binaries, each proof's main file and each counterexample's
`.bin` files kept only so that the build file can list them as the facts' stand-ins), with release.yaml and
approvals.yaml fitted to that tree, and every file of three units of the ffmpeg project, whose pinned archive the build
service's store holds:

  STOCK  the unit of t1-m2's measure, with its proof, compiled with release.yaml's checker
  RUNS   a unit with four counterexamples, whose counterexamples part runs in the runner
  STUB   a unit with no proof, into which it plants a proof library of two files (I, and M, which imports I) and a
         proof of one of its statements, compiled with the stub toolchain (its stand-in compiler, which declares a
         flag of its own); release.yaml is fitted again for the plant (fit_release)

and a BUCK file of their theories, that of common/, image modules, code actions, the facts action and each part's
check. It builds `unit-cold`, the facts action, the build part of STOCK and of STUB, and RUNS' counterexamples part,
through `buck2/bin/buck2 build --remote-only` on the run name rocq/test/run/NAME.

`make --part jobs`, in a work folder of its own, plants STUB's second proof (NEW_PROOF) over the base and builds
`unit-jobs`: the facts action and STUB's build part of each of JOBS_TARGETS, plain (b-build), with JOBS_GIB as its G
(b-build-gib), and with that G through the planted driver (b-build-gib-leaky), whose output keeps run()'s lines whole
and adds proof_jobs' line, read again at the run's end. It takes the build as passing where it passes, b-build-gib's
build.out is b-build's byte for byte, and the planted driver's output says that the two proofs ran two at a time and
that proof_jobs gave 2 from the action's own limits, none above a std runner's (jobs_reading); it writes those two
lines on stderr. `publish` reads no such work folder.

For each build it keeps in DIR/logs/<build>/ the event log, the build report, `buck2 log graph` over the event log,
and each output's digest and each check's text. `publish` writes unit-cold.graph.jsonl and unit-cold.json-lines from
unit-cold's, with make_rule_records.py's cuts and stand-ins, and no other file of records/.
"""
import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RECORDS = HERE / "records"
WRAPPER = ROOT / "buck2" / "bin" / "buck2"
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(HERE))

import make_rule_records as mrr  # noqa: E402

PREFIX = "unit-"
COLD = PREFIX + "cold"
STEP_SECONDS = 7200
PROJECT = "ffmpeg"
STOCK = PROJECT + "/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer"
RUNS = PROJECT + "/ffmpeg_AV_CODEC_ID_SIREN_fuzzer"
STUB = PROJECT + "/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_DEC_fuzzer"
UNITS = (STOCK, RUNS, STUB)
# The statements that the plant proves in STUB: the first at the base, the second in unit-jobs.
STUB_PROOF, NEW_PROOF = "plain_halts", "asan_halts"
# A std runner's own limits, as an action on the build service reads them: 4 CPUs of its own, with no quota in cpu.max,
# and memory.max 34359738368. A figure above them in proof_jobs' line is no limit of the action's own but a larger
# whole's, such as the node's.
STD_CPUS, STD_MEMORY = 4, 32 << 30
# G of b-build-gib: a std runner's limits give min(4, 32 // 12) = 2 proofs at once, so both of STUB's in unit-jobs run
# side by side.
JOBS_GIB = 12
JOBS_TARGETS = ("b-build", "b-build-gib", "b-build-gib-leaky")
TREE_FILES = mrr.TREE_FILES
FACTS_TOPS = ("release.yaml", "approvals.yaml", "dune-project", "theories", "common", "toolchain")
TOOLS_GLOBS = ["tools/oft/*.py", "tools/oft/*.yaml", "tools/oft/*.c", "tools/oft/*.tsv", "tools/oft/*.txt",
               "tools/oft/schemas/**", "tools/oft/templates/**"]
FACTS_GLOBS = ["release.yaml", "approvals.yaml", "theories/**", "toolchain/**", "projects/**"]

I_V = "Ltac i_tac := exact I.\n\nLemma i : True.\nProof.\n  i_tac.\nQed.\n"
M_V = "From {lib} Require I.\n\nLemma m : True.\nProof.\n  exact I.i.\nQed.\n"
PROOF_V = "From {lib} Require M.\n\nTheorem {s}_holds : True.\nProof.\n  exact M.m.\nQed.\n"

# The driver's line that writes the record, and what the planted driver writes in its place.
LEAKY = 'f.write(record(args.unit, args.part, status, out.text(), root, proofs))'
LEAKED = "f.write(out.text()); proof_jobs(args.proof_gib, f)"


def bzl_constant(path, name):
    for node in ast.parse(Path(path).read_text()).body:
        if isinstance(node, ast.Assign) and [t.id for t in node.targets if isinstance(t, ast.Name)] == [name]:
            return ast.literal_eval(node.value)
    raise SystemExit("make_unit_records.py: %s holds no %s" % (path, name))


IMAGES = bzl_constant(ROOT / "buck2" / "toolchains" / "rocq" / "images.bzl", "IMAGES")
CHECKER, = (ref for ref, e in IMAGES.items() if e["role"] == "checker" and ref == mrr.CHECKER)
RUNNER, = (ref for ref, e in IMAGES.items() if e["role"] == "runner")


def unit_dir(unit):
    return "projects/" + unit


def hex_files(module, segments):
    """The .hex files that elf-snapshot writes for module, from the chunks of each segment (defs.bzl's hex_files)."""
    out = []
    for i, chunks in enumerate(segments):
        if chunks == 1:
            out.append("%s_seg_%03d.hex" % (module, i))
        else:
            out += ["%s_seg_%03d_chunk_%03d.hex" % (module, i, j) for j in range(chunks)]
    return out


def theories_of(dune_text):
    """The theories that a generated dune file's stanza names."""
    found = re.search(r"\(theories ([^)]*)\)", dune_text)
    return found.group(1).split() if found else []


def images_of(images_dune):
    """[(module, elf file, elf-snapshot's arguments after its output, [chunks of each segment])] of a unit's
    images/dune, as oft generate renders it."""
    out = []
    for rule in re.findall(r"\(rule\s*\(targets ([^)]*)\)\s*\(deps \(:elf ([^)]*)\)\)\s*\(action\s*\(run elf-snapshot "
                           r"%\{elf\} (\S+) ([^)]*)\)\)\)", images_dune):
        targets, elf, v, args = rule
        module = v[:-len(".v")]
        segments = {}
        for t in targets.split():
            m = re.fullmatch(re.escape(module) + r"_seg_(\d+)(?:_chunk_(\d+))?\.hex", t)
            if m:
                segments[int(m.group(1))] = segments.get(int(m.group(1)), 0) + 1
        out.append((module, os.path.basename(elf), args.split(), [segments[i] for i in sorted(segments)]))
    return out


def python_dict(pairs, indent="    "):
    return "{\n" + "".join("%s    %s: %s,\n" % (indent, json.dumps(k), json.dumps(v)) for k, v in pairs) + indent + "}"


class Scratch(mrr.Sessions):
    def __init__(self, work, run, lock):
        self.work = Path(work)
        self.tree = self.work / "tree"
        self.home, self.tmp, self.logs = self.work / "home", self.work / "tmp", self.work / "logs"
        self.lock = lock
        for d in (self.tree, self.home, self.tmp, self.logs):
            d.mkdir(parents=True, exist_ok=True)
        for rel in TREE_FILES:
            (self.tree / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, self.tree / rel)
        local = self.tree / mrr.LOCAL_CONFIG
        text, n = re.subn(r"(?m)^(\s*instance_name\s*=\s*).*$", lambda m: m.group(1) + "rocq/test/run/" + run,
                          local.read_text())
        if n != 1:
            raise SystemExit("make_unit_records.py: %s holds no one instance_name" % mrr.LOCAL_CONFIG)
        local.write_text(text)
        (self.tree / ".buckroot").write_text("")
        shutil.copytree(ROOT / "tools" / "oft", self.tree / "tools" / "oft", dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns("tests", "__pycache__", "ci"))
        self.copy_facts()
        self.plant_stub()
        self.plant({"buck2/rules/rocq/tests/BUCK": mrr.STANDIN_BUILD,
                    "buck2/toolchains/rocq/flags.bzl": mrr.STUB_FLAGS})
        self.plant_controls()
        self.write_build()
        self.git("init", "-q")
        self.commit("the base")

    def copy_facts(self):
        """FACTS_TOPS, approvals.yaml cut to PROJECT's entries (and no file where none is left); of projects/PROJECT,
        every file but the .v files (Distribution.v and shape files kept, which the facts read), the generated build
        file (a projects/<p>/BUCK would make its project a package of its own, which the scratch BUCK's FACTS glob
        cannot reach) and the evidence of the build records (but instance files, which a statement's record names),
        with each proof's main file and each counterexample's .bin files; and every file of UNITS. No other project's
        file: a record would name its fuzz targets, those of a project that the release holds back among them, which
        the release keeps in its copy of records/ (lint's rule held)."""
        from oft import yamlio
        for rel in FACTS_TOPS:
            src = ROOT / rel
            if src.is_dir():
                shutil.copytree(src, self.tree / rel, ignore=shutil.ignore_patterns("__pycache__", "_build"))
            else:
                shutil.copyfile(src, self.tree / rel)
        approvals = self.tree / "approvals.yaml"
        data = yamlio.load_file(str(approvals))
        data["fuzz_targets"] = [e for e in data["fuzz_targets"] if e["fuzz_target"].split("/")[0] == PROJECT]
        if data["fuzz_targets"]:
            approvals.write_text(yamlio.dump(data))
        else:
            approvals.unlink()
        whole = {unit_dir(u) for u in UNITS}
        for dp, dn, fn in os.walk(ROOT / "projects" / PROJECT):
            rel_dir = os.path.relpath(dp, ROOT)
            parts = rel_dir.split("/")
            in_unit = any(rel_dir == w or rel_dir.startswith(w + "/") for w in whole)
            dn[:] = [d for d in dn if d != "_build" and not (len(parts) == 2 and d in ("bin", "unpatched-bin"))
                     and (in_unit or parts[3:6] != ["proofs", "provenance", "evidence"] or d == "instances"
                          or len(parts) > 6)]
            if not in_unit and parts[3:6] == ["proofs", "provenance", "evidence"] and parts[6:7] != ["instances"]:
                continue
            for f in fn:
                if f == "BUCK":
                    continue
                rel = os.path.join(rel_dir, f)
                keep = (in_unit or not f.endswith(".v") or f == "Distribution.v" or parts[3:4] == ["shape"]
                        or (len(parts) == 5 and parts[3] == "proofs" and parts[4] != "lib"
                            and f in ("Proof.v", "Refutation.v")))
                if keep:
                    (self.tree / rel).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / rel, self.tree / rel)

    def plant(self, files):
        for rel, text in files.items():
            (self.tree / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.tree / rel).write_text(text)

    def small_tree(self):
        """The facts of a tree of release.yaml, theories/, toolchain/, dev/, the projects' project.yaml and the units
        alone, laid from the scratch tree as it is now: the names, fingerprints and renderings of the units."""
        from oft import facts
        small = self.work / "small"
        shutil.rmtree(small, ignore_errors=True)
        small.mkdir()
        rels = ["release.yaml", "theories", "toolchain", "dev"]
        for unit in UNITS:
            rels += ["projects/%s/project.yaml" % unit.split("/")[0], unit_dir(unit)]
        for rel in rels:
            src, dst = self.tree / rel, small / rel
            if dst.exists():
                continue
            dst.parent.mkdir(parents=True, exist_ok=True)
            (shutil.copytree if src.is_dir() else shutil.copyfile)(src, dst)
        return facts.load(str(small))

    def fit_release(self):
        """release.yaml's counts, OSS-Fuzz project count and image libraries written for the scratch tree as it is now,
        as the facts' rules check them: the libraries those of this tree's release.yaml that a build of it links."""
        from oft import facts, rules, yamlio
        tree = facts.load(str(self.tree))
        release = self.tree / "release.yaml"
        data = yamlio.load_file(str(release))
        data["counts"] = rules.counts(tree)
        data["oss_fuzz"]["projects"] = tree.oss_fuzz_project_count()
        linked = {name for h in tree.harnesses() for name in facts.image_libraries(h)}
        data["image_libraries"] = {name: entry for name, entry in
                                   yamlio.load_file(str(ROOT / "release.yaml"))["image_libraries"].items()
                                   if name in linked}
        release.write_text(yamlio.dump(data))

    def plant_proof(self, s):
        """A proof of STUB's statement s, which requires M, with its record and its rendered dune file; release.yaml
        fitted again for it."""
        from oft import generate, names
        tree = self.small_tree()
        p, h = STUB.split("/")
        st = tree.projects[p].harnesses[h].statements[s]
        if st.takes_bound() or st.counterexample is not None or st.proof is not None:
            raise SystemExit("make_unit_records.py: %s cannot take the planted proof" % st.id)
        folder = "%s/proofs/%s" % (unit_dir(STUB), s)
        lib = names.rocq_proof(tree.namespace, p, h, "lib")
        self.plant({folder + "/proof.yaml": "schema: oss-fuzz-theorems/proof/1\nproves: %s\nfingerprint: %s\n"
                    % (st.id, st.fingerprint),
                    folder + "/Proof.v": PROOF_V.format(lib=lib, s=s),
                    folder + "/dune": generate.proof_dune(tree, st.id)})
        self.fit_release()

    def plant_stub(self):
        """STUB's proof folder: the barrier dune, the library of I and M, and the proof of STUB_PROOF."""
        from oft import generate, names
        p, h = STUB.split("/")
        proofs = unit_dir(STUB) + "/proofs"
        tree = self.small_tree()
        lib = names.rocq_proof(tree.namespace, p, h, "lib")
        self.plant({proofs + "/dune": generate.barrier_dune(),
                    proofs + "/lib/dune": generate.proof_lib_dune(tree.namespace, tree.opam_stem, p, h, ()),
                    proofs + "/lib/I.v": I_V,
                    proofs + "/lib/M.v": M_V.format(lib=lib)})
        self.plant_proof(STUB_PROOF)

    def plant_controls(self):
        """controls/: a copy of check.bzl whose driver is a copy of unit_check.py that writes run()'s lines whole and
        proof_jobs' line, read again at the run's end (LEAKED), and which loads check.bzl's facts provider, so
        that the copy's check takes the facts target that the others take."""
        check = (ROOT / "buck2/rules/rocq/check.bzl").read_text()
        check = check.replace('load(":defs.bzl"', 'load("//buck2/rules/rocq:check.bzl", "UnitFactsInfo")\n'
                                                  'load("//buck2/rules/rocq:defs.bzl"')
        check, provider = re.subn(r"(?ms)^UnitFactsInfo = provider\(.*?^\}\)\n", "", check)
        check = check.replace('"root//buck2/rules/rocq:unit_check.py"', '"root//controls:unit_check_leaky.py"')
        driver = (ROOT / "buck2/rules/rocq/unit_check.py").read_text()
        if LEAKY not in driver or '"root//controls:unit_check_leaky.py"' not in check or provider != 1:
            raise SystemExit("make_unit_records.py: the planted driver cannot be made")
        self.plant({"controls/check.bzl": check,
                    "controls/unit_check_leaky.py": driver.replace(LEAKY, LEAKED),
                    "controls/BUCK": 'export_file(name = "unit_check_leaky.py", visibility = ["PUBLIC"])\n'})

    def view(self, unit, part, code, statements):
        """[(tree path, source)] of the view of unit's part: unitpaths.view's paths, each folder by its files, the
        binaries left out, each .v by its code action's output, and for the build part the dune-project of its
        forms."""
        from oft import facts, unitpaths
        rels = unitpaths.view(str(self.tree), unit, part)
        bins = unitpaths.binaries(unit, part)
        out = {}
        for rel in rels:
            if rel == bins:
                continue
            path = self.tree / rel
            files = [rel] if path.is_file() else sorted(os.path.relpath(os.path.join(dp, f), self.tree)
                                                        for dp, _dn, fn in os.walk(path) for f in fn)
            for f in files:
                if f == unit_dir(unit) + "/Statements.v":
                    out[f] = statements
                elif f.endswith(".v"):
                    out[f] = "%s[%s]" % (code, f)
                else:
                    out[f] = f
        if part == "build":
            p = unit.split("/")[0]
            forms = unitpaths.dune_project_forms(unitpaths.forms((self.tree / "dune-project").read_text()), p,
                                                 facts.read_release_names(str(self.tree))[1])[2]
            rel = "views/%s/dune-project" % unit.replace("/", "__")
            self.plant({rel: "\n\n".join(forms) + "\n"})
            out["dune-project"] = rel
        siblings = unitpaths.siblings(str(self.tree), unit)
        if siblings:
            raise SystemExit("make_unit_records.py: %s has siblings that may name a model" % unit)
        return sorted(out.items())

    def code_targets(self, prefix, unit, part):
        """The BUCK text of unit's Statements.v action, where it has one, and of the code action of the other .v
        files of its view of part, and that view."""
        d = unit_dir(unit)
        view = self.view(unit, part, ":%s-code" % prefix, ":%s-statements-code" % prefix)
        sources = [rel for rel, _src in view if rel.endswith(".v") and rel != d + "/Statements.v"]
        text = ('rocq_statement_code(name = "%s-statements-code", src = "%s/Statements.v", tools = TOOLS, '
                'pydeps = ":pydeps", toolchain = CHECKER)\n' % (prefix, d)
                if (self.tree / d / "Statements.v").is_file() else "")
        text += ('rocq_code(\n    name = "%s-code",\n    srcs = %s,\n    tools = TOOLS,\n    pydeps = ":pydeps",\n'
                 '    toolchain = CHECKER,\n)\n' % (prefix, python_dict([(s, s) for s in sources])))
        return text, view

    def unit_targets(self, tree, prefix, unit, toolchain):
        """The BUCK text of unit's image modules and of its theories with the toolchain expression toolchain, and the
        theory targets of the unit's check."""
        from oft import names
        d = unit_dir(unit)
        p, h = unit.split("/")
        text = []
        statements = {f: "%s/%s" % (d, f) for f in sorted(os.listdir(self.tree / d))
                      if f.endswith(".v") and f != "Statements.v"}
        if (self.tree / d / "Statements.v").is_file():
            statements["Statements.v"] = ":%s-statements-code" % prefix
        for module, elf, args, segments in images_of((self.tree / d / "images" / "dune").read_text()):
            target = "%s-image-%s" % (prefix, module)
            text.append('rocq_elf_snapshot(\n    name = "%s",\n    archive = ":archive",\n    elf = "%s/%s",\n'
                        '    module = "%s",\n    args = %s,\n    segments = %s,\n    toolchain = CHECKER,\n)\n'
                        % (target, h, elf, module, json.dumps(args), json.dumps(segments)))
            for f in [module + ".v"] + hex_files(module, segments):
                statements["images/" + f] = ":%s[%s]" % (target, f)
        proofs = d + "/proofs"
        shared = [":core"] + ([":common"] if tree.uses_common(unit) else [])
        lib_files = sorted(os.path.relpath(os.path.join(dp, f), self.tree / proofs / "lib")
                           for dp, _dn, fn in os.walk(self.tree / proofs / "lib") for f in fn if f.endswith(".v"))
        proof_dirs = sorted(s for s in os.listdir(self.tree / proofs) if (self.tree / proofs / s / "proof.yaml").is_file())
        st = "%s-statements" % prefix
        deps = shared + [":" + st]
        text.append('rocq_theory(\n    name = "%s",\n    logical = "%s",\n    root = "%s",\n    srcs = %s,\n'
                    '    deps = [":core"],\n    loadpath = %s,\n    toolchain = %s,\n)\n'
                    % (st, tree.projects[p].harnesses[h].data["rocq"], d, python_dict(sorted(statements.items())),
                       json.dumps(theories_of((self.tree / d / "dune").read_text())), toolchain))
        if lib_files:
            lib = "%s-lib" % prefix
            text.append('rocq_theory(\n    name = "%s",\n    logical = "%s",\n    root = "%s/lib",\n    srcs = %s,\n'
                        '    deps = %s,\n    loadpath = %s,\n    toolchain = %s,\n)\n'
                        % (lib, names.rocq_proof(tree.namespace, p, h, "lib"), proofs,
                           python_dict([(f, "%s/lib/%s" % (proofs, f)) for f in lib_files]),
                           json.dumps(deps),
                           json.dumps(theories_of((self.tree / proofs / "lib" / "dune").read_text())), toolchain))
            deps.append(":" + lib)
        proof_targets = {s: "%s-%s" % (prefix, s) for s in proof_dirs}
        for s, target in proof_targets.items():
            main = "Refutation.v" if (self.tree / proofs / s / "Refutation.v").is_file() else "Proof.v"
            text.append('rocq_theory(\n    name = "%s",\n    logical = "%s",\n    root = "%s/%s",\n'
                        '    srcs = {"%s": "%s/%s/%s"},\n    deps = %s,\n    loadpath = %s,\n    toolchain = %s,\n)\n'
                        % (target, names.rocq_proof(tree.namespace, p, h, s), proofs, s, main, proofs, s, main,
                           json.dumps(deps), json.dumps(theories_of((self.tree / proofs / s / "dune").read_text())),
                           toolchain))
        return "\n".join(text), deps + [":" + target for target in proof_targets.values()]

    def check_target(self, name, unit, part, view, image, theories=(), pydeps=True, rule="rocq_unit_check",
                     proof_gib=None):
        return ('%s(\n    name = "%s",\n    unit = "%s",\n    part = "%s",\n    view_srcs = %s,\n    facts = ":facts",\n'
                '    tools = TOOLS,\n    image = %s,\n%s    theories = %s,\n    binaries = [":archive"],\n%s)\n'
                % (rule, name, unit, part, python_dict(view), image, '    pydeps = ":pydeps",\n' if pydeps else "",
                   json.dumps(list(theories)),
                   "    proof_gib = %d,\n" % proof_gib if proof_gib is not None else ""))

    def write_build(self):
        """The scratch tree's BUCK, from the tree as it is."""
        from oft import names
        tree = self.small_tree()
        asset = tree.projects[PROJECT].data["assets"]["bin"]
        stock_code, stock_view = self.code_targets("u", STOCK, "build")
        stub_code, stub_view = self.code_targets("b", STUB, "build")
        runs_code, runs_view = self.code_targets("s", RUNS, "counterexamples")
        stock_text, stock = self.unit_targets(tree, "u", STOCK, "CHECKER")
        stub_text, stub = self.unit_targets(tree, "b", STUB, '":stub"')
        text = [
            'load("@toolchains//rocq:defs.bzl", "rocq_toolchain", "toolchain_name")\n'
            'load("//buck2/rules/rocq:defs.bzl", "ossv_archive", "rocq_code", "rocq_elf_snapshot", "rocq_pydeps", '
            '"rocq_statement_code", "rocq_theory")\n'
            'load("//buck2/rules/rocq:check.bzl", "oft_unit_facts", "rocq_unit_check")\n'
            'load("//controls:check.bzl", leaky_unit_check = "rocq_unit_check")\n',
            'CHECKER = "toolchains//rocq:" + toolchain_name("%s")\n' % CHECKER,
            'RUNNER = "toolchains//rocq:" + toolchain_name("%s")\n' % RUNNER,
            'TREE = CHECKER + "-tree"\n',
            "TOOLS = glob(%s)\n" % json.dumps(TOOLS_GLOBS),
            'rocq_toolchain(name = "stub", tree = TREE, compile = "//buck2/rules/rocq/tests:standin", '
            'visibility = ["PUBLIC"])\n',
            'rocq_pydeps(name = "pydeps", requirements = "tools/oft/requirements.txt", toolchain = CHECKER)\n',
            'ossv_archive(name = "archive", file = "%s", sha256 = "%s", size = %d)\n'
            % (asset["file"], asset["sha256"], asset["bytes"]),
            "# The scratch tree's facts files: every file but the .v files (Distribution.v and shape files kept), and\n"
            "# the files whose existence alone the facts read, each proof's main file, each counterexample's input\n"
            "# and each .v file of common/.\n"
            "FACTS = glob(%s, exclude = %s) + glob(%s)\n"
            % (json.dumps(FACTS_GLOBS), json.dumps(["projects/**/*.v", "projects/*/*/counterexamples/*/*.bin"]),
               json.dumps(["projects/*/*/Distribution.v", "projects/*/*/shape/*.v"])),
            "STAND_INS = glob(%s, exclude = %s) + glob([\"common/**/*.v\"])\n"
            % (json.dumps(["projects/*/*/proofs/*/Proof.v", "projects/*/*/proofs/*/Refutation.v",
                           "projects/*/*/counterexamples/*/*.bin"]), json.dumps(["projects/*/*/proofs/lib/**"])),
            'oft_unit_facts(\n    name = "facts",\n    units = %s,\n    srcs = {f: f for f in FACTS},\n'
            '    stand_ins = STAND_INS,\n    tools = TOOLS,\n    pydeps = ":pydeps",\n    image = CHECKER,\n)\n'
            % json.dumps(list(UNITS)),
            'rocq_theory(\n    name = "core",\n    logical = "%s",\n    root = "theories",\n'
            '    srcs = {f.removeprefix("theories/"): f for f in glob(["theories/*.v"])},\n    loadpath = %s,\n'
            '    toolchain = CHECKER,\n)\n'
            % (names.rocq_core(tree.namespace), json.dumps(theories_of((self.tree / "theories" / "dune").read_text()))),
            'rocq_theory(\n    name = "common",\n    logical = "%s",\n    root = "common",\n'
            '    srcs = {f.removeprefix("common/"): f for f in glob(["common/**"])},\n    deps = [":core"],\n'
            '    loadpath = %s,\n    toolchain = CHECKER,\n)\n'
            % (names.rocq_common(tree.namespace), json.dumps(theories_of((self.tree / "common" / "dune").read_text()))),
            stock_code, stub_code, runs_code, stock_text, stub_text,
            self.check_target("u-build", STOCK, "build", stock_view, "CHECKER", stock),
            self.check_target("b-build", STUB, "build", stub_view, '":stub"', stub),
            self.check_target("b-build-gib", STUB, "build", stub_view, '":stub"', stub, proof_gib=JOBS_GIB),
            self.check_target("b-build-gib-leaky", STUB, "build", stub_view, '":stub"', stub,
                              rule="leaky_unit_check", proof_gib=JOBS_GIB),
            self.check_target("s-counterexamples", RUNS, "counterexamples", runs_view, "RUNNER", pydeps=False),
        ]
        self.plant({"BUCK": "\n".join(text)})

    def git(self, *args):
        """git in the scratch tree. Behind a commit it would pack the tree's loose objects, and a build whose Buck2
        walks the tree at that moment ends at the folder that goes."""
        return subprocess.run(["git", "-C", str(self.tree), "-c", "user.name=records", "-c",
                               "user.email=records@invalid", "-c", "gc.auto=0", "-c", "maintenance.auto=false", *args],
                              check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)

    def env(self):
        return {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "HOME": str(self.home), "TMPDIR": str(self.tmp),
                "LANG": "C.UTF-8", "BUCK2_CACHE": os.environ.get("BUCK2_CACHE", str(self.home / "buck2-cache")),
                "BUILD_SERVICE_ENDPOINT": os.environ["BUILD_SERVICE_ENDPOINT"]}

    def buck2(self, args, **kwargs):
        return subprocess.run([str(WRAPPER), *args], cwd=self.tree, env=self.env(), stdin=subprocess.DEVNULL,
                              timeout=STEP_SECONDS, check=False, **kwargs)

    def build(self, name, targets):
        out = self.logs / name
        shutil.rmtree(out, ignore_errors=True)
        out.mkdir(parents=True)
        log, report = out / "event.json-lines", out / "report.json"
        with self.session():
            run = self.buck2(["build", "--remote-only", "--event-log", str(log), "--build-report", str(report),
                              *targets])
        (out / "status").write_text("%d\n" % run.returncode)
        print("make_unit_records.py: %s: buck2 build exited %d" % (name, run.returncode), file=sys.stderr)
        r = self.buck2(["log", "graph", str(log)], capture_output=True, text=True)
        (out / "graph.jsonl").write_text(r.stdout)
        buck_out = self.tree / "buck-out" / "v2"
        digests, texts = {}, {}
        for top in ("art", "gen"):
            for f in sorted(p for p in (buck_out / top).rglob("*") if p.is_file() and not p.is_symlink()):
                rel = os.path.relpath(f, buck_out)
                digests[rel] = hashlib.sha256(f.read_bytes()).hexdigest()
                if f.suffix in (".out",) or f.name == "declared.json":
                    texts[rel] = f.read_text()
        (out / "outputs.json").write_text(json.dumps(digests, indent=1, sort_keys=True) + "\n")
        (out / "texts.json").write_text(json.dumps(texts, indent=1, sort_keys=True) + "\n")
        return run.returncode


def built_out(found, target):
    """The values of found ({path below buck-out/<isolation dir>/: value}) of target's build.out: under __<target>__/,
    with or without the folder of a content-based path."""
    return [v for p, v in found.items() if re.search(r"/__%s__/(?:[0-9a-f]{16}/)?build\.out$" % re.escape(target), p)]


# The lines of the planted driver's output in unit-jobs that say how the proofs ran: check.proofs_apart's, two at a
# time; and proof_jobs', JOBS, which is COUNT where it took its count from the action's own limits, each with each
# cgroup2 file that it read, cpu.max or memory.max of the folders from the action's own up to its mount's point, and
# what that reads (READ), and the CPUs that it may run on (OWN), and UNREAD where it could not read both and ran one at
# a time.
APART = re.compile(r"\S+: 2 statement\(s\) with a proof, each in a process of its own, 2 at a time")
JOBS = re.compile(r"\d+ proof\(s\) at once\b.*")
READ = {"cpu": r"(?:/\S*)?/cpu\.max reads (?:\d+|max) \d+", "memory": r"(?:/\S*)?/memory\.max reads (?:\d+|max)"}
OWN = r" and this process may run on \d+ of \d+ CPUs"
COUNT = re.compile(r"(\d+) proof\(s\) at once at (\d+) GiB a proof, from this process's own limits: (\d+) CPU\(s\), "
                   r"{cpu}(?: and {cpu})*{own}; (\d+) bytes of memory, {memory}(?: and {memory})*"
                   .format(own=OWN, **READ))
UNREAD = re.compile(r"1 proof\(s\) at once at \d+ GiB a proof, as this process cannot read both limits of its own: .*")


def jobs_reading(out):
    """(the lines of APART and JOBS of b-build-gib-leaky's output, [why] the build of out proves no check of G at two
    proofs at once from the action's own limits): the build failed; a target of JOBS_TARGETS has not one build.out;
    b-build-gib's is not b-build's byte for byte; the planted driver's output holds not one line of APART, or not one
    of JOBS; or that line says that proof_jobs could not read both limits (UNREAD), is not COUNT, which names the files
    of the limits that gave its figures, holds a figure above a std runner's own (STD_CPUS, STD_MEMORY), or a count
    other than 2 at JOBS_GIB GiB."""
    status = int((out / "status").read_text())
    if status:
        return [], ["the build exited %d" % status]
    outputs = json.loads((out / "outputs.json").read_text())
    texts = json.loads((out / "texts.json").read_text())
    found = {t: len(built_out(outputs, t)) for t in JOBS_TARGETS}
    why = ["%d build.out of %s" % (n, t) for t, n in found.items() if n != 1]
    if why:
        return [], why
    (plain,), (gib,) = built_out(outputs, "b-build"), built_out(outputs, "b-build-gib")
    if gib != plain:
        why.append("b-build-gib's build.out, of SHA-256 %s, is not b-build's, of %s" % (gib, plain))
    leaky = built_out(texts, "b-build-gib-leaky")
    lines = leaky[0].splitlines() if len(leaky) == 1 else []
    apart = [line for line in lines if APART.fullmatch(line)]
    jobs = [line for line in lines if JOBS.fullmatch(line)]
    if len(apart) != 1:
        why.append("b-build-gib-leaky's output holds %d lines of two proofs at a time" % len(apart))
    if len(jobs) != 1:
        why.append("b-build-gib-leaky's output holds %d lines of proof_jobs" % len(jobs))
        return apart + jobs, why
    line, count = jobs[0], COUNT.fullmatch(jobs[0])
    if UNREAD.fullmatch(line):
        why.append("b-build-gib-leaky's output holds %r: proof_jobs could not read both limits of the action's own"
                   % line)
    elif not count:
        why.append("b-build-gib-leaky's output holds %r, whose figures come from no limit file of the action's own"
                   % line)
    elif int(count[3]) > STD_CPUS or int(count[4]) > STD_MEMORY:
        why.append("b-build-gib-leaky's output holds %r, whose figures are above a std runner's own %d CPU(s) and %d "
                   "bytes: the node's, not the action's" % (line, STD_CPUS, STD_MEMORY))
    elif count.group(1, 2) != ("2", str(JOBS_GIB)):
        why.append("b-build-gib-leaky's output holds %r, not proof_jobs' count 2 at %d GiB a proof" % (line, JOBS_GIB))
    return apart + jobs, why


def make_jobs(args):
    """The part jobs, in a work folder of its own: NEW_PROOF planted in STUB beside STUB_PROOF, then the build jobs of
    the facts action and JOBS_TARGETS, read by jobs_reading."""
    s = Scratch(args.work, args.run, args.lock)
    s.plant_proof(NEW_PROOF)
    s.write_build()
    s.commit("jobs")
    s.build(PREFIX + "jobs", ["//:facts"] + ["//:" + t for t in JOBS_TARGETS])
    lines, why = jobs_reading(s.logs / (PREFIX + "jobs"))
    for line in lines:
        print("make_unit_records.py: jobs: %s" % line, file=sys.stderr)
    if why:
        raise SystemExit("make_unit_records.py: the build jobs proves no check of G at two proofs at once: %s; its "
                         "logs are in %s" % ("; ".join(why), s.logs))
    return 0


def make(args):
    if not os.environ.get("BUILD_SERVICE_ENDPOINT"):
        raise SystemExit("make_unit_records.py: BUILD_SERVICE_ENDPOINT is unset: start the token route first")
    if args.part == "jobs":
        return make_jobs(args)
    s = Scratch(args.work, args.run, args.lock)
    if s.build(COLD, ["//:facts", "//:u-build", "//:b-build", "//:s-counterexamples"]):
        raise SystemExit("make_unit_records.py: the build cold failed; its logs are in %s" % s.logs)
    return 0


def publish(args):
    """Writes records/unit-* again from the build COLD of the work folder, and no other file of records/."""
    work = Path(args.work)
    RECORDS.mkdir(exist_ok=True)
    for old in RECORDS.glob(PREFIX + "*"):
        old.unlink()
    clean = mrr.cleaner(work, "make_unit_records.py")
    build = work / "logs" / COLD
    (RECORDS / (COLD + ".graph.jsonl")).write_text(clean(COLD, mrr.cut_graph((build / "graph.jsonl").read_text())))
    lines = (build / "event.json-lines").read_text().splitlines()
    (RECORDS / (COLD + ".json-lines")).write_text(clean(COLD, "\n".join(mrr.cut_events(lines)) + "\n"))
    return 0


def main(argv=None):
    p = argparse.ArgumentParser(prog="make_unit_records.py")
    sub = p.add_subparsers(dest="command", required=True)
    m = sub.add_parser("make")
    m.add_argument("--work", required=True)
    m.add_argument("--run", required=True)
    m.add_argument("--lock")
    m.add_argument("--part", choices=("main", "jobs"), default="main")
    sub.add_parser("publish").add_argument("--work", required=True)
    args = p.parse_args(argv)
    return make(args) if args.command == "make" else publish(args)


if __name__ == "__main__":
    sys.exit(main())
