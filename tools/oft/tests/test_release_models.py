"""L1 of OSSV-798 (its plan, "The lists written first"): each surface of a release that states a unit's model or
checker states the model and the checker of that unit.  The fixture is helpers.mixed_models_tree(): alpha names model M
in its project.yaml, beta/one names M in its harness.yaml, and beta/two, gamma and the fixture's own projects name
none.  The test adds delta, which names M in its project.yaml and whose one fuzz target has no proof, copies this
checkout's docs/ into the fixture, cuts it as a release (oft release-tree) and reads the cut.

SURFACES has one row for each surface.  A row reads one surface for one unit and gives what the surface states for that
unit: its model commit, its checker and its source (harness, project or release: the file whose blocks are in force,
as `python3 -m oft.unitmodel --json` gives it in its key "from"), or None when the surface states nothing for that unit.
A surface that names a model by a reference ("the checker image that release.yaml names") states the model of the file
it refers to, and the row reads that file in the cut.  Each row's docstring says exactly what it reads.  Then a scan
reads every file of the cut: each line that holds M's commit or digest, or the default's, is a line that a row reads; no
such line gives the default for a moved unit; and no file says that the release has one model (ONE_MODEL_CLAIMS).

It fails when the cut refuses the tree, or when a surface does not state a moved unit's model.  Each failure names the
first surface and unit that is wrong."""
import collections
import contextlib
import glob
import io
import json
import os
import re
import shutil
import subprocess
import sys
import unittest

import yaml

from oft import facts, layout, release_tree, unitmodel
from oft.tests import helpers
from oft.tests.helpers import REPO

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = ("/tools/oft/phrasebook.yaml",)
TEST_FOLDERS = (
    "/docs",
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = (
    "/oft",
    "/projects",
    "/release.yaml",
    ".",
    "README.md",
)

TOOLS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))   # tools/oft/tests -> tools
DOCS = os.path.join(REPO, "docs")
with open(os.path.join(helpers.FIXTURE, "release.yaml"), encoding="utf-8") as _f:
    _RELEASE = yaml.safe_load(_f)

# What a surface states for a unit: its model commit, its checker and its source, each None when the surface does not
# state it; said quotes where the surface says it, for the failure message, and is never compared
Claim = collections.namedtuple("Claim", "commit checker source said", defaults=(None,))
FIELDS = ("commit", "checker", "source")
DEFAULT = Claim(_RELEASE["semantics"]["commit"], _RELEASE["images"]["checker"], "release")
# A project at M with one fuzz target and no proof, which PublishedClaims adds to the fixture: the page of that fuzz
# target gives a command that checks its statements alone (check_it)
UNPROVED_PROJECT, UNPROVED_UNIT = "delta", "delta/one"
MOVED = helpers.MIXED_PROJECT_UNITS + (helpers.MIXED_HARNESS_UNIT, UNPROVED_UNIT)


def want(unit):
    """The unit's resolver answer in the fixture: M from its project.yaml (alpha's and delta's) or its harness.yaml,
    else the default."""
    if unit in helpers.MIXED_PROJECT_UNITS or unit == UNPROVED_UNIT:
        return Claim(helpers.MIXED_MODEL_COMMIT, helpers.MIXED_MODEL_CHECKER, "project")
    if unit == helpers.MIXED_HARNESS_UNIT:
        return Claim(helpers.MIXED_MODEL_COMMIT, helpers.MIXED_MODEL_CHECKER, "harness")
    return DEFAULT


# A model commit in full: 40 hex digits that are not part of a longer run (a checker's 64-hex digest)
COMMIT = re.compile(r"(?<![0-9a-f])[0-9a-f]{40}(?![0-9a-f])")
CHECKER = unitmodel.CHECKER_PATTERN
NAMED = re.compile(r"`([^`]+)`")
# The sentence of a default unit's page (D1: it stays as it is today, harness-README.md.tmpl needs_release)
DEFAULT_SENTENCE = "Checking needs the checker image that release.yaml names"
# The README's block for a release whose model is not public (README.md.tmpl not_checkable)
NOT_CHECKABLE = "Nothing here can be checked from outside yet."


def _pattern(sentence):
    return re.compile(r"\s+".join(re.escape(w) for w in sentence.split()))


# Sentences that say the release has one model, release.yaml's, which is false for a release with a moved unit. Each
# one was in the docs or in the generator before OSSV-798, in the file its comment names
ONE_MODEL_CLAIMS = tuple((s, _pattern(s)) for s in (
    "Every statement and every proof in this release uses one LPS version",            # docs/semantics.md
    "names the one LPS commit that every statement and proof of this release uses",    # docs/semantics.md
    "A public project may not name its own model",                                     # docs/checking.md
    "a public release still carries one model",                                        # docs/checking.md
    "All of them use one LPS version",                                                 # README.md.tmpl one_model
    "Every proof uses the LPS version and the checker image that [release.yaml](../release.yaml) names.",  # PROOFS.md
))
# The documents that row (k) reads (plan t11)
DOCUMENTS = ("docs/checking.md", "docs/semantics.md", "docs/trust.md")


class Wrong(Exception):
    """A surface states something for a unit that is false, or that cannot be read as one model and one checker."""


def line_of(text, at):
    """The number (1-based) of the line of text that holds the character at."""
    return text.count("\n", 0, at) + 1


def md_blocks(text):
    """The blocks of a Markdown text: its paragraphs, split at blank lines, and each list item apart."""
    out = []
    for para in re.split(r"\n[ \t]*\n", text):
        out += [b for b in re.split(r"\n(?=[ \t]*(?:[-*]|\d+\.)[ \t])", para) if b.strip()]
    return out


def commands(lines):
    """The words of each shell command of the code lines of lines (each indented four spaces), each line that ends in a
    backslash joined to the next."""
    out, cur = [], []
    for line in lines:
        if not line.startswith("    "):
            if cur:
                out.append(cur)
                cur = []
            continue
        text = line.strip()
        more = text.endswith("\\")
        cur += (text[:-1] if more else text).split()
        if not more:
            out.append(cur)
            cur = []
    if cur:
        out.append(cur)
    return out


def checked_unit(words):
    """The index, in an `./oft check <unit>` command's words, of the unit it names, or None."""
    for i in range(2, len(words)):
        if words[i - 2:i] == ["./oft", "check"]:
            return i
    return None


def named_source(text, unit):
    """(source, how) that text names for unit: harness when it names the unit as `<p>/<h>` in backquotes, project when
    it names its project as `<p>`, else release; how says which it names."""
    names, p = set(NAMED.findall(text)), unit.split("/")[0]
    if unit in names:
        return "harness", "`%s`" % unit
    if p in names:
        return "project", "`%s`" % p
    return "release", "neither `%s` nor `%s`" % (unit, p)


def one(found, what):
    """The one distinct item of found; Wrong when there is not exactly one."""
    found = sorted(set(found))
    if len(found) != 1:
        raise Wrong("names %d %s (%s), not one" % (len(found), what, ", ".join(found) or "none"))
    return found[0]


class Cut:
    """The cut tree at root, and each line a row read (seen: {(path, line number from 1)})."""

    def __init__(self, root):
        self.root, self.seen, self._lines, self._json, self._facts = root, set(), {}, None, None

    def path(self, *rel):
        return os.path.join(self.root, *rel)

    def lines(self, rel, mark=True):
        """The lines of the cut's file rel (Wrong when the cut has none); with mark, every one of them is read."""
        if rel not in self._lines:
            if not os.path.isfile(self.path(rel)):
                raise Wrong("%s is not in the cut" % rel)
            with open(self.path(rel), encoding="utf-8", errors="replace") as f:
                self._lines[rel] = f.read().splitlines()
        if mark:
            self.mark(rel, 0, len(self._lines[rel]))
        return self._lines[rel]

    def mark(self, rel, first, end):
        """The lines first to end (0-based, end not included) of rel are read."""
        self.seen.update((rel, n + 1) for n in range(first, end))

    def section(self, rel, heading):
        """The lines of rel's section `## heading`, up to the next `## ` heading, all of them read."""
        lines = self.lines(rel, mark=False)
        if "## " + heading not in lines:
            raise Wrong("%s has no section `## %s`" % (rel, heading))
        start = lines.index("## " + heading)
        end = next((n for n in range(start + 1, len(lines)) if lines[n].startswith("## ")), len(lines))
        self.mark(rel, start, end)
        return lines[start + 1:end]

    def yaml(self, rel, mark=True):
        return yaml.safe_load("\n".join(self.lines(rel, mark)))

    def units(self):
        """Every unit of the cut: each projects/<p>/<h>/ that holds a harness.yaml, sorted."""
        return sorted("/".join(os.path.relpath(p, self.path("projects")).split(os.sep)[:2])
                      for p in glob.glob(self.path("projects", "*", "*", "harness.yaml")))

    def release_claim(self, said=None):
        """What release.yaml of the cut names: semantics.commit and images.checker."""
        r = self.yaml("release.yaml", mark=False)
        return Claim(r["semantics"]["commit"], r["images"]["checker"], "release", said)

    def blocks(self, rel):
        """(semantics.commit, images.checker) that the cut's rel names with its two blocks, or None with neither; Wrong
        when it names one block alone, or a block that is not a mapping."""
        data = self.yaml(rel, mark=False) or {}
        named = [k for k in unitmodel.BLOCKS if k in data]
        if not named:
            return None
        if len(named) == 1 or not all(isinstance(data[k], dict) for k in named):
            raise Wrong("%s does not name both blocks, each a mapping" % rel)
        return data["semantics"].get("commit"), data["images"].get("checker")

    def file_claim(self, unit, source, said=None):
        """What the file of source names for unit, read in the cut: its harness.yaml's blocks (harness), its
        project.yaml's (project), or release.yaml's (release)."""
        if source == "release":
            return self.release_claim(said)
        p, h = unit.split("/")
        rel = "projects/%s/%s/harness.yaml" % (p, h) if source == "harness" else "projects/%s/project.yaml" % p
        named = self.blocks(rel)
        return Claim(*(named or (None, None)), source, said if named else "%s names no model" % rel)

    def resolved(self, unit, said=None):
        """The unit's model by the resolver's order, read in the cut: its harness.yaml's blocks, else its
        project.yaml's, else release.yaml's."""
        p, h = unit.split("/")
        for source, rel in (("harness", "projects/%s/%s/harness.yaml" % (p, h)),
                            ("project", "projects/%s/project.yaml" % p)):
            if os.path.isfile(self.path(rel)) and self.blocks(rel):
                return self.file_claim(unit, source, said)
        return self.release_claim(said)

    def proved(self, unit):
        """Whether unit has a proof in the cut: a statement of it has one (facts.Statement.proof, of the cut's facts,
        loaded once), as `oft check` reads it (check.run) and the page's command gives it (generate.harness_readme)."""
        if self._facts is None:
            self._facts = facts.load(self.root)
        p, h = unit.split("/")
        return any(s.proof for s in self._facts.projects[p].harnesses[h].statements.values())

    def readme_docker(self):
        """The words of the README's "Check a proof" `docker run` command, the index of its image and the index of the
        unit its `./oft check` names."""
        for words in commands(self.section("README.md", "Check a proof")):
            if words[:2] == ["docker", "run"]:
                image = next((i for i, w in enumerate(words) if CHECKER.fullmatch(w)), None)
                unit = checked_unit(words)
                if image is None or unit is None:
                    raise Wrong("README.md's `docker run` command names no checker image or no `./oft check <unit>`")
                return words, image, unit
        raise Wrong("README.md's \"Check a proof\" has no `docker run` command")

    def unitmodel_json(self):
        """{unit: object} of `python3 -m oft.unitmodel --root <cut> --json --all`, run from this checkout's tools/."""
        if self._json is None:
            done = subprocess.run([sys.executable, "-B", "-m", "oft.unitmodel", "--root", self.root, "--json",
                                   "--all"], cwd=TOOLS, capture_output=True, text=True)
            if done.returncode != 0:
                raise Wrong("python3 -m oft.unitmodel --json exits %d: %s" % (done.returncode, done.stderr.strip()))
            self._json = {o["unit"]: o for o in map(json.loads, done.stdout.splitlines())}
        return self._json


# ------------------------------------------------------------------ which units a row covers

def every(cut, unit):
    return True


def no_unit(cut, unit):
    return False


def with_builds(cut, unit):
    """The unit has a published build, so its page has a "Check it" command (harness-README.md.tmpl check_it)."""
    p, h = unit.split("/")
    builds = cut.yaml("projects/%s/%s/harness.yaml" % (p, h), mark=False).get("builds") or {}
    return any(not rec.get("withheld") for rec in builds.values())


def with_proof(cut, unit):
    """The cut keeps a proof of the unit, in either layout."""
    p, h = unit.split("/")
    return any(glob.glob(cut.path(layout.proofs_dir(p, h, lay), "*", "proof.yaml")) for lay in layout.LAYOUTS)


def the_example(cut, unit):
    """The unit is the one the README's "Check a proof" checks."""
    words, _image, at = cut.readme_docker()
    return words[at] == unit


def at_the_default(cut, unit):
    return want(unit).source == "release"


# ------------------------------------------------------------------ the rows

def check_it(cut, unit):
    """(a) The harness page's "Check it" section: projects/<p>/<h>/README.md from `## Check it` to its end
    (generate.harness_readme; harness-README.md.tmpl check_it, needs_release, needs_own).  A page that holds
    DEFAULT_SENTENCE states release.yaml's model (D1: a default unit's page keeps that sentence), and any model commit
    or checker image it also names must be release.yaml's.  Any other page states the unit's own model (D1, plan t3
    item 2), read so: the commit is the one model commit it names in full (COMMIT: the page links a published model's
    commit, as generate._model_commit writes it); the checker is the one checker image it names
    (unitmodel.CHECKER_PATTERN); the source is the first of `harness.yaml` and `project.yaml` that it names (harness or
    project); and the page holds the complete command: the words of the README's "Check a proof" `docker run` command,
    with that checker in place of the README's image, the unit in place of the README's `./oft check <unit>` and the
    parts that the unit has in place of the README's `--parts` (line breaks, backslashes and white space aside).  So
    it ends `./oft check <p>/<h> --parts statements,proofs` for a unit with a proof (Cut.proved), and `./oft check
    <p>/<h> --parts statements` for a unit with none, since `oft check` refuses the part proofs of a unit with no
    proof."""
    p, h = unit.split("/")
    rel = "projects/%s/%s/README.md" % (p, h)
    lines = cut.section(rel, "Check it")
    text = "\n".join(lines)
    prose = " ".join(text.split())
    checkers = CHECKER.findall(text)
    commits = COMMIT.findall(CHECKER.sub("", text))
    if DEFAULT_SENTENCE in prose:
        claim = cut.release_claim("%s: \"%s\"" % (rel, DEFAULT_SENTENCE))
        other = sorted({c for c in checkers if c != claim.checker} | {c for c in commits if c != claim.commit})
        if other:
            raise Wrong("%s says \"%s\" and also names %s" % (rel, DEFAULT_SENTENCE, ", ".join(other)))
        return claim
    checker = one(checkers, "checker images")
    commit = one(commits, "model commits in full")
    files = sorted((prose.find(f), s) for f, s in (("harness.yaml", "harness"), ("project.yaml", "project"))
                   if f in prose)
    if not files:
        raise Wrong("%s names neither harness.yaml nor project.yaml, the file that names its model" % rel)
    words, image, at = cut.readme_docker()
    if words[at + 1:at + 2] != ["--parts"] or len(words) < at + 3:
        raise Wrong("README.md's `./oft check %s` gives no `--parts`" % words[at])
    command = list(words)
    command[image], command[at] = checker, unit
    command[at + 2] = "statements,proofs" if cut.proved(unit) else "statements"
    if command not in commands(lines):
        raise Wrong("%s has no complete command in its checker: `%s`" % (rel, " ".join(command)))
    return Claim(commit, checker, files[0][1], rel)


def versions(cut, unit):
    """(b) The README's Versions table (README.md.tmpl file, own_model_row).  A row whose first cell names the unit as
    `<p>/<h>` in backquotes (`LPS of ...`), else one whose first cell names its project as `<p>`, states that unit's
    own model: the one model commit in full and the one checker image of the row, and as source the file it links
    (harness.yaml: harness; project.yaml: project).  A unit that no such row names has the rows `checker image` and
    `LPS`: the checker is the one checker image of the first, and the commit is the one model commit in full of the
    second, or, when that row gives a version alone (`version X`) and X is release.yaml's semantics.version,
    release.yaml's commit; the source is release."""
    rows = [[c.strip() for c in line.strip().strip("|").split("|")]
            for line in cut.section("README.md", "Versions") if line.startswith("|")]
    for name in (unit, unit.split("/")[0]):
        row = next((r for r in rows if r[0].startswith("LPS of") and name in NAMED.findall(r[0])), None)
        if row is not None:
            text = " | ".join(row)
            source = "harness" if "harness.yaml" in text else "project" if "project.yaml" in text else None
            return Claim(one(COMMIT.findall(CHECKER.sub("", text)), "model commits in full"),
                         one(CHECKER.findall(text), "checker images"), source, "the row `%s`" % row[0])
    checker = next((CHECKER.findall(r[1]) for r in rows if r[0] == "checker image"), None)
    lps = next((" | ".join(r[1:]) for r in rows if r[0] == "LPS"), None)
    if checker is None or lps is None:
        raise Wrong("the Versions table has no row `checker image` or `LPS`")
    commit = COMMIT.findall(CHECKER.sub("", lps))
    version = re.search(r"\bversion ([0-9A-Za-z.+-]+)", lps)
    release = cut.release_claim()
    if commit:
        commit = one(commit, "model commits in full")
    elif version and version.group(1) == cut.yaml("release.yaml", mark=False)["semantics"]["version"]:
        commit = release.commit
    else:
        commit = None
    return Claim(commit, one(checker, "checker images"), "release", "the rows `checker image` and `LPS`")


def what_is_proved(cut, unit):
    """(c) The README's "What is proved" sentence, the paragraph that starts "Every proof is about the binaries"
    (README.md.tmpl one_model, one_model_but).  It states, for a unit it names as `<p>/<h>` in backquotes, the model its
    harness.yaml names; for a unit whose project it names as `<p>`, the model its project.yaml names; and for every
    other unit release.yaml's (named_source): each read in the cut."""
    para = next((line for line in cut.section("README.md", "What is proved")
                 if line.startswith("Every proof is about the binaries")), None)
    if para is None or "LPS" not in para:
        return None
    source, how = named_source(para, unit)
    return cut.file_claim(unit, source, "\"What is proved\" names %s" % how)


def trust(cut, unit):
    """(d) The README's "What you have to trust", its item that starts "- LPS" (README.md.tmpl file, own_model_trust):
    read as (c) reads its sentence (named_source)."""
    item = next((line for line in cut.section("README.md", "What you have to trust") if line.startswith("- LPS")),
                None)
    if item is None:
        return None
    source, how = named_source(item, unit)
    return cut.file_claim(unit, source, "\"What you have to trust\" names %s" % how)


def check_a_proof(cut, unit):
    """(e) The README's "Check a proof" (generate.readme checked_unit_image): its `docker run` command states the
    checker of the unit its `./oft check` names, by the one checker image the command names; it states nothing for any
    other unit."""
    words, image, at = cut.readme_docker()
    return Claim(None, words[image], None, "README.md's \"Check a proof\"") if words[at] == unit else None


def proofs_md(cut, unit):
    """(f) index/PROOFS.md (generate.proofs_md).  A list item `- `<p>/<h>`: ...` that names the unit first, else one
    `- `<p>`: ...` that names its project first, states that unit's own model: the one model commit in full and the
    one checker image of the item, and as source the file it links (harness.yaml: harness; project.yaml: project).
    Every other unit with a proof (Cut.proved) has the lead "Every proof uses the LPS version and the checker image that
    [release.yaml](../release.yaml) names": release.yaml's model, read in the cut.  The lead speaks of proofs alone, so
    it states nothing of a unit with no proof (delta/one)."""
    lines = cut.lines("index/PROOFS.md")
    for name in (unit, unit.split("/")[0]):
        line = next((x for x in lines if x.startswith("- ") and NAMED.findall(x)[:1] == [name]), None)
        if line is not None:
            source = "harness" if "harness.yaml" in line else "project" if "project.yaml" in line else None
            return Claim(one(COMMIT.findall(CHECKER.sub("", line)), "model commits in full"),
                         one(CHECKER.findall(line), "checker images"), source, "index/PROOFS.md `%s`" % name)
    lead = "Every proof uses the LPS version and the checker image that [release.yaml](../release.yaml) names"
    if cut.proved(unit) and lead in " ".join(" ".join(lines).split()):
        return cut.release_claim("index/PROOFS.md's lead")
    return None


def resolver_json(cut, unit):
    """(g) `python3 -m oft.unitmodel --root <cut> --json --all`, this checkout's resolver, run on the cut: the unit's
    object gives its model.commit, its checker and, in the key `from`, its source (OSSV-798 adds the key)."""
    o = cut.unitmodel_json().get(unit)
    if o is None:
        return None
    return Claim(o["model"]["commit"], o["checker"], o.get("from"), None if "from" in o else "no key `from`")


def cut_files(cut, unit):
    """(h) The cut's harness.yaml and project.yaml (plan t4 item 2: the cut keeps a published project's and harness's
    own blocks): the unit's harness.yaml's two blocks, which must be its last two top-level entries (OSSV-775's form),
    state its model with source harness; else its project.yaml's two blocks, with source project; else, with neither,
    release.yaml's, with source release.  Each file is read whole."""
    p, h = unit.split("/")
    rel = "projects/%s/%s/harness.yaml" % (p, h)
    harness = cut.yaml(rel) or {}
    if cut.blocks(rel):
        if list(harness)[-2:] != list(unitmodel.BLOCKS):
            raise Wrong("%s names its model, and its blocks are not its last two entries (%s)"
                        % (rel, ", ".join(list(harness)[-2:])))
        return cut.file_claim(unit, "harness", rel)
    cut.lines("projects/%s/project.yaml" % p)
    if cut.blocks("projects/%s/project.yaml" % p):
        return cut.file_claim(unit, "project", "projects/%s/project.yaml" % p)
    return cut.release_claim("neither %s nor its project.yaml names a model" % rel)


def release_yaml(cut, unit):
    """(i) The cut's release.yaml (D7: it keeps the default): semantics.commit and images.checker state the model of
    each unit at the default; it states nothing for a moved unit."""
    cut.lines("release.yaml")
    return cut.release_claim("release.yaml") if want(unit).source == "release" else None


def not_checkable(cut, unit):
    """(j) The README's not_checkable block (README.md.tmpl not_checkable), NOT_CHECKABLE: it stays release-wide, so the
    README holds it exactly when release.yaml's model is not public (its version `unreleased`, and not `published`);
    under D5 every published unit's model is public, so a unit whose model in the cut (the resolver's order) is not
    public, while the README says nothing of it, is wrong.  It states nothing of one unit."""
    readme = cut.lines("README.md", mark=False)
    at = [n for n, line in enumerate(readme) if NOT_CHECKABLE in line]
    for n in at:
        cut.mark("README.md", n, n + 1)

    def public(sem):
        return sem["version"] != "unreleased" or sem.get("published", False)
    if bool(at) == public(cut.yaml("release.yaml", mark=False)["semantics"]):
        raise Wrong("the README %s the not_checkable block, and release.yaml's model is %spublic"
                    % ("holds" if at else "lacks", "" if at else "not "))
    p, h = unit.split("/")
    for rel in ("projects/%s/%s/harness.yaml" % (p, h), "projects/%s/project.yaml" % p):
        if os.path.isfile(cut.path(rel)) and cut.blocks(rel):
            if not at and not public(cut.yaml(rel, mark=False)["semantics"]):
                raise Wrong("%s names a model that is not public, and the README says nothing of it" % rel)
            break
    return None


def documents(cut, unit):
    """(k) docs/checking.md, docs/semantics.md and docs/trust.md as the cut holds them (plan t11), each read whole.  A
    document that holds a sentence of ONE_MODEL_CLAIMS states release.yaml's model for every unit.  So does a document
    with no block (a paragraph, or one list item) that names `harness.yaml`, `project.yaml` and `release.yaml`, the
    three files a unit's model may come from: it names release.yaml's model alone, as each of them does today.  Else
    the documents state the rule, and each unit's model is the one the rule gives in the cut (the resolver's order).
    For a moved unit docs/checking.md must also say how a user checks it: a block that names the fuzz target's page
    ("page" or "README.md"), its "Check it" section or its `docker run` command, and the checker."""
    for rel in DOCUMENTS:
        text = "\n".join(cut.lines(rel))
        for sentence, pattern in ONE_MODEL_CLAIMS:
            m = pattern.search(text)
            if m:
                return cut.release_claim("%s:%d says \"%s\"" % (rel, line_of(text, m.start()), sentence))
        if not any(all(f in b for f in ("harness.yaml", "project.yaml", "release.yaml")) for b in md_blocks(text)):
            return cut.release_claim("%s has no paragraph that names harness.yaml, project.yaml and release.yaml"
                                     % rel)
    if unit in MOVED and not any(("page" in b or "README.md" in b) and ("Check it" in b or "docker run" in b)
                                 and "checker" in b for b in md_blocks("\n".join(cut.lines("docs/checking.md")))):
        raise Wrong("docs/checking.md does not say how to check a unit at its own model: no paragraph names the fuzz "
                    "target's page, its command and its checker")
    return cut.resolved(unit, "the rule of %s" % ", ".join(DOCUMENTS))


def harnesses_tsv(cut, unit):
    """(l) The unit's row of index/harnesses.tsv (D1; generate.index_files): its last two columns, `model` (the model
    commit, 40 hex) and `checker`, for every unit, the default ones too."""
    rel = "index/harnesses.tsv"
    lines = cut.lines(rel, mark=False)
    cut.mark(rel, 0, 1)
    header = lines[0].split("\t") if lines else []
    if header[-2:] != ["model", "checker"]:
        raise Wrong("%s's header ends %s, not model, checker (D1)" % (rel, ", ".join(header[-2:])))
    p, h = unit.split("/")
    for n, line in enumerate(lines[1:], 1):
        cells = line.split("\t")
        if cells[:2] == [p, h]:
            cut.mark(rel, n, n + 1)
            return Claim(cells[-2], cells[-1], None, "%s:%d" % (rel, n + 1))
    return None


# key, what the surface is, the row's reading, which units it must state a model for, and the fields it states
Surface = collections.namedtuple("Surface", "key what read covers states")
SURFACES = (
    Surface("a", "the harness page's \"Check it\"", check_it, with_builds, FIELDS),
    Surface("b", "the README's Versions table", versions, every, FIELDS),
    Surface("c", "the README's \"What is proved\" sentence", what_is_proved, with_proof, FIELDS),
    Surface("d", "the README's \"What you have to trust\"", trust, every, FIELDS),
    Surface("e", "the README's \"Check a proof\" image", check_a_proof, the_example, ("checker",)),
    Surface("f", "index/PROOFS.md", proofs_md, with_proof, FIELDS),
    Surface("g", "python3 -m oft.unitmodel --json on the cut", resolver_json, every, FIELDS),
    Surface("h", "the cut's harness.yaml and project.yaml", cut_files, every, FIELDS),
    Surface("i", "the cut's release.yaml", release_yaml, at_the_default, FIELDS),
    Surface("j", "the README's not_checkable block", not_checkable, no_unit, ()),
    Surface("k", "docs/checking.md, docs/semantics.md and docs/trust.md", documents, every, FIELDS),
    Surface("l", "index/harnesses.tsv's columns model and checker", harnesses_tsv, every, ("commit", "checker")),
)


def mismatch(surface, cut, unit):
    """Why what surface states for unit is not the unit's model, or None when it is (or when it states nothing for a
    unit it does not cover)."""
    try:
        covers = surface.covers(cut, unit)
        got = surface.read(cut, unit)
    except Wrong as e:
        return str(e)
    if got is None or all(getattr(got, f) is None for f in surface.states):
        return "states nothing for it" if covers else None
    w = want(unit)
    bad = ["%s %s, and the unit's is %s" % (f, getattr(got, f), getattr(w, f)) for f in surface.states
           if (covers or getattr(got, f) is not None) and getattr(got, f) != getattr(w, f)]
    return "states " + "; ".join(bad) + (" (%s)" % got.said if got.said else "") if bad else None


def names_moved(rel, line):
    """The moved unit, or the moved project, that the line rel holds names: by its folder, or by `<p>/<h>` in the line,
    or as the first two columns of a table row, or the moved project as `<p>`."""
    for unit in MOVED:
        p, h = unit.split("/")
        if rel.startswith("projects/%s/%s/" % (p, h)) or unit in line or line.split("\t")[:2] == [p, h]:
            return unit
    p = helpers.MIXED_PROJECT
    return p if rel.startswith("projects/%s/" % p) or "`%s`" % p in line else None


# What the scan looks for: M's commit and digest, and the default's, as the shortest form a template writes (a commit
# by its first 8 hex digits, as generate writes lps_commit8; a digest whole)
NEEDLES = (("M's model commit", helpers.MIXED_MODEL_COMMIT[:8], False),
           ("M's checker", helpers.MIXED_MODEL_CHECKER.rsplit(":", 1)[1], False),
           ("the default model commit", DEFAULT.commit[:8], True),
           ("the default checker", DEFAULT.checker.rsplit(":", 1)[1], True))


def scan(cut):
    """What is wrong in the cut's files after the rows have read them (cut.seen): a line that holds a needle and that no
    row reads; a line that holds the default's commit or digest, and not M's, and names a moved unit or project
    (names_moved), so that it gives the default for that unit; and each sentence of ONE_MODEL_CLAIMS."""
    out = []
    for dirpath, dirnames, filenames in os.walk(cut.root):
        dirnames[:] = sorted(d for d in dirnames if d not in (".git", "_build"))
        for name in sorted(filenames):
            rel = os.path.relpath(os.path.join(dirpath, name), cut.root).replace(os.sep, "/")
            with open(os.path.join(dirpath, name), encoding="utf-8", errors="replace") as f:
                text = f.read()
            for n, line in enumerate(text.splitlines(), 1):
                at_m = any(needle in line for _what, needle, default in NEEDLES if not default)
                for what, needle, default in NEEDLES:
                    if needle not in line:
                        continue
                    if (rel, n) not in cut.seen:
                        out.append("%s:%d holds %s, and no row of SURFACES reads that line" % (rel, n, what))
                    moved = names_moved(rel, line) if default and not at_m else None
                    if moved:
                        out.append("%s:%d gives %s for %s, which is at M" % (rel, n, what, moved))
            for sentence, pattern in ONE_MODEL_CLAIMS:
                for m in pattern.finditer(text):
                    out.append("%s:%d says \"%s\", and this release has more than one model"
                               % (rel, line_of(text, m.start()), sentence))
    return out


class PublishedClaims(unittest.TestCase):
    """L1: the cut of helpers.mixed_models_tree() with delta (UNPROVED_PROJECT) and this checkout's docs/ added states
    each unit's own model on each surface of SURFACES, and states no model on a line that no row reads."""

    @classmethod
    def setUpClass(cls):
        cls.cut, cls.broken, cls.refused, cls._wrong = None, None, None, None
        stack = contextlib.ExitStack()
        cls.addClassCleanup(stack.close)
        try:
            t = stack.enter_context(helpers.mixed_models_tree())
            # delta names M in its project.yaml, as alpha does, and its one fuzz target has no proof
            helpers._port_project(t, UNPROVED_PROJECT, [UNPROVED_UNIT.split("/")[1]],
                                  blocks=helpers.mixed_model_blocks(t.yaml("release.yaml")))
            helpers.recount(t)
            assert t.generate() == 0, t.last_output
            if not os.path.isdir(t.path("docs")):
                shutil.copytree(DOCS, t.path("docs"))
            buf = io.StringIO()
            rc = release_tree.run(t.root, out=buf)
        except Exception as e:   # each test fails with this, rather than the class with an error
            cls.broken = "%s: %s" % (type(e).__name__, e)
            return
        if rc != 0:
            cls.refused = "exit %d:\n%s" % (rc, "\n".join(buf.getvalue().splitlines()[-12:]))
        cls.cut = Cut(t.root)

    def the_cut(self):
        """The cut; the test fails, naming why, when the fixture does not build or the cut refuses it."""
        if self.broken:
            self.fail("the mixed-model fixture (helpers.mixed_models_tree) does not build: %s" % self.broken)
        if self.refused:
            self.fail("oft release-tree refuses the mixed-model tree: %s"
                      % self.refused)
        return self.cut

    def wrong(self):
        """Each row's mismatch, in the order of SURFACES and then of the units, once for the class."""
        cls = type(self)
        if cls._wrong is None:
            cut = self.the_cut()
            cls._wrong = ["(%s) %s, %s: %s" % (s.key, s.what, unit, why) for s in SURFACES for unit in cut.units()
                          for why in [mismatch(s, cut, unit)] if why]
        return cls._wrong

    def test_the_cut_takes_the_mixed_model_tree(self):
        """R1: oft release-tree cuts a tree in which a project and a harness name a model other than release.yaml's."""
        self.assertTrue(os.path.isfile(self.the_cut().path("release.yaml")))

    def test_each_surface_states_each_unit_s_model(self):
        """R1: each row of SURFACES, for each unit of the cut, states the unit's model commit, checker and source."""
        wrong = self.wrong()
        if wrong:
            self.fail("%d surface reading(s) wrong; the first: %s\nall:\n%s" % (len(wrong), wrong[0], "\n".join(wrong)))

    def test_a_moved_unit_with_no_proof_is_read_with_the_parts_it_has(self):
        """delta/one is at M with no proof in the cut, and its page's command checks its statements alone; row (a)
        reads that page as stating M, so the cut holds the case and the row does not pass it by."""
        cut = self.the_cut()
        self.assertIn(UNPROVED_UNIT, cut.units())
        self.assertFalse(cut.proved(UNPROVED_UNIT))
        self.assertTrue(cut.proved(helpers.MIXED_PROJECT_UNITS[0]))
        rel = "projects/%s/README.md" % UNPROVED_UNIT
        self.assertIn(["./oft", "check", UNPROVED_UNIT, "--parts", "statements"],
                      [words[-5:] for words in commands(cut.section(rel, "Check it"))])
        self.assertIsNone(mismatch(next(s for s in SURFACES if s.key == "a"), cut, UNPROVED_UNIT))

    def test_every_line_that_states_a_model_is_one_a_row_reads(self):
        """R1: every line of the cut that holds M's commit or digest, or the default's, is one a row of SURFACES reads;
        none gives the default for a moved unit; and no file says that the release has one model."""
        cut = self.the_cut()
        self.wrong()
        found = scan(cut)
        if found:
            self.fail("%d line(s) wrong; the first: %s\nall:\n%s" % (len(found), found[0], "\n".join(found)))


if __name__ == "__main__":
    unittest.main()
