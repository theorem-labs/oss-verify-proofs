"""The model and the checker each unit is checked at: its harness's own, its project's own, or release.yaml's (OSSV-769,
OSSV-775).

Any project may name its own model commit and checker in projects/<p>/project.yaml, and any one harness its own in
projects/<p>/<h>/harness.yaml, in the form OSSV-292's spec v33 (part 7) fixes: a `semantics` block of release.yaml's
form and `images: {checker: ...}`, both or neither (in a harness.yaml, its last two top-level entries: lint rule
model-field).  A harness's blocks replace its project's for that harness alone, and a project's replace release.yaml's
`semantics` and `images.checker` for every other unit of the project; the runner stays release.yaml's.  A release
keeps the two blocks of each file that it publishes while their model commit is public, so it states the own model of
each such unit (OSSV-798).  `ossv-gate publish` still refuses a source in which a file names another model or checker,
with the finding tools/oft/model.py's not_the_default words.

This module is the reader of the two blocks that resolves a unit's model, for every tool of tools/oft, for the stream
tools that run it and for tools/publish: keys.py (the image a build part is keyed with, and whether the unit is at
another model, at_another_model, which decides what of theories/ it is keyed with), unitpaths.py (whether the unit is at
another model, for a build's view, and strip_model's text of each sibling harness.yaml that may name a model,
unitpaths.filtered, which a view holds in place of that file and keys.py digests for it), facts.py (the fingerprint's
`semantics <version>` line, by own), revisions.py, check.py, generate.py, lint (model-field, model-import, model and
pins), model.py (named_models, each project.yaml and harness.yaml that names its own model, as a UnitModel, for lint's
model and pins; own_files, the same of a tree on disk, for images.yml and the project-models action),
tools/oft/ci/check-units.sh, tools/oft/ci/model-projects.py (whether a change moves a project's or a harness's blocks,
by blocks and texts_at; pr.yml's reach step and release-check.yml's lps_pin step run it), the build cluster's tools,
dev/stream/lane/tools/ship-farm.sh (each unit's checker, from the checked commit's line), the enrollment, and,
in tools/publish, plan.py (each unit's model commit, checker and the file that names them, UNIT_MODELS), overlay.py
(each unit's and each project.yaml's model commit that is not release.yaml's, KEPT_OFT), verify (a published unit's
model commit on public main and in the new public commit, for the release notes, model_commits) and dry-run (whether
public main's resolver gives a unit the checker the plan names, Checks.own_checker), through Python or through the
command line below.  None of them parses the blocks itself to resolve a unit's model, but the workflows' inline PyYAML
in .github/workflows/*.yml, which tools/oft/tests/test_workflow_verdicts.py holds to this module's answer.  Four tools
load the blocks on their own and resolve no unit's model with them.  dev/stream/bin/ossv-gate publish must judge a
source of any age, whose own resolver may be older than this one (argparse exits 2 on a flag it does not know, which
would stop a publish or, read as no finding, let one through), and it imports nothing of tools/oft; so it reads every
project.yaml and harness.yaml of the source itself and words its finding as tools/oft/model.py's not_the_default
does, and a test holds the two texts equal (dev/stream/bin/test_ossv_gate_publish_child.py, PublishModels).  For a
project whose project.yaml names a model commit that is not public (overlay.kept), tools/publish/overlay.py writes
public main's two blocks (none when it has none) into the new project.yaml in place of its own, by their spans in the
text (project_yaml_blocks), and tools/publish/verify holds the published file's blocks to those (check_kept_units).
tools/enroll/facts.py carries MERGED's two blocks (the merged facts') unchanged into each project.yaml and harness.yaml
it writes (OWN_MODEL; in a harness.yaml, as its last two entries), and resolves each unit's model with this module's
resolve (unit_model), not on its own.

A harness.yaml is parsed only when its text holds `semantics` or `images` (may_name); one that holds neither names
neither block and is never parsed (main's 2197 harness.yaml files parse in nine seconds, and keys.py and --all read
every unit's).  lint's model-field refuses a file whose parsed keys hold either block unless its text holds that key as
a plain line at column 0, so this misses no block that lint passes.

A project.yaml's own images block, and a harness.yaml's alike, may also hold images.checker_build, the record of the
checker's build from Theorem's fork of Rocq, in release.yaml's form (OSSV-135), when the checker is such a build.  This
module gives no record: a unit's checker is its digest alone, which keys it.  The record's readers read it from the
block's data themselves, as the readers of release.yaml's record read that file's, and read a harness.yaml's as a
project.yaml's: lint's rule model-field holds it to the file's own model and holds the file to release.yaml's record
(a record exactly when release.yaml holds one, and one record for one checker image), oft revisions rests the unit's
statements on its fork (revisions.own_record), tools/oft/ci/model-projects.py counts a change of it as a move of the
checker, and the lps_pin job's project-models action holds a moved checker to its packages and its rocq labels.

It is a file of the checker (keys.checker digests it), not a part of model.py: keys.py, unitpaths.py and check.py
import it, and a check never opens a file keys.NOT_THE_CHECKER names (test_keys.Checker), which model.py is, since only
lint's release rules `model` and `pins`, tools/publish's plan.py and overlay.py, and the workflows read it
(model.named_models and model.own_files, which list the files that name their own model, and model.not_the_default,
the words of R2's refusal, are there for that reason).  So it imports nothing of oft but layout, which is the checker
too, and PyYAML: the stream tools' tests copy __init__.py, layout.py and this file into the trees they stage (the N6
driver's pod cases add unitpaths.py and the files it imports), and import this module and the files of tools/oft it
imports.  pr.yml runs the N6 driver's farm suite for a change of this file, __init__.py or layout.py, and the stream
tools check for a change of any file of tools/oft (the reach step's `oft`).

resolve fails closed: a project.yaml or a harness.yaml that names one block and not the other, or a block that is not a
mapping, is a UnitModelError naming that file, never another file's model, so a unit that tried to name its own model
is never checked at another one without a word; and a project.yaml it refuses is refused for every harness of that
project, whatever the harness names.  own answers from the one file alone and never reads release.yaml, so its refusal
is always that file's own.

Each field the command line prints is one value, read whole: a checker is one image by digest (IMAGE) and a model
commit is 40 lower-case hex (COMMIT), in release.yaml and in a project.yaml alike, and anything else is a
UnitModelError naming the file, never a value read in part.  A unit whose name holds a space or a line break is
refused too.  Its readers split each line at spaces and line breaks, so a field holding a line break printed a second
line, for another unit: a project's images.checker of `<image> own\\n<another unit> <commit> <image>` gave that unit a
checker no key holds.

A unit's model (R6) is model(): exactly OSSV-292's semantic-environment `model`, {name, version, repository,
commit}.  `published` stays in .semantics, where it is given.  The checker is apart from the model: it is check data,
which the key holds (keys.py), not what a statement means.

    python3 -m oft.unitmodel [--root DIR | --repo DIR --commit REV] [--json] (--all | UNIT...)

prints one line per unit, in the order given (--all: every fuzz target folder of the tree, or of the commit, sorted):
`<unit> <semantics.commit> <checker> own|default`, space separated, and nothing else on stdout (own: its harness or its
project names the model); with --json, one JSON object per line instead, {"unit", "model", "checker", "own", "where",
"from"}: where the file whose blocks are in force, release.yaml, projects/<p>/project.yaml or
projects/<p>/<h>/harness.yaml, and from that file as a word, release, project or harness (UnitModel.source, OSSV-798).
A reader of an older resolver's --json, which has no "from", reads it from "where"; with no "where" either, it reads
projects/<p>/project.yaml for an own line.  It exits 1 with a message on stderr that names the file for a harness.yaml,
a project.yaml or a release.yaml it cannot answer for, or for a unit that is no fuzz target folder or whose name holds a
space or a line break; 3 when git cannot read the repository at the commit (a reading that failed, never the tree's
answer); and 2 on a usage error."""
import argparse
import collections
import json
import os
import re
import signal
import subprocess
import sys

import yaml

from . import layout

# The files of theories/ that compile at every model a project or a harness may name.  A unit at another model
# (at_another_model) builds these alone of theories/, in its own view and its own checker, and its build part's key and
# view hold them and theories/dune (the theory's stanza, which they need to build) and no other file of theories/
# (check.statement_targets, unitpaths.theories_drop).  theories/ClassifierShapes.v is the classifier statements'
# shapes, which zlib's Statements.v require, so a zlib unit at its own model builds it too (OSSV-775).
# theories/Premises.v is not one: it differs at c0dd863a (the first model a project names, curl's) and is checked at
# release.yaml's model only, by the controls, lps_pin and every unit at that model, which builds and keys all of
# theories/; a unit at another model that needs the premise witnesses keeps its own copy in its proof library (OSSV-769
# plan, "The statement core at another model").
CORE_AT_EVERY_MODEL = ("theories/Shapes.v", "theories/Images.v", "theories/Driver.v", "theories/ClassifierShapes.v")
# OSSV-292's semantic-environment `model`: a unit's model is these fields of the semantics block in force (R6)
MODEL_FIELDS = ("name", "version", "repository", "commit")
# The checker images.yml builds and pushes, by digest: the only checker a project or a harness may name (lint rule
# model-field)
CHECKER_PATTERN = re.compile(r"ghcr\.io/theorem-labs/oss-fuzz-theorems-checker@sha256:[0-9a-f]{64}")
# A checker image, release.yaml's or a project's, as a build part's key holds it (keys.keys, its `image` component): an
# image name of letters, digits and `._/:-`, `@sha256:` and 64 lower-case hex, with no other character, space or line
# break.  _blocks refuses a checker of any other form; the stream's check of record holds a job's image to the digest
# of one of this form (its IMAGE_PIN).
IMAGE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._/:-]*@sha256:[0-9a-f]{64}")
IMAGE_FORM = "<name>@sha256:<64 lower-case hex>, with no space or line break"
# A model commit, as the schemas' `commit` is: 40 lower-case hex
COMMIT = re.compile(r"[0-9a-f]{40}")
# How a project or a harness names its own model, as each refusal of a project.yaml or a harness.yaml says it
FORM = ("`semantics` (%s, and published if it is, in release.yaml's form) and `images: {checker: "
        "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:<64 hex>}`, both or neither; when the checker is a "
        "build of Theorem's fork of Rocq, images holds `checker_build` too, the record of that build, in a "
        "project.yaml or a harness.yaml alike"
        % ", ".join(MODEL_FIELDS))
# The two blocks by which a project or a harness names its own model and checker, in the order a harness.yaml holds
# them as its last entries
BLOCKS = ("semantics", "images")
# Why a unit that is no fuzz target folder (no harness.yaml, or a folder layout.NOT_A_HARNESS names) has no model
_NO_UNIT = "no such fuzz target folder, so %s is no unit"


class UnitModelError(ValueError):
    """A release.yaml, project.yaml or harness.yaml the resolver cannot answer for: where names the file, why says what
    is wrong."""

    def __init__(self, where, why):
        super().__init__("%s: %s" % (where, why))
        self.where, self.why = where, why


class GitReadError(UnitModelError):
    """git could not read what the resolver asked of it at a commit (git failed, or an object the commit's tree lists
    cannot be read): a reading that failed, never an answer of the tree, which the command line says with exit 3."""


class UnitModel(collections.namedtuple("UnitModel", "semantics checker own where")):
    """semantics: the semantics block in force, {name, version, repository, commit} and published when it is given;
    checker: the checker image in force; own: True when the unit's harness.yaml or its project's project.yaml names
    both blocks; where: the file whose blocks are in force, by its path in the repository, "release.yaml",
    "projects/<p>/project.yaml" or "projects/<p>/<h>/harness.yaml" (never the commit it was read at).  source is where
    as a word (OSSV-798)."""
    __slots__ = ()

    @property
    def commit(self):
        """The model commit the unit is checked at."""
        return self.semantics["commit"]

    @property
    def source(self):
        """The file whose blocks are in force, as --json's "from" gives it: "harness" for a harness.yaml, "project" for
        a project.yaml, "release" for release.yaml.  It is read from where, so it is no field of the tuple."""
        if self.where == "release.yaml":
            return "release"
        return "harness" if self.where.rpartition("/")[2] == "harness.yaml" else "project"

    def model(self):
        """OSSV-292's semantic-environment `model` of the unit: exactly MODEL_FIELDS (R6)."""
        return {k: self.semantics[k] for k in MODEL_FIELDS}


def _blocks(data, where, owner=None):
    """(semantics, checker) that data, a release.yaml's mapping or the project.yaml's or harness.yaml's of owner
    ("project" or "harness"), names: a copy of its semantics block with MODEL_FIELDS and published, and its
    images.checker.  UnitModelError naming where when a block is not a mapping, a field of MODEL_FIELDS or the
    checker is not text, semantics.commit is not one commit (COMMIT) or the checker is not one image by digest
    (IMAGE): each value is read whole, never in part."""
    def refuse(why):
        raise UnitModelError(where, why + (": a %s names its own model with %s" % (owner, FORM) if owner else ""))

    sem, images = data.get("semantics"), data.get("images")
    for block, value in (("semantics", sem), ("images", images)):
        if not isinstance(value, dict):
            refuse("%s is %s, not a mapping" % (block, "%.60r" % (value,) if block in data else "missing"))
    for key in MODEL_FIELDS:
        if not isinstance(sem.get(key), str) or not sem[key]:
            refuse("semantics names no %s" % key)
    if not COMMIT.fullmatch(sem["commit"]):
        refuse("semantics.commit is not one commit (40 lower-case hex): %.60r" % sem["commit"])
    if not isinstance(images.get("checker"), str) or not images["checker"]:
        refuse("images names no checker")
    if not IMAGE.fullmatch(images["checker"]):
        refuse("images.checker is not one image by digest (%s): %.200r" % (IMAGE_FORM, images["checker"]))
    return {k: sem[k] for k in MODEL_FIELDS + ("published",) if k in sem}, images["checker"]


def _release(release, where):
    """(semantics, checker) release.yaml's data names; UnitModelError naming where when it names none."""
    if not isinstance(release, dict):
        raise UnitModelError(where, "missing" if release is None else "not a mapping")
    return _blocks(release, where, None)


def own(data, *, where, harness=False):
    """The UnitModel a project's own project.yaml names, or with harness a harness's own harness.yaml, data its parsed
    data or blocks' answer (None: no such file, or none read): its own model and checker (own=True, its where where)
    when it names both blocks, None when it names neither, so that its units keep release.yaml's, or the harness its
    project's.  One block without the other, a block that is not a mapping, or data that is no mapping, is a
    UnitModelError naming where: fail closed, never another file's model for a unit that tried to name its own.  It
    never reads release.yaml.  where is the UnitModel's as given: a caller that reads at a commit names the commit in
    its errors itself (_resolve_at)."""
    if data is None:
        return None
    if not isinstance(data, dict):
        raise UnitModelError(where, "not a mapping")
    owner, keeps = ("harness", "its project's") if harness else ("project", "release.yaml's")
    named = [k for k in BLOCKS if k in data]
    if len(named) == 2:
        return UnitModel(*_blocks(data, where, owner), True, where)
    if named:
        raise UnitModelError(where, "names %s and no %s: a %s names its own model with %s, and keeps %s with neither"
                             % (named[0], "images" if named == ["semantics"] else "semantics", owner, FORM, keeps))
    return None


def resolve(release, project=None, harness=None, *, where=None, harness_where=None):
    """The UnitModel of a unit: release is release.yaml's parsed data; project its project's parsed project.yaml data
    or blocks' answer, or None (no project.yaml); harness its own parsed harness.yaml data or blocks' answer, or None
    (none read, as for one whose text holds neither block's name, or for a project's answer).  The harness's two
    blocks give its own (own=True, where its harness.yaml); with neither, the project's two give the project's own
    (own=True, where its project.yaml); with neither again, release.yaml's (own=False, where "release.yaml").  Each
    file is read by own.

    One block without the other, a block that is not a mapping, or a file that is no mapping, is a UnitModelError
    naming that file: where, default projects/<project>/project.yaml by the file's own `project`, or harness_where,
    default projects/<project>/<harness>/harness.yaml by the file's own `project` and `harness`.  Fail closed, never
    another file's model for a unit that tried to name its own; and the project.yaml is judged first, so one the
    resolver refuses is refused whatever the harness names.  release is read only when neither file names a model.
    The UnitModel's where is where or harness_where as given: a caller that reads at a commit names the commit in its
    errors itself (_resolve_at)."""
    if where is None:
        name = project.get("project") if isinstance(project, dict) else None
        where = "projects/%s/project.yaml" % name if isinstance(name, str) else "project.yaml"
    mine = own(project, where=where)
    if harness_where is None:
        names = [harness.get(k) if isinstance(harness, dict) else None for k in ("project", "harness")]
        harness_where = ("projects/%s/%s/harness.yaml" % tuple(names) if all(isinstance(n, str) for n in names)
                         else "harness.yaml")
    return (own(harness, where=harness_where, harness=True) or mine
            or UnitModel(*_release(release, "release.yaml"), False, "release.yaml"))


def _resolve_at(commit, release, project, harness, where, harness_where=None):
    """resolve's answer for the files of a commit, which it gives their paths (where, harness_where): its refusal
    names the file "<path> at <commit>", and the UnitModel's where is the path alone."""
    try:
        return resolve(release, project, harness, where=where, harness_where=harness_where)
    except UnitModelError as e:
        raise UnitModelError("%s at %s" % (e.where, commit), e.why) from None


def at_another_model(m, release):
    """Whether a unit whose UnitModel is m is at another model than release.yaml's, release (resolve of release.yaml's
    data): its model (model()) or its checker is not release's.  What a unit is at is its model with the checker that
    checks it, as lint's model-import reads what a file is at, since a checker is built from one model: a project that
    names release.yaml's model and checker is not at another model, and one that names release.yaml's model with
    another checker is.  A unit at another model builds, keys and views of theories/ only CORE_AT_EVERY_MODEL's files
    and theories/dune."""
    return (m.model(), m.checker) != (release.model(), release.checker)


# yaml.safe_load's loader with libyaml's parser, as yamlio's: the same data, six times faster over the 436 project.yaml
# files of main's fuzz targets (0.7 s and not 4.4 s).  A PyYAML built without libyaml (a build machine's system
# python3, which tools/enroll/carry runs this with) has no CSafeLoader and takes the pure-Python SafeLoader, which
# gives the same data.
_LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)


def _parse(text, where):
    """text, a YAML file's, as yaml.safe_load reads it (_LOADER); UnitModelError naming where when it is no YAML."""
    try:
        return yaml.load(text, Loader=_LOADER)
    except yaml.YAMLError as e:
        raise UnitModelError(where, "not YAML (%s)" % " ".join(str(e).split())) from None


def may_name(data):
    """Whether a harness.yaml's bytes or text may name a block: they hold `semantics` or `images` (OSSV-775 plan, D4).
    The resolver parses only such a file (blocks), and unitpaths filters only such a sibling; one that holds neither
    names neither block."""
    if isinstance(data, str):
        return "semantics" in data or "images" in data
    return b"semantics" in data or b"images" in data


def blocks(text, where, *, harness=False):
    """{block: its value} of each of BLOCKS that a project.yaml's text names, or with harness a harness.yaml's, read as
    the resolver reads the file (_parse): {} for no text (no such file), for an empty document, for a file that names
    neither, and for a harness.yaml whose text holds neither name (may_name), which is not parsed.  UnitModelError
    naming where when the text is no YAML, or no YAML mapping.  own takes the answer as it takes the file's data, and
    tools/oft/ci/model-projects.py compares it with a base's."""
    if text is None or harness and not may_name(text):
        return {}
    data = _parse(text, where)
    if data is None:
        return {}
    if not isinstance(data, dict):
        raise UnitModelError(where, "not a mapping")
    return {k: data[k] for k in BLOCKS if k in data}


# The line breaks YAML reads that str.split("\n") does not see: a text with one is not cut (strip_model), since its
# lines would not be the lines yaml.compose numbers
_OTHER_BREAK = re.compile("\r(?!\n)|[\x85\u2028\u2029]")


def strip_model(text, where="harness.yaml"):
    """text, a harness.yaml's, less its two blocks and the comment and blank lines directly above the first of them
    (OSSV-775 plan, D6): what keys.py digests for a sibling that names a model, and each view holds for it, so that no
    unit's key reads another unit's model (R3 of OSSV-775).  A text that names neither block as a top-level key, in
    its lines or in its data, is returned as it is, and is not parsed when it holds neither word.

    The cut is one run of whole lines, found from the line of each top-level key (yaml.compose with _LOADER): from the
    first block's key line, with the blank and comment lines directly above it, to the last line of the last block,
    the last line before the next top-level key (or the end of the text) that is neither blank nor a comment.  A text
    whose blocks cannot be cut so is a UnitModelError naming where, never a text that still holds a part of a block or
    lost a part of another entry (fail closed): no YAML, a top-level mapping in flow style, a top-level merge key
    (`<<`, whose entries have no key line of their own, so a block it gives is not cut), a block of the file's data
    that no top-level key line names, a line break other than \\n and \\r\\n, another top-level entry between the two
    blocks, a block key that does not begin its line, or a cut text whose data is not the whole text's less the two
    blocks (an anchor of a block that another entry names, or a block scalar whose kept trailing lines the cut
    took)."""
    if "semantics" not in text and "images" not in text:
        return text
    try:
        root = yaml.compose(text, Loader=_LOADER)
    except yaml.YAMLError as e:
        raise UnitModelError(where, "not YAML (%s)" % " ".join(str(e).split())) from None
    if not isinstance(root, yaml.MappingNode):
        return text
    keys = [key for key, _ in root.value]
    at = [i for i, key in enumerate(keys) if isinstance(key, yaml.ScalarNode) and key.value in BLOCKS]
    # the data the resolver reads (blocks), where a merge key's entries are top-level keys and the merge key is none
    whole = _parse(text, where)
    data_blocks = {k for k in BLOCKS if k in whole}
    if not at and not data_blocks:
        return text

    def refuse(why):
        raise UnitModelError(where, "its semantics and images cannot be cut as whole lines: " + why)

    unnamed = sorted(data_blocks - {keys[i].value for i in at})
    if unnamed:
        refuse("no top-level key line of the file names %s, which a merge key (`<<`) puts among its data's top-level "
               "keys" % " and ".join(unnamed))
    if any(key.tag == "tag:yaml.org,2002:merge" for key in keys):
        refuse("the file has a top-level merge key (`<<`), whose entries have no key line of their own")
    lines = text.split("\n")

    def begins_line(key):
        return not lines[key.start_mark.line][:key.start_mark.column].strip()

    def loose(n):
        return not lines[n].strip() or lines[n].lstrip().startswith("#")

    if root.flow_style:
        refuse("the file's top-level mapping is in flow style")
    if _OTHER_BREAK.search(text):
        refuse("the file holds a line break other than \\n and \\r\\n")
    if at != list(range(at[0], at[-1] + 1)):
        refuse("another top-level entry is between them")
    after = keys[at[-1] + 1] if at[-1] + 1 < len(keys) else None
    if not all(begins_line(keys[i]) for i in at) or (after is not None and not begins_line(after)):
        refuse("a top-level key at them does not begin its line")
    start = keys[at[0]].start_mark.line
    low = keys[at[0] - 1].start_mark.line + 1 if at[0] else 0
    while start > low and loose(start - 1):
        start -= 1
    end = after.start_mark.line - 1 if after is not None else len(lines) - 1
    while end > keys[at[-1]].start_mark.line and loose(end):
        end -= 1
    chunks = [line + "\n" for line in lines[:-1]] + lines[-1:]
    out = "".join(chunks[:start] + chunks[end + 1:])
    try:
        cut = yaml.load(out, Loader=_LOADER)
    except yaml.YAMLError as e:
        refuse("the text without them is no YAML (%s)" % " ".join(str(e).split()))
    if (cut if cut is not None else {}) != {k: v for k, v in whole.items() if k not in BLOCKS}:
        refuse("the text without them does not hold the file's other entries as they were")
    return out


def _project_yaml(project):
    """The project.yaml of project."""
    return "projects/%s/project.yaml" % project


def _harness_unit(rel):
    """"<project>/<harness>" when rel is the harness.yaml of a fuzz target folder, projects/<p>/<h>/harness.yaml with
    <h> none of layout.NOT_A_HARNESS, else None."""
    parts = rel.split("/")
    if (len(parts) == 4 and parts[0] == "projects" and parts[3] == "harness.yaml"
            and parts[2] not in layout.NOT_A_HARNESS):
        return "%s/%s" % (parts[1], parts[2])
    return None


def _harness_yaml(unit):
    """The harness.yaml of unit's statement folder (layout.statement_dir)."""
    return layout.statement_dir(*layout.split_unit(unit)) + "/harness.yaml"


def _in_tree(root, unit):
    """Whether unit is a fuzz target folder of the tree at root: its statement folder holds its harness.yaml."""
    rel = _harness_yaml(unit)
    return _harness_unit(rel) is not None and os.path.isfile(os.path.join(root, rel))


def _tree_units(root):
    """Every fuzz target folder of the tree at root (_in_tree), as "<project>/<harness>", sorted."""
    pdir = os.path.join(root, "projects")
    out = []
    for p in os.listdir(pdir) if os.path.isdir(pdir) else []:
        if os.path.isdir(os.path.join(pdir, p)):
            out += [u for u in ("%s/%s" % (p, h) for h in os.listdir(os.path.join(pdir, p))) if _in_tree(root, u)]
    return sorted(out)


def _read(root, rel):
    """The text of the file rel of the tree at root, or None when the tree has none; UnitModelError naming rel when it
    cannot be read or is not UTF-8."""
    try:
        with open(os.path.join(root, rel), encoding="utf-8") as f:
            return f.read()
    except FileNotFoundError:
        return None
    except (OSError, UnicodeDecodeError) as e:
        raise UnitModelError(rel, "cannot be read (%s)" % e) from None


def texts_of_tree(root, paths):
    """{path: its text in the tree at root, or None where the tree has no file there} of each of paths, as texts_at
    reads them at a commit; UnitModelError naming the path of a file that cannot be read or is not UTF-8."""
    return {p: _read(root, p) for p in paths}


def _tree_release(root):
    """(release.yaml's parsed data of the tree at root, its own UnitModel); UnitModelError naming it when it is missing
    or names no model and checker."""
    text = _read(root, "release.yaml")
    release = None if text is None else _parse(text, "release.yaml")
    return release, UnitModel(*_release(release, "release.yaml"), False, "release.yaml")


def for_tree(root, projects=None, *, with_release=False):
    """{project: UnitModel} of the tree at root, from root/release.yaml and each root/projects/<p>/project.yaml (a
    missing one: release.yaml's), for projects (default: every folder of root/projects/): each project's own answer,
    which a unit of it has unless its harness.yaml names a model (units_of_tree); with with_release, (release.yaml's
    own UnitModel, that answer).  UnitModelError naming the file for a release.yaml that is missing or names no model
    and checker, and as resolve says."""
    release, mine = _tree_release(root)
    if projects is None:
        pdir = os.path.join(root, "projects")
        projects = sorted(p for p in os.listdir(pdir) if os.path.isdir(os.path.join(pdir, p))) \
            if os.path.isdir(pdir) else []
    out = {}
    for p in projects:
        rel = _project_yaml(p)
        out[p] = resolve(release, blocks(_read(root, rel), rel), where=rel)
    return (mine, out) if with_release else out


def units_of_tree(root, units=None, *, with_release=False):
    """{unit: UnitModel} of each of units ("<project>/<harness>"; default every fuzz target folder of the tree at root,
    sorted), from root/release.yaml, each unit's project.yaml (a missing one: release.yaml's) and its harness.yaml,
    which is parsed only when its text holds `semantics` or `images` (blocks; one that holds neither names neither
    block); with with_release, (release.yaml's own UnitModel, that answer).  UnitModelError naming the harness.yaml for
    a unit that is no fuzz target folder, naming release.yaml for one that is missing or names no model and checker,
    and as resolve says."""
    units = _tree_units(root) if units is None else list(dict.fromkeys(units))
    harnesses = {}
    for unit in units:
        rel = _harness_yaml(unit)
        text = _read(root, rel) if _harness_unit(rel) is not None else None
        if text is None:
            raise UnitModelError(rel, _NO_UNIT % unit)
        harnesses[unit] = text if may_name(text) else None
    release, mine = _tree_release(root)
    projects, out = {}, {}
    for unit in units:
        p, rel = layout.split_unit(unit)[0], _harness_yaml(unit)
        if p not in projects:
            projects[p] = blocks(_read(root, _project_yaml(p)), _project_yaml(p))
        out[unit] = resolve(release, projects[p], blocks(harnesses[unit], rel, harness=True), where=_project_yaml(p),
                            harness_where=rel)
    return (mine, out) if with_release else out


def unit_models_of_tree(root, units):
    """(release.yaml's own UnitModel, {unit: its UnitModel}) of the tree at root, for each of units: a unit whose
    harness.yaml the tree holds (_in_tree) has units_of_tree's answer, its harness.yaml's own model and checker when it
    names them, else its project.yaml's, else release.yaml's; any other takes its project's answer (for_tree), as
    unit_models_at_commit gives them at a commit.  ValueError (layout.split_unit) for a name that is no
    <project>/<harness> pair; UnitModelError as units_of_tree and for_tree say."""
    units = list(dict.fromkeys(units))
    here = {u for u in units if _in_tree(root, u)}
    listed, unlisted = [u for u in units if u in here], [u for u in units if u not in here]
    release, models = units_of_tree(root, listed, with_release=True)
    if unlisted:
        projects = for_tree(root, sorted({layout.split_unit(u)[0] for u in unlisted}))
        models.update((u, projects[layout.split_unit(u)[0]]) for u in unlisted)
    return release, models


def _git(repo, args, stdin=None):
    """The standard output, as bytes, of `git -C repo args` with stdin as its input; GitReadError, with git's
    message, when it fails."""
    done = subprocess.run(["git", "-C", repo, *args], input=stdin, capture_output=True)
    if done.returncode != 0:
        raise GitReadError("git %s" % " ".join(args), done.stderr.decode("utf-8", "replace").strip()
                           or "exit %d" % done.returncode)
    return done.stdout


def texts_at(repo, commit, paths):
    """{path: its text at commit of the git repository repo, None where the commit's tree has no file there, or the
    UnitModelError that stops its read} of each of paths, read by one `git ls-tree --full-tree` (what the tree holds
    at each path) and one `git cat-file --batch` (the files it lists), whatever their number.  The tree is read
    first: cat-file answers `missing` for an object it cannot read (deleted, unreadable or corrupt) as for one that
    does not exist, so a file the tree lists and git cannot read is a GitReadError, never a file the commit lacks.  An
    entry that is no file (a tree, a gitlink) and a file that is not UTF-8 are refused, and a git that fails is a
    GitReadError for each path it leaves unread; each refusal names "<path> at <commit>".  --full-tree: repo may be a
    directory inside the checkout, and paths are from the commit's root."""
    where = {p: "%s at %s" % (p, commit) for p in paths}
    try:
        listed = _git(repo, ["ls-tree", "--full-tree", "-z", commit, "--", *paths])
    except GitReadError as e:
        why = "git ls-tree cannot list the tree of %s (%s)" % (commit, e.why)
        return {p: GitReadError(where[p], why) for p in paths}
    out, oids = dict.fromkeys(paths), {}
    for entry in listed.split(b"\0")[:-1]:
        meta, name = entry.split(b"\t", 1)
        _, kind, oid = meta.decode().split(" ")
        path = os.fsdecode(name)
        if path not in out:
            continue
        if kind == "blob":
            oids[path] = oid
        else:
            out[path] = UnitModelError(where[path], "a %s at %s, not a file" % (kind, commit))
    want = list(dict.fromkeys(oids.values()))
    unread = "in the commit's tree, but git cannot read its object (deleted, unreadable or corrupt)"
    got, blobs, at = b"", {}, 0
    if want:
        try:
            got = _git(repo, ["cat-file", "--batch"], "".join(o + "\n" for o in want).encode())
        except GitReadError as e:
            unread = "in the commit's tree, but git cat-file --batch cannot read it (%s)" % e.why
    for oid in want:
        end = got.find(b"\n", at)
        header = got[at:end].decode("utf-8", "replace").split(" ") if end >= 0 else []
        if header == [oid, "missing"]:
            at = end + 1
            continue
        if len(header) != 3 or header[:2] != [oid, "blob"] or not header[2].isdigit():
            break
        size = int(header[2])
        blobs[oid], at = got[end + 1:end + 1 + size], end + 1 + size + 1
    for path, oid in oids.items():
        if oid not in blobs:
            out[path] = GitReadError(where[path], unread)
            continue
        try:
            out[path] = blobs[oid].decode("utf-8")
        except UnicodeDecodeError as e:
            out[path] = UnitModelError(where[path], "not UTF-8 (%s)" % e)
    return out


def text_in(texts, path):
    """path's text in texts, a texts_at or texts_of_tree answer, or None where the tree has no such file; texts_at's
    refusal of it raised."""
    if isinstance(texts[path], UnitModelError):
        raise texts[path]
    return texts[path]


def _commit_release(texts, commit):
    """(release.yaml's parsed data in texts, texts_at's answer at commit, its own UnitModel); UnitModelError naming it
    "release.yaml at <commit>" when it is missing or names no model and checker."""
    where = "release.yaml at %s" % commit
    text = text_in(texts, "release.yaml")
    if text is None:
        raise UnitModelError(where, "missing: no such file, or no such commit")
    release = _parse(text, where)
    return release, UnitModel(*_release(release, where), False, "release.yaml")


def at_commit(repo, commit, projects, *, with_release=False):
    """{project: UnitModel} of each of projects at commit of the git repository repo, from release.yaml and each
    projects/<p>/project.yaml there (a missing project.yaml: release.yaml's), all read by texts_at in two gits whatever
    their number: each project's own answer, as for_tree gives it for the commit's checkout; with with_release,
    (release.yaml's own UnitModel, that answer).  A project.yaml the commit's tree lists and git cannot read is
    refused, never read as one that names no model.  UnitModelError as for_tree and texts_at say, each file named
    "<path> at <commit>"; GitReadError for what git cannot read."""
    projects = list(dict.fromkeys(projects))
    texts = texts_at(repo, commit, ["release.yaml"] + [_project_yaml(p) for p in projects])
    release, mine = _commit_release(texts, commit)
    out = {}
    for p in projects:
        rel = _project_yaml(p)
        out[p] = _resolve_at(commit, release, blocks(text_in(texts, rel), "%s at %s" % (rel, commit)), None, rel)
    return (mine, out) if with_release else out


def units_at_commit(repo, commit, units=None, *, with_release=False):
    """{unit: UnitModel} of each of units ("<project>/<harness>"; default every fuzz target folder of the commit,
    sorted, as _commit_units lists them under projects/ in one more git) at commit of the git repository repo, as
    units_of_tree gives them for the commit's checkout: release.yaml, the units' projects' project.yaml and the units'
    harness.yaml, all read by texts_at in two gits, whatever their number; a harness.yaml is parsed only when its text
    holds `semantics` or `images`; with with_release, (release.yaml's own UnitModel, that answer).  UnitModelError for a
    unit that is no fuzz target folder at commit, and as units_of_tree says, each file named "<path> at <commit>";
    GitReadError for what git cannot read: the commit, or a file its tree lists, a harness.yaml as much as a
    project.yaml."""
    units = _commit_units(repo, commit, ["projects/"]) if units is None else list(dict.fromkeys(units))
    for unit in units:
        if _harness_unit(_harness_yaml(unit)) is None:
            raise UnitModelError("%s at %s" % (_harness_yaml(unit), commit), _NO_UNIT % unit)
    projects = list(dict.fromkeys(layout.split_unit(u)[0] for u in units))
    texts = texts_at(repo, commit, ["release.yaml"] + [_project_yaml(p) for p in projects]
                     + [_harness_yaml(u) for u in units])
    for unit in units:
        if text_in(texts, _harness_yaml(unit)) is None:
            raise UnitModelError("%s at %s" % (_harness_yaml(unit), commit), _NO_UNIT % unit)
    release, mine = _commit_release(texts, commit)
    data = {p: blocks(text_in(texts, _project_yaml(p)), "%s at %s" % (_project_yaml(p), commit)) for p in projects}
    out = {}
    for unit in units:
        p, rel = layout.split_unit(unit)[0], _harness_yaml(unit)
        harness = blocks(texts[rel], "%s at %s" % (rel, commit), harness=True)
        out[unit] = _resolve_at(commit, release, data[p], harness, _project_yaml(p), rel)
    return (mine, out) if with_release else out


def _commit_units(repo, commit, paths):
    """The fuzz target folders whose harness.yaml `git ls-tree -r` lists under paths at commit, sorted: one git.
    --full-tree: repo may be a directory inside the checkout, and paths are from the commit's root."""
    out = _git(repo, ["ls-tree", "-r", "--full-tree", "--name-only", "-z", commit, "--", *paths])
    out = out.decode("utf-8", "replace")
    return sorted({u for u in (_harness_unit(rel) for rel in out.split("\0") if rel) if u})


def unit_models_at_commit(repo, commit, units):
    """(release.yaml's own UnitModel, {unit: its UnitModel}) at commit of the git repository repo, for each of units:
    its harness.yaml's own model and checker when it names them, else its project.yaml's, else release.yaml's.  One git
    ls-tree (_commit_units) says which units' harness.yaml the commit's tree lists, and units_at_commit reads
    release.yaml, their projects' project.yaml and their harness.yaml in two more, whatever their number.  A unit whose
    harness.yaml the commit's tree does not list takes its project's answer (at_commit, two more): a harness a change
    enrols, keyed on a base that has it not, and a name that is no unit.  ValueError (layout.split_unit) for a name
    that is no <project>/<harness> pair; GitReadError for what git cannot read at commit, the commit's tree or a
    harness.yaml it lists whose object is gone, never a unit at its project's model; and UnitModelError, naming the
    file "<path> at <commit>", for a harness.yaml, a project.yaml or a release.yaml the resolver refuses: a unit whose
    harness or project names one block alone has no model, never another file's."""
    units = list(dict.fromkeys(units))
    paths = [_harness_yaml(u) for u in units]
    # an empty pathspec would list the whole tree
    here = set(_commit_units(repo, commit, paths)) if paths else set()
    listed, unlisted = [u for u in units if u in here], [u for u in units if u not in here]
    release, models = units_at_commit(repo, commit, listed, with_release=True)
    if unlisted:
        projects = at_commit(repo, commit, sorted({layout.split_unit(u)[0] for u in unlisted}))
        models.update((u, projects[layout.split_unit(u)[0]]) for u in unlisted)
    return release, models


def main(argv=None):
    a = argparse.ArgumentParser(prog="python3 -m oft.unitmodel", description=__doc__.split("\n\n")[0])
    a.add_argument("--root", help="the repository root whose working tree is read (default: .)")
    a.add_argument("--repo", help="a git repository, read at --commit instead of a working tree")
    a.add_argument("--commit", metavar="REV", help="with --repo: the commit read")
    a.add_argument("--json", action="store_true", help="one JSON object per unit instead of a line")
    a.add_argument("--all", action="store_true", help="every fuzz target folder, sorted")
    a.add_argument("units", nargs="*", metavar="UNIT", help="<project>/<harness>")
    args = a.parse_args(argv)
    if args.root is not None and args.repo is not None:
        a.error("--root reads a working tree and --repo a commit: give one of them")
    if (args.repo is None) != (args.commit is None):
        a.error("--repo and --commit go together")
    if args.all == bool(args.units):
        a.error("give --all or units, one of the two")
    for unit in args.units:
        try:
            layout.split_unit(unit)
        except ValueError as e:
            a.error(str(e))
    root = "." if args.root is None else args.root
    try:
        if args.commit is None:
            units = _tree_units(root) if args.all else args.units
        else:
            units = _commit_units(args.repo, args.commit, ["projects/"]) if args.all else args.units
        # a unit's name is one field of its line: a name with a space or a line break in it would print another line
        spaced = [u for u in units if re.search(r"\s", u)]
        if spaced:
            print("oft.unitmodel: %r%s: the fuzz target folder's name holds a space or a line break, so it is no unit"
                  % (_harness_yaml(spaced[0]), "" if args.commit is None else " at %s" % args.commit), file=sys.stderr)
            return 1
        if args.commit is None:
            models = units_of_tree(root, units)
        else:
            models = units_at_commit(args.repo, args.commit, units)
    except GitReadError as e:
        print("oft.unitmodel: git cannot read %s at %s: %s" % (args.repo or root, args.commit, e), file=sys.stderr)
        return 3
    except UnitModelError as e:
        print("oft.unitmodel: %s" % e, file=sys.stderr)
        return 1
    lines = []
    for unit in units:
        m = models[unit]
        lines.append(json.dumps({"unit": unit, "model": m.model(), "checker": m.checker, "own": m.own,
                                 "where": m.where, "from": m.source})
                     if args.json else "%s %s %s %s" % (unit, m.commit, m.checker, "own" if m.own else "default"))
    print("".join(line + "\n" for line in lines), end="")
    return 0


if __name__ == "__main__":
    # a reader that stops early (`| head`) ends this as it ends any other filter, not with a traceback
    signal.signal(signal.SIGPIPE, signal.SIG_DFL)
    sys.exit(main())
