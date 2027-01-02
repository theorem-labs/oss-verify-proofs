"""The actions that the Rocq rules (buck2/rules/rocq and buck2/toolchains/rocq) declare over a small case of each rule,
as their analysis declares them: no run takes an input under a folder at the top of its input root over which the
build service's sandbox mounts its own, so that the action would not find it (agent-infra
build-service/cmd/actionns/root.go: mountActionDev, mountActionProc, mountActionTmp), and no file that a rule writes
depends on Buck2's isolation dir.

The rules' implementations run here in Python, against stand-ins of the parts of Buck2's analysis API that they call,
each of which fails on an argument that it does not model. A .bzl file reads as Python but for a dict's keys(), values()
and items(), which are lists in Starlark, and which the reader makes lists."""
import ast
import collections
import contextlib
import functools
import json
import pathlib
import posixpath
import re
import types
import typing
import unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RULES = [ROOT / "buck2" / "rules" / "rocq" / f for f in ("defs.bzl", "check.bzl", "unit.bzl")] + [
    ROOT / "buck2" / "toolchains" / "rocq" / "defs.bzl"]
# The sandbox's mounts at the top of an action's root.
MOUNTS = ("dev", "proc", "tmp")
# What an output's path holds in place of the isolation dir, until a path is rendered under one.
ISO = "{iso}"
CHECKER = "ghcr.io/theorem-labs/oss-fuzz-theorems-checker@sha256:dbe610615b7e22cf20e45ac04c0740b05ce9d1ad4211006abf546f845fc3f12f"
OTHER_CHECKER = ("ghcr.io/theorem-labs/oss-fuzz-theorems-checker@"
                 "sha256:7e7fbd7eab21f717ea5d76ea90757e75ea2230a856e739394cab4bfeb13e155a")
# Each file of a diamond across two theories by (theory, path), and its direct imports in import order: Top reaches
# Base by three routes and lists Left twice, which rocq dep never does, so that the rule's node lists each once.
DIAMOND = {
    ("Low", "Base"): [],
    ("Low", "Left"): [("Low", "Base")],
    ("High", "Right"): [("Low", "Base")],
    ("High", "Top"): [("Low", "Left"), ("High", "Right"), ("Low", "Base"), ("Low", "Left")],
}


class Failure(Exception):
    pass


def fail(*msg):
    raise Failure(" ".join(str(m) for m in msg))


class Artifact:
    """A source file at path from the root, or an output, whose path holds ISO. has_content_based_path: as its
    declaration gave it."""

    def __init__(self, path, short_path, is_source):
        self.path, self.short_path, self.is_source = path, short_path, is_source
        self.basename = posixpath.basename(short_path)
        self.has_content_based_path = None

    def as_output(self):
        return Output(self)

    def project(self, sub):
        return Artifact(self.path + "/" + sub, self.short_path + "/" + sub, self.is_source)

    def rendered(self, iso):
        return self.path.replace(ISO, iso)


class Output:
    def __init__(self, artifact):
        self.artifact = artifact


def source(package, rel):
    """The source file rel of package, as Buck2 gives it: its short_path is its path in the package."""
    return Artifact((package + "/" if package else "") + rel, rel, True)


def flat(values):
    out = []
    for v in values:
        out += flat(v) if isinstance(v, (list, tuple)) else [v]
    return out


class CmdArgs:
    def __init__(self, *args, hidden=(), format=None, relative_to=None, delimiter=None, parent=0):
        self.items, self.hidden = [], flat([hidden])
        self.format, self.relative_to, self.delimiter, self.parent = format, relative_to, delimiter, parent
        self.add(*args)

    def add(self, *args):
        """A tuple among args, or in a list of them, is refused as Buck2 refuses it."""
        lists = list(args)
        while lists:
            value = lists.pop()
            if isinstance(value, tuple):
                raise TypeError("Expected `CmdArgsInput`, but got a tuple: %r" % (value,))
            if isinstance(value, list):
                lists += value
        self.items += flat(args)
        return self

    def strings(self, iso, base=None, parent=0):
        """The arguments as an action gets them under the isolation dir iso; base and parent come from an enclosing
        command line's relative_to and parent, which hold for the artifacts inside it."""
        if self.relative_to:
            anchor, up = self.relative_to
            base = rendered_path(anchor, iso)
            for _ in range(up):
                base = posixpath.dirname(base)
        parent = self.parent or parent
        out = []
        for item in self.items:
            out += rendered_strings(item, iso, base, parent)
        if self.format:
            out = [self.format.replace("{}", s) for s in out]
        if self.delimiter is not None:
            out = [self.delimiter.join(out)]
        return out


def rendered_path(item, iso):
    return (item.artifact if isinstance(item, Output) else item).rendered(iso)


def rendered_strings(item, iso, base, parent):
    if isinstance(item, CmdArgs):
        return item.strings(iso, base, parent)
    if isinstance(item, Projection):
        return [s for node in item.tset.nodes() for s in rendered_strings(item.function(node), iso, base, parent)]
    if isinstance(item, (Artifact, Output)):
        path = rendered_path(item, iso)
        for _ in range(parent):
            path = posixpath.dirname(path)
        return [posixpath.relpath(path, base) if base else path]
    if isinstance(item, (list, tuple)):
        return [s for v in item for s in rendered_strings(v, iso, base, parent)]
    if isinstance(item, (str, int)) and not isinstance(item, bool):
        return [str(item)]
    raise TypeError("an argument of no modelled kind: %r" % (item,))


def inputs(value):
    """Each artifact that value hands an action as an input."""
    if isinstance(value, Artifact):
        yield value
    elif isinstance(value, CmdArgs):
        for v in value.items + value.hidden:
            yield from inputs(v)
    elif isinstance(value, Projection):
        for node in value.tset.nodes():
            yield from inputs(value.function(node))
    elif isinstance(value, dict):
        for v in value.values():
            yield from inputs(v)
    elif isinstance(value, (list, tuple)):
        for v in value:
            yield from inputs(v)


def projections(value):
    """(transitive set, projection's name) of each projection that value hands an action."""
    if isinstance(value, Projection):
        yield value.tset, value.name
    elif isinstance(value, CmdArgs):
        for v in value.items + value.hidden:
            yield from projections(v)
    elif isinstance(value, (list, tuple)):
        for v in value:
            yield from projections(v)


def rendered_json(value, iso):
    if isinstance(value, dict):
        return {k: rendered_json(v, iso) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [rendered_json(v, iso) for v in value]
    if isinstance(value, CmdArgs):
        return value.strings(iso)
    if isinstance(value, Artifact):
        return value.rendered(iso)
    return value


class TsetDefinition:
    def __init__(self, args_projections):
        self.args_projections = args_projections


class Tset:
    def __init__(self, definition, value, children):
        self.definition, self.value, self.children = definition, value, list(children)

    def nodes(self):
        if self.value is not None:
            yield self.value
        for child in self.children:
            yield from child.nodes()

    def project_as_args(self, name):
        return Projection(self, self.definition.args_projections[name], name)


class Projection:
    def __init__(self, tset, function, name):
        self.tset, self.function, self.name = tset, function, name


class ProviderType:
    def __init__(self, fields=None):
        self.fields = fields

    def __call__(self, **kw):
        value = types.SimpleNamespace(**kw)
        value._provider = self
        return value


class DefaultInfoType(ProviderType):
    """DefaultInfo, whose default_outputs holds its default_output where one is given."""

    def __call__(self, default_output=None, default_outputs=(), **kw):
        return super().__call__(default_outputs=[default_output] if default_output else list(default_outputs), **kw)


class Dep:
    def __init__(self, label, providers):
        self.label = label
        self.providers = {p._provider: p for p in providers}

    def __getitem__(self, provider):
        return self.providers[provider]


class DynamicCall:
    def __init__(self, impl, kwargs):
        self.impl, self.kwargs = impl, kwargs


class DynamicValue:
    def __init__(self, providers):
        self.providers = {p._provider: p for p in providers}


class Label:
    def __init__(self, cell, package, name):
        self.cell, self.package, self.name = cell, package, name

    def raw_target(self):
        return str(self)

    def __str__(self):
        return "%s//%s:%s" % (self.cell, self.package, self.name)


class Anything:
    def __getattr__(self, name):
        return lambda *a, **kw: None


class Run:
    def __init__(self, label, category, identifier, cmd, env, error_handler=None):
        self.label, self.category, self.identifier, self.cmd, self.env = label, category, identifier, cmd, env
        self.error_handler = error_handler

    def name(self):
        return "%s (%s %s)" % (self.label, self.category, self.identifier or "")

    def inputs(self):
        return list(inputs(self.cmd)) + list(inputs(self.env))


class Write:
    def __init__(self, label, artifact, content):
        self.label, self.artifact, self.content = label, artifact, content

    def text(self, iso):
        if isinstance(self.content, str):
            return self.content
        if isinstance(self.content, JsonContent):
            return json.dumps(rendered_json(self.content.value, iso), sort_keys=True)
        return "\n".join(CmdArgs(self.content).strings(iso))


class JsonContent:
    def __init__(self, value):
        self.value = value


class ArtifactValue:
    def __init__(self, value):
        self.value = value

    def read_json(self):
        return self.value


class Actions:
    """ctx.actions of one target, which records its runs, writes and copies in analysis."""

    def __init__(self, analysis, label):
        self.analysis, self.label = analysis, label

    def output(self, out):
        if isinstance(out, Output):
            return out.artifact
        if isinstance(out, Artifact):
            return out
        folder = self.label.cell + ("/" + self.label.package if self.label.package else "")
        return Artifact("buck-out/%s/art/%s/__%s__/%s" % (ISO, folder, self.label.name, out), out, False)

    def declare_output(self, name, dir=False, has_content_based_path=None):
        artifact = self.output(name)
        artifact.has_content_based_path = has_content_based_path
        return artifact

    def write(self, out, content, allow_args=False, is_executable=False, has_content_based_path=None):
        artifact = self.output(out)
        self.analysis.writes.append(Write(self.label, artifact, content))
        return (artifact, []) if allow_args else artifact

    def write_json(self, out, value, with_inputs=False):
        artifact = self.output(out)
        self.analysis.writes.append(Write(self.label, artifact, JsonContent(value)))
        return CmdArgs(artifact, hidden=list(inputs(value))) if with_inputs else artifact

    def copy_file(self, dst, src, has_content_based_path=None):
        artifact = self.output(dst)
        self.analysis.copies[artifact.path] = src
        return artifact

    def copied_dir(self, out, srcs, has_content_based_path=None):
        return self.output(out)

    def cas_artifact(self, out, digest, use_case, expires_after_timestamp=None, is_executable=False):
        return self.output(out)

    def run(self, cmd, category, identifier=None, env=None, timeout_seconds=None, exec_group=None, error_handler=None):
        self.analysis.runs.append(Run(self.label, category, identifier, cmd, env or {}, error_handler))

    def tset(self, definition, value=None, children=()):
        return Tset(definition, value, children)

    def dynamic_output_new(self, call):
        kw = dict(call.kwargs)
        kw["deps_json"] = ArtifactValue(self.analysis.deps_json[kw["deps_json"].path])
        return DynamicValue(call.impl(actions=self, **kw))


class Listed(ast.NodeTransformer):
    """A dict's keys(), values() and items() as the lists that Starlark gives."""

    def visit_Call(self, node):
        self.generic_visit(node)
        if (isinstance(node.func, ast.Attribute) and node.func.attr in ("keys", "values", "items") and not node.args
                and not node.keywords):
            return ast.Call(func=ast.Name("list", ast.Load()), args=[node], keywords=[])
        return node


DEFAULT_INFO = DefaultInfoType()
BUILTINS = {
    "ActionErrorCtx": object, "ActionSubError": object, "AnalysisActions": object, "AnalysisContext": object, "Artifact": Artifact, "ArtifactValue": object,
    "ConfigurationInfo": ProviderType(), "ConstraintValueInfo": ProviderType(), "DefaultExecGroup": object(),
    "DefaultInfo": DEFAULT_INFO, "ExecGroup": object, "ExecutionPlatformInfo": ProviderType(),
    "ExecutionPlatformRegistrationInfo": ProviderType(), "OutputArtifact": Output,
    "Provider": object, "ResolvedDynamicValue": object, "attrs": Anything(), "cmd_args": CmdArgs,
    "dynamic_actions": lambda impl, attrs: (lambda **kw: DynamicCall(impl, kw)), "dynattrs": Anything(),
    "exec_group": object, "export_file": lambda **kw: None, "fail": fail, "filegroup": lambda **kw: None,
    "glob": lambda include, exclude=(): [], "native": Anything(),
    "provider": ProviderType, "provider_field": lambda kind, default=None: default,
    "record": lambda **fields: (lambda **kw: types.SimpleNamespace(**kw)),
    "rule": lambda impl, attrs=None, exec_groups=None: impl, "struct": types.SimpleNamespace,
    "transitive_set": lambda args_projections: TsetDefinition(args_projections), "typing": typing,
}


@functools.lru_cache(maxsize=None)
def compiled(path, text):
    return compile(ast.fix_missing_locations(Listed().visit(ast.parse(text, path))), path, "exec")


class Bzl:
    """Each .bzl or build file of the rules of the tree at root, read once, as the globals of its module."""

    def __init__(self, root=ROOT):
        self.modules, self.cells = {}, {"root": root, "toolchains": root / "buck2" / "toolchains"}

    def module(self, path):
        path = pathlib.Path(path).resolve()
        if path not in self.modules:
            env = dict(BUILTINS)
            env["load"] = lambda spec, *names, **aliases: self.bind(env, path, spec, names, aliases)
            exec(compiled(str(path), path.read_text()), env)
            self.modules[path] = env
        return self.modules[path]

    def bind(self, env, path, spec, names, aliases):
        where, _, name = spec.partition(":")
        if where:
            cell, _, package = where.lstrip("@").partition("//")
            loaded = self.module(self.cells[cell] / package / name)
        else:
            loaded = self.module(path.parent / name)
        for n in names:
            env[n] = loaded[n]
        for alias, n in aliases.items():
            env[alias] = loaded[n]


class Analysis:
    """The small cases' analysis: each rule's implementation over targets whose sources lie under the sandbox's mounts,
    beside a theory of theories/."""

    def __init__(self):
        self.runs, self.writes, self.copies, self.deps_json, self.theories = [], [], {}, {}, []
        bzl = Bzl()
        self.defs = bzl.module(RULES[0])
        self.check = bzl.module(RULES[1])
        self.unit = bzl.module(RULES[2])
        self.toolchains = bzl.module(RULES[3])
        self.cases()

    def target(self, rules, impl, cell, package, name, /, **attrs):
        label = Label(cell, package, name)
        ctx = types.SimpleNamespace(label=label, actions=Actions(self, label), attrs=types.SimpleNamespace(**attrs))
        return Dep(label, rules[impl](ctx))

    def output(self, cell, package, name, out):
        return Actions(self, Label(cell, package, name)).output(out)

    def script(self, name):
        return source("buck2/rules/rocq", name)

    def toolchain(self, image, name, compile=None, interface=None):
        tree = self.target(self.toolchains, "_rocq_image_tree_impl", "toolchains", "rocq", name + "-tree", image=image)
        launcher = Dep(None, [DEFAULT_INFO(default_outputs=[self.output("root", "buck2/rules/rocq", "launch", "launch")])])
        stub = Dep(None, [DEFAULT_INFO(default_outputs=[compile])]) if compile else None
        return self.target(self.toolchains, "_rocq_toolchain_impl", "toolchains", "rocq", name, tree=tree,
                           launcher=launcher, compile=stub, interface=interface)

    def theory(self, package, name, logical, root, srcs, imports, loadpath, deps=(), toolchain=None, requires_only=None):
        dep = self.target(self.defs, "_rocq_dep_impl", "root", package, name + "-dep", deps=list(deps),
                          loadpath=loadpath, logical=logical, root=root, srcs=srcs, toolchain=toolchain,
                          _rocq_dep=self.script("rocq_dep.py"))
        self.deps_json[dep[self.defs["RocqDepInfo"]].deps_json.path] = imports
        theory = self.target(self.defs, "_rocq_theory_impl", "root", package, name, dep=dep, deps=list(deps),
                             flags=["-q"], loadpath=loadpath, logical=logical, memory={}, requires_only=requires_only,
                             root=root, srcs=srcs, toolchain=toolchain)
        self.theories.append((theory.label, srcs))
        return theory

    def cases(self):
        checker = self.toolchain(CHECKER, "checker")
        standin = self.output("root", "buck2/rules/rocq/tests", "standin", "standin")
        stub = self.toolchain(CHECKER, "stub", compile=standin)
        images = self.toolchains["IMAGES"]
        runner = self.toolchain(next(i for i in images if images[i]["role"] == "runner"), "runner")
        tools_dir = self.output("root", "", "checker_oft", "checker_oft")
        pydeps = self.target(self.defs, "_rocq_pydeps_impl", "root", "dev/py", "pydeps",
                             requirements=source("dev/py", "requirements.txt"), toolchain=checker,
                             _script=self.script("pydeps.py"))
        model = self.theory("", "model", "Model", "dev/model/theories", {
            "A.v": source("", "dev/model/theories/A.v"),
            "B.v": source("", "dev/model/theories/B.v"),
            "data/table.txt": source("", "dev/model/theories/data/table.txt"),
        }, {"A": {"imports": [], "extra": [["Model", "data/table.txt"]]}, "B": {"imports": [["Model", "A"]], "extra": []}},
            ["Stdlib"], toolchain=checker)
        self.uses = ("tmp/uses", "uses", "Uses", "tmp/uses", {"U.v": source("tmp/uses", "U.v")},
                     {"U": {"imports": [["Model", "B"]], "extra": [["Model", "data/table.txt"]]}}, ["Model", "Stdlib"],
                     [model])
        uses = self.theory(*self.uses, toolchain=checker)
        self.core = self.theory("", "core", "OSSVerify.Core", "theories", {"Shapes.v": source("", "theories/Shapes.v")},
                                {"Shapes": {"imports": [], "extra": []}}, ["Stdlib"], toolchain=checker)
        # DIAMOND, under a toolchain whose importer loads a .vo and under one whose importer loads an interface's copy.
        self.diamonds = {}
        stub_ifc = self.toolchain(CHECKER, "stub-ifc", compile=standin, interface=True)
        for kind, tc in (("vo", checker), ("ifc", stub_ifc)):
            theories = {}
            for logical, needs in (("Low", []), ("High", ["Low"])):
                package = "lab/%s/%s" % (kind, logical.lower())
                rels = [rel for theory, rel in DIAMOND if theory == logical]
                theories[logical] = self.theory(
                    package, logical.lower(), logical, package,
                    {rel + ".v": source(package, rel + ".v") for rel in rels},
                    {rel: {"imports": [list(i) for i in DIAMOND[(logical, rel)]], "extra": []} for rel in rels},
                    needs + ["Stdlib"], deps=[theories[n] for n in needs], toolchain=tc)
            self.diamonds[kind] = theories
        code = dict(tools=[], tools_dir=tools_dir, pydeps=pydeps, toolchain=checker, _script=self.script("statement_code.py"))
        self.target(self.defs, "_rocq_code_impl", "root", "", "model-code",
                    srcs={"A.v": source("", "dev/model/theories/A.v")}, **code)
        self.target(self.defs, "_rocq_code_impl", "root", "proc/p", "h-code", srcs={"h/P.v": source("proc/p", "h/P.v")},
                    **code)
        statements = self.target(self.defs, "_rocq_statement_code_impl", "root", "proc/p", "h-statements-code",
                                 src=source("proc/p", "h/Statements.v"), **code)
        self.target(self.defs, "_rocq_static_program_impl", "root", "dev/launch", "launch",
                    src=source("dev/launch", "launch.c"))
        archive = self.target(self.defs, "_ossv_archive_impl", "root", "proc/p", "bin", file="bin.tar.zst",
                              sha256="0" * 64, size=1, toolchain=runner, _script=self.script("unpack.py"))
        self.target(self.defs, "_rocq_elf_snapshot_impl", "root", "proc/p", "h-image-Plain", archive=archive,
                    elf="h/h.plain", module="Plain", args=[], segments=[1, 2], toolchain=checker)
        project = Dep(None, [self.check["ProjectFactsInfo"](
            srcs={"proc/p/project.yaml": source("proc/p", "project.yaml")}, stand_ins=["proc/p/h/c/input.bin"],
            units=["p/h"])])
        self.of_tree = dict(image=checker, pydeps=pydeps, stand_ins=["tmp/stand-in"], units=[], projects=[project], tools=[],
                            srcs={"dev/model/theories/A.v": source("", "dev/model/theories/A.v")}, tools_dir=tools_dir)
        facts = self.target(self.check, "_oft_unit_facts_impl", "root", "buck2/gen", "facts",
                            _driver=self.script("unit_facts.py"), **self.of_tree)
        self.target(self.check, "_retained_unit_facts_impl", "root", "public-held", "facts",
                    _script=self.script("retained_facts.py"), **self.of_tree)
        view = {"dev/model/theories/README": source("", "dev/model/theories/README"),
                "proc/p/h/Statements.v": statements[DEFAULT_INFO].default_outputs[0],
                "proc/p/h/c/expect.yaml": source("proc/p", "h/c/expect.yaml")}
        part = dict(unit="p/h", view_srcs=view, facts=facts, tools=[], tools_dir=tools_dir, binaries=[archive],
                    lemmas=False, proof_gib=None, _driver=self.script("unit_check.py"))
        build = dict(part, part="build", pydeps=pydeps, theories=[uses, self.core], rocqchk=True)
        for name, image in (("h-build", checker), ("h-build-stub", stub)):
            self.target(self.check, "_rocq_unit_check_impl", "root", "proc/p", name, image=image, **build)
        self.build = build
        self.build_gib = dict(build, image=checker, proof_gib=42)
        self.target(self.check, "_rocq_unit_check_impl", "root", "proc/p", "h-build-gib", **self.build_gib)
        self.counterexamples = dict(part, part="counterexamples", image=runner, pydeps=None, theories=[], rocqchk=False)
        self.target(self.check, "_rocq_unit_check_impl", "root", "proc/p", "h-counterexamples", **self.counterexamples)
        self.target(self.unit, "_tools_folder_impl", "root", "", "checker_oft", srcs=[source("", "tools/oft/check.py")])
        self.target(self.unit, "_written_impl", "root", "proc/p", "h-dune-project", out="dune-project",
                    content="(lang dune 3.0)\n")


def declared_categories():
    """The category of each run that the rules' files declare."""
    out = set()
    for path in RULES:
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "run":
                out |= {k.value.value for k in node.keywords if k.arg == "category" and isinstance(k.value, ast.Constant)}
    return out


def whole(folder, path):
    """path as the launcher reads a declared path of a file in folder: from folder, unless it is absolute."""
    return posixpath.normpath(posixpath.join(folder, path))


def link_pairs(links, folder):
    """[(view path, declared path made whole from folder)] of a links entry: an object, or a flat list of view path and
    declared path in turn."""
    items = list(links.items()) if isinstance(links, dict) else list(zip(links[0::2], links[1::2]))
    return [(view, whole(folder, declared)) for view, declared in items]


def walked(texts, view):
    """The links that the launcher lays from the view at the path view (texts: each written file's text by its path):
    the view's own, then those of each closure node that it reaches breadth-first from the view's closure, each node
    read once."""
    value = json.loads(texts[view])
    folder = posixpath.dirname(view)
    links = link_pairs(value["links"], folder)
    queue = collections.deque(whole(folder, p) for p in value.get("closure", []))
    read = set()
    while queue:
        path = queue.popleft()
        if path in read:
            continue
        read.add(path)
        node = json.loads(texts[path])
        if set(node) - {"closure", "links"}:
            fail(path, "has a key other than links and closure")
        folder = posixpath.dirname(path)
        links += link_pairs(node.get("links", []), folder)
        queue.extend(whole(folder, p) for p in node.get("closure", []))
    return links


def imported(file):
    """Each file of DIAMOND that file imports, directly or through another."""
    out, stack = set(), list(DIAMOND[file])
    while stack:
        f = stack.pop()
        if f not in out:
            out.add(f)
            stack.extend(DIAMOND[f])
    return out


class Inputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a = Analysis()

    def test_every_category_of_run_that_the_rules_declare_runs_in_a_case(self):
        self.assertEqual(sorted(declared_categories() - {r.category for r in self.a.runs}), [])

    def test_no_run_takes_an_input_under_a_folder_that_the_sandbox_mounts_over(self):
        for run in self.a.runs:
            with self.subTest(action=run.name()):
                self.assertEqual(sorted({i.path for i in run.inputs() if i.path.split("/", 1)[0] in MOUNTS}), [])

    def test_a_compile_links_its_source_under_a_mount_to_a_copy_of_it(self):
        view = {w.artifact.short_path: w for w in self.a.writes if str(w.label) == "root//:model"}["view/A.json"]
        links = json.loads(view.text("iso-a"))["links"]
        declared = links[links.index("src/Model/A.v") + 1]
        copy = posixpath.normpath(posixpath.join(posixpath.dirname(view.artifact.rendered("iso-a")), declared))
        copies = {a.replace(ISO, "iso-a"): src.path for a, src in self.a.copies.items()}
        self.assertEqual((copy, copies.get(copy)), (copy, "dev/model/theories/A.v"))

    def test_the_build_check_takes_its_g_as_an_argument_and_no_count_of_proofs(self):
        """G is part of the build check's key, an argument of its driver, and how many proofs run at once is not: the
        driver reads that from its cgroup at run time. A check of another part takes no G."""
        runs = {str(r.label): r for r in self.a.runs if r.category == "rocq_unit_check"}
        with_g, without = runs["root//proc/p:h-build-gib"], runs["root//proc/p:h-build"]
        argv, plain = with_g.cmd.strings("iso-a"), without.cmd.strings("iso-a")
        self.assertEqual(argv[argv.index("--proof-gib") + 1], "42")
        self.assertNotIn("--proof-gib", plain)
        self.assertEqual(len(argv), len(plain) + 2)
        self.assertEqual(sorted(with_g.env), sorted(without.env))
        with self.assertRaisesRegex(Failure, "takes no pydeps, theories, lemmas, rocqchk or proof_gib"):
            self.a.target(self.a.check, "_rocq_unit_check_impl", "root", "proc/p", "h-counterexamples-gib",
                          **dict(self.a.counterexamples, proof_gib=8))

    def test_a_theory_names_one_compile_of_each_file_that_its_rule_compiles(self):
        """What a build must hold of a theory is a count that its macro gives the rule (_compiles), as the rule's
        attributes are fixed before its analysis: given the sources of each theory of the cases, the one that no compile
        takes among them, the macro names as many compiles as the rule runs. A unit's check runs the one action that its
        rule names."""
        runs = collections.Counter((str(r.label), r.category) for r in self.a.runs)
        defs, named = self.a.defs, {}
        with mock.patch.dict(defs, _rocq_dep=lambda **kw: None,
                             _rocq_theory=lambda **kw: named.update({kw["name"]: kw["_must_hold"]})):
            for label, srcs in self.a.theories:
                defs["rocq_theory"](name=str(label), logical="", srcs=srcs, loadpath=[], toolchain="", root="")
        self.assertEqual(named, {str(label): "rocq_compile:%d" % runs[str(label), "rocq_compile"]
                                 for label, _ in self.a.theories})
        self.assertEqual({n for (_, category), n in runs.items() if category == "rocq_unit_check"}, {1})

    def test_run_check_runs_one_check_and_refuses_a_rule_that_does_not_name_it(self):
        """run_check (buck2/rules/check.bzl) under a rule that holds no CHECK_ATTRS, or that names another count, fails
        and runs nothing, as CI would not miss its check; under one that holds them it runs the one check named."""
        run_check = Bzl().module(ROOT / "buck2" / "rules" / "check.bzl")["run_check"]
        for attrs, refused in (({}, True), ({"_must_hold": "check:2"}, True), ({"_must_hold": "check:1"}, False)):
            with self.subTest(attrs=attrs):
                analysis, label = types.SimpleNamespace(runs=[], writes=[], copies={}), Label("root", "p", "c")
                ctx = types.SimpleNamespace(label=label, actions=Actions(analysis, label),
                                            attrs=types.SimpleNamespace(**attrs))
                with self.assertRaisesRegex(Failure, "holds no CHECK_ATTRS") if refused else contextlib.nullcontext():
                    run_check(ctx, CmdArgs("true"))
                self.assertEqual([r.category for r in analysis.runs], [] if refused else ["check"])

    def test_a_build_check_with_lemmas_takes_no_g(self):
        """oft check checks the lemmas after the proofs one at a time and before them at more, so a G beside lemmas
        would make the record differ with the count that the driver reads at run time: analysis refuses it."""
        with self.assertRaisesRegex(Failure, "lemmas and proof_gib do not go together"):
            self.a.target(self.a.check, "_rocq_unit_check_impl", "root", "proc/p", "h-build-lemmas-gib",
                          **dict(self.a.build_gib, lemmas=True))

    def test_a_theory_of_another_image_is_refused(self):
        other = self.a.toolchain(OTHER_CHECKER, "other")
        for name, analyse in (
                ("a theory that requires one", lambda: self.a.theory(*self.a.uses, toolchain=other)),
                ("a unit check that takes one", lambda: self.a.target(
                    self.a.check, "_rocq_unit_check_impl", "root", "proc/p", "h-build-other", image=other,
                    **self.a.build))):
            with self.subTest(name), self.assertRaisesRegex(Failure, "is compiled in %s, not in %s"
                                                            % (re.escape(CHECKER), re.escape(OTHER_CHECKER))):
                analyse()

    def test_a_compile_reaches_its_transitive_load_set_through_closure_nodes(self):
        """For each file of DIAMOND: its view's closure is the node of each direct import, once, in import order, and
        its view holds no load pair; its own node, declared at a fixed path and not a content-based one, holds its load
        pair and the same nodes; its compile lists the load and node projections of each direct import's closure and
        no other set, so it takes the node of each file that it imports transitively and no other node; and the view's
        links with those of the nodes that the launcher walks give one target for each view path, whose load pairs are
        those of its transitive imports."""
        texts = {w.artifact.rendered("iso-a"): w.text("iso-a") for w in self.a.writes}
        compiles = self.runs("rocq_compile")
        info, value = self.a.defs["RocqTheoryInfo"], self.a.defs["RocqFilesValue"]
        for kind, theories in self.a.diamonds.items():
            label = {t: theories[t].label for t in theories}
            rocq = {(t, rel): f for t in theories for rel, f in theories[t][info].files.providers[value].files.items()}
            node = {f: self.a.output("root", label[f[0]].package, label[f[0]].name, "closure/%s.json" % f[1])
                    .rendered("iso-a") for f in DIAMOND}
            loaded = {f: rocq[f].loaded.rendered("iso-a") for f in DIAMOND}
            named = {id(rocq[f].closure): "%s.%s" % f for f in DIAMOND}
            if kind == "ifc":
                self.assertEqual([f for f in DIAMOND if loaded[f] == rocq[f].vo.rendered("iso-a")], [])
            for f in DIAMOND:
                theory, rel = f
                with self.subTest(toolchain=kind, file="%s.%s" % f):
                    self.assertEqual((rocq[f].node.rendered("iso-a"), rocq[f].node.has_content_based_path),
                                     (node[f], False))
                    direct = [node[i] for i in dict.fromkeys(DIAMOND[f])]
                    view = self.a.output("root", label[theory].package, label[theory].name, "view/%s.json" % rel)
                    view = view.rendered("iso-a")
                    written = json.loads(texts[view])
                    folder = posixpath.dirname(view)
                    self.assertEqual([whole(folder, p) for p in written.get("closure", [])], direct)
                    self.assertEqual([p for p, _ in link_pairs(written["links"], folder) if p.endswith(".vo")], [])
                    self.assertTrue(node[f] in texts, "no file is written at " + node[f])
                    own = json.loads(texts[node[f]])
                    folder = posixpath.dirname(node[f])
                    self.assertEqual(sorted(own), ["closure", "links"])
                    self.assertEqual(link_pairs(own["links"], folder), [("src/%s/%s.vo" % f, loaded[f])])
                    self.assertEqual([whole(folder, p) for p in own["closure"]], direct)
                    compile = compiles["%s/%s.v" % (label[theory].package, rel)]
                    self.assertEqual(sorted((named.get(id(t), "another set"), p) for t, p in projections(compile.cmd)),
                                     sorted(("%s.%s" % i, p) for i in DIAMOND[f] for p in ("load", "node")))
                    taken = {i.rendered("iso-a") for i in compile.inputs()}
                    self.assertEqual(sorted(taken & set(node.values())), sorted(node[i] for i in imported(f)))
                    targets = {}
                    for path, declared in walked(texts, view):
                        self.assertEqual(targets.setdefault(path, declared), declared, path)
                    self.assertEqual(sorted((p, d) for p, d in targets.items() if p.endswith(".vo")),
                                     sorted(("src/%s/%s.vo" % i, loaded[i]) for i in imported(f)))

    def test_a_source_under_no_mount_reaches_its_compile_as_it_is(self):
        (compile,) = [r for r in self.a.runs if str(r.label) == "root//:core" and r.category == "rocq_compile"]
        self.assertIn("theories/Shapes.v", {i.path for i in compile.inputs()})

    def test_each_written_file_is_the_same_under_another_isolation_dir(self):
        for write in self.a.writes:
            with self.subTest(write="%s %s" % (write.label, write.artifact.short_path)):
                self.assertEqual(write.text("iso-b"), write.text("iso-a"))

    def runs(self, category):
        return {r.identifier: r for r in self.a.runs if r.category == category}

    def test_the_facts_of_held_projects_take_no_file_of_a_project_from_the_head(self):
        """The head's files of no project hold the facts of its projects that have no build file, a held one's too."""
        info = self.a.check["ProjectFactsInfo"]
        held = Dep(None, [info(srcs={"projects/p/project.yaml": source("public-held/projects/p", "project.yaml")},
                               stand_ins=[], units=["p/h"])])
        head = Dep(None, [info(srcs={"projects/p/project.yaml": source("", "projects/p/project.yaml"),
                                     "release.yaml": source("", "release.yaml")}, stand_ins=["common/A.v"], units=[])])
        tree = {}
        with mock.patch.object(Actions, "copied_dir", lambda _, out, srcs, **kw: tree.update(srcs) or Artifact(out, out, False)):
            self.a.target(self.a.check, "_retained_unit_facts_impl", "root", "public-held", "facts-of-one",
                          _script=self.a.script("retained_facts.py"), **dict(self.a.of_tree, srcs={}, stand_ins=[],
                                                                             projects=[held, head]))
        self.assertEqual({path: f.path for path, f in tree.items() if path != "common/A.v"},
                         {"projects/p/project.yaml": "public-held/projects/p/project.yaml", "release.yaml": "release.yaml"})
        self.assertIn("common/A.v", tree)

    def test_the_launcher_checks_each_compiles_arguments_and_names_its_source_by_its_path_from_the_root(self):
        compiles = self.runs("rocq_compile")
        self.assertTrue(compiles)
        for path, compile in compiles.items():
            with self.subTest(file=path):
                argv = compile.cmd.strings("iso-a")
                options = argv[:argv.index("--")]
                self.assertEqual(options[options.index("--compile-args") + 1], path)


if __name__ == "__main__":
    unittest.main()
