"""The source files of the tree that each action on a Rocq pool takes, read from the rule files without a build
(SourceFlow, over rule_graph.RuleGraph). The pool runs an action in its input root, where the sandbox mounts its own
folder over each folder of SANDBOX_MOUNTS (buck2/rules/rocq/defs.bzl), such as dev/: a source file there reaches the
action as a copy in buck-out, through reachable() or another copy, or the action does not find it. So each value that a
target gives a source attribute that an action on a Rocq pool takes as it is must name no file under such a folder, and
a value that this reading cannot place fails."""
import ast
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from rule_graph import ROCQ_DEFS, RuleGraph, _Reader, _own, _parameters, rule_files  # noqa: E402

UNPLACED = object()


def _takes_source(node):
    """Whether node, an attribute's type, takes a source file: attrs.source(), alone or inside another type."""
    return any(isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == "source"
               and getattr(n.func.value, "id", None) == "attrs" for n in ast.walk(node))


def _stored(func, name):
    return any(isinstance(n, ast.Name) and n.id == name and isinstance(n.ctx, ast.Store) for n in _own(func))


def _callee(call):
    return getattr(call.func, "id", getattr(call.func, "attr", None))


def _listed(expr):
    """Whether expr is a list as it is written: a list, a tuple, a list comprehension or a glob."""
    return isinstance(expr, (ast.List, ast.Tuple, ast.ListComp)) or (
        isinstance(expr, ast.Call) and _callee(expr) == "glob")


def _parts(expr):
    """The values that expr, an attribute's value, gives one by one, or None where it is one value itself."""
    if isinstance(expr, (ast.List, ast.Tuple)):
        return expr.elts
    if isinstance(expr, ast.Dict):
        return expr.values
    if isinstance(expr, ast.IfExp):
        return [expr.body, expr.orelse]
    if isinstance(expr, ast.ListComp):
        return [expr.elt]
    if isinstance(expr, ast.DictComp):
        return [expr.value]
    if isinstance(expr, ast.BinOp) and (isinstance(expr.op, ast.BitOr) or _listed(expr.left) or _listed(expr.right)):
        return [expr.left, expr.right]
    if isinstance(expr, ast.Call) and expr.args and _callee(expr) in ("glob", "select"):
        return expr.args[:1]
    return None


class SourceFlow:
    """The source files of the tree that the action calls of a RuleGraph's rules take on a Rocq pool, a platform off
    SHARED_POOL_PLATFORMS, where the action runs in its input root and the sandbox mounts its own folder over each of
    SANDBOX_MOUNTS (buck2/rules/rocq/defs.bzl): a source file under one is not there.

    Each rule with a target that can land on a Rocq pool (declarations) is run from its implementation (_Reader): a
    value of one of its source attributes, those whose type holds attrs.source(), is a source file until reachable()
    or a copy (COPIES) takes it, and an action call whose inputs can hold it takes that attribute as it is. Each value
    that such a target gives the attribute, through the macros that pass it on, or its default where the target gives
    none, must then name no file under a folder of SANDBOX_MOUNTS from the target's package; a target's label stands
    for that target's output, which this reading does not follow. A value that this reading cannot place, a rule whose
    attributes it cannot list and an action call of the rule that its run does not reach fail."""

    def __init__(self, graph):
        self.graph = graph
        defs = graph.modules.get(ROCQ_DEFS)
        self.mounts = ast.literal_eval(defs.assigns["SANDBOX_MOUNTS"]) if defs else []
        self.callers, self.package_memo = {}, {}
        for module, call, func in graph.calls:
            meaning = graph.resolve(module, call.func.id, func)
            if meaning:
                key = id(meaning[2]) if meaning[0] == "def" else (meaning[1].path, meaning[2])
                self.callers.setdefault(key, []).append((module, call, func))
        self.plain, self.unread = self.read()

    def declarations(self, module, name):
        """(module, call, func) of each call that declares a target of the rule `name` of module that can land on a
        platform off SHARED_POOL_PLATFORMS, from the platform constraints that it asks for at least: a target that
        names none lands on `shared`, the first platform."""
        out = []
        for m, call, func in self.callers.get((module.path, name), []):
            given = {k.arg: k.value for k in call.keywords}
            asks = (self.graph.constraints(m, given["exec_compatible_with"], func)
                    if "exec_compatible_with" in given else set() if None in given else None)
            if asks is not None and any(label not in self.graph.listed and asks <= own
                                        for label, (own, _) in self.graph.platforms.items()):
                out.append((m, call, func))
        return out

    def source_attrs(self, module, expr):
        """{name: type} of each attribute of the attrs expression of a rule that takes a source file, or None where
        this reading cannot list them."""
        if isinstance(expr, ast.Dict):
            if not all(isinstance(k, ast.Constant) for k in expr.keys):
                return None
            return {k.value: v for k, v in zip(expr.keys, expr.values) if _takes_source(v)}
        if isinstance(expr, ast.DictComp):
            return None if _takes_source(expr) else {}
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitOr):
            left, right = self.source_attrs(module, expr.left), self.source_attrs(module, expr.right)
            return None if left is None or right is None else left | right
        bound = self.graph.binding(module, expr.id, None) if isinstance(expr, ast.Name) else None
        return self.source_attrs(bound[0], bound[1]) if bound else None

    def read(self):
        """([(rule's module, rule, attribute, its type, path, line)] of each source attribute that an action call of
        a rule on a Rocq pool takes as it is, ["path:line: why"] of each part of such a rule that this reading cannot
        read)."""
        actions = self.graph.actions()
        plain, unread = [], []
        for module, name, impl in self.graph.rules():
            if not self.declarations(module, name):
                continue
            rule, value = "%s:%s" % (module.path, name), module.assigns[name]
            attrs = {k.arg: k.value for k in value.keywords}.get("attrs")
            sources = {} if attrs is None else self.source_attrs(module, attrs)
            if sources is None:
                unread.append("%s:%d: this reading cannot list the attributes of %s, a rule on a Rocq pool"
                              % (module.path, value.lineno, name))
                continue
            reader = _Reader(self.graph, sources)
            if impl and impl[0] == "def":
                reader.call(impl[1], impl[2], {}, {})
            plain += [(module, name, attr, sources[attr], path, line) for path, line, attr in sorted(reader.found)]
            runs = {(a["path"], a["line"]) for a in actions if rule in a["rules"]}
            unread += ["%s:%d: this reading does not reach this action call of %s, a rule on a Rocq pool"
                       % (path, line, name) for path, line in sorted(runs - reader.runs)]
        return plain, unread

    def findings(self):
        """"path:line: why" of each value of a source attribute that an action call on a Rocq pool takes as it is,
        where the value names a file under a folder of SANDBOX_MOUNTS or this reading cannot place it, and of each
        part of a rule on a Rocq pool that this reading cannot read."""
        out = list(self.unread)
        for module, name, attr, kind, path, line in self.plain:
            for where, at, verdict in self.given(module, name, attr, kind):
                if verdict is UNPLACED:
                    out.append("%s:%d: an action on a Rocq pool takes %s as it is, and this reading cannot place what "
                               "%s:%d gives it" % (path, line, attr, where, at))
                elif verdict:
                    out.append("%s:%d: an action on a Rocq pool takes %s as it is, and %s:%d gives it %s, which the "
                               "pool's sandbox hides" % (path, line, attr, where, at, verdict))
        return sorted(set(out))

    def given(self, module, name, attr, kind):
        """(path, line, verdict) of each value that a target of the rule `name` of module gives attr, or of attr's
        default, from kind, its type, where a target gives none (values)."""
        default = {k.arg: k.value for k in kind.keywords}.get("default") if isinstance(kind, ast.Call) else None
        out = []
        for m, call, func in self.declarations(module, name):
            given = {k.arg: k.value for k in call.keywords}
            packages = self.packages(m, func)
            if attr in given:
                out += self.values(m, given[attr], func, packages, frozenset())
            elif None in given:
                out.append((m.path, call.lineno, UNPLACED))
            elif default is not None:
                out += self.values(module, default, None, packages, frozenset())
        return out

    def packages(self, module, func, seen=frozenset()):
        """The package, from the root, of each build file whose targets a call in func of module declares, through
        the macros that call func: None where this reading cannot follow it to one."""
        if module.path == "BUCK" or module.path.endswith("/BUCK"):
            return {module.path.rpartition("/")[0]}
        if func is None or id(func) in seen:
            return {None}
        if id(func) not in self.package_memo:
            found = set()
            for m, _, f in self.callers.get(id(func), []):
                found |= self.packages(m, f, seen | {id(func)})
            self.package_memo[id(func)] = found
        return self.package_memo[id(func)]

    def values(self, module, expr, func, packages, seen):
        """(path, line, verdict) of each file name that expr, an attribute's value in func of module that a target of
        a package of packages gives, can hold: verdict None for a target's label or a file under no folder of
        SANDBOX_MOUNTS, the file's path from the root where it is under one, else UNPLACED."""
        if isinstance(expr, ast.Constant) and expr.value is None:
            return []
        parts = _parts(expr)
        if parts is not None:
            return [v for e in parts for v in self.values(module, e, func, packages, seen)]
        if isinstance(expr, ast.Name):
            mark = (module.path, id(func), expr.id)
            if mark in seen:
                return [(module.path, expr.lineno, UNPLACED)]
            seen = seen | {mark}
            if func is not None and expr.id in _parameters(func) and not _stored(func, expr.id):
                return self.passed(module, func, expr.id, seen)
            bound = self.graph.binding(module, expr.id, func)
            if bound:
                return self.values(bound[0], bound[1], bound[2], packages, seen)
            return [(module.path, expr.lineno, UNPLACED)]
        return [(module.path, expr.lineno, self.verdict(self.string(module, expr, func), packages))]

    def passed(self, module, func, name, seen):
        """values() of the parameter name of func: what each call of func gives it, else its default."""
        args = func.args
        positional = [p.arg for p in args.posonlyargs + args.args]
        defaults = dict(zip(positional[len(positional) - len(args.defaults):], args.defaults))
        defaults.update((p.arg, d) for p, d in zip(args.kwonlyargs, args.kw_defaults) if d is not None)
        index = positional.index(name) if name in positional else None
        out = []
        for m, call, f in self.callers.get(id(func), []):
            given = {k.arg: k.value for k in call.keywords}
            starred = [i for i, a in enumerate(call.args) if isinstance(a, ast.Starred)]
            packages = self.packages(m, f)
            if name in given:
                out += self.values(m, given[name], f, packages, seen)
            elif index is not None and index < len(call.args) and not (starred and starred[0] <= index):
                out += self.values(m, call.args[index], f, packages, seen)
            elif starred or None in given:
                out.append((m.path, call.lineno, UNPLACED))
            elif name in defaults:
                out += self.values(module, defaults[name], None, packages, seen)
        return out

    def string(self, module, expr, func, seen=frozenset()):
        """(text, whether it is whole) of the string expr, where text may be its start alone, or None where this
        reading cannot place even its start."""
        if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
            return expr.value, True
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
            left = self.string(module, expr.left, func, seen)
            if left is None or not left[1]:
                return left
            right = self.string(module, expr.right, func, seen)
            return (left[0] + right[0], right[1]) if right else (left[0], False)
        if isinstance(expr, ast.Call) and getattr(expr.func, "attr", None) == "format" \
                and isinstance(expr.func.value, ast.Constant) and isinstance(expr.func.value.value, str):
            return expr.func.value.value.partition("{")[0], False
        if isinstance(expr, ast.Name) and (module.path, expr.id) not in seen:
            bound = self.graph.binding(module, expr.id, func)
            if bound:
                return self.string(bound[0], bound[1], bound[2], seen | {(module.path, expr.id)})
        return None

    def verdict(self, found, packages):
        """None where found, string()'s, is a target's label or a file under no folder of SANDBOX_MOUNTS from each
        package of packages, the file's path from the root where it is under one, else UNPLACED."""
        if found is None:
            return UNPLACED
        text, whole = found
        if ":" in text:
            return None
        for package in sorted(packages, key=str):
            if package is None:
                return UNPLACED
            path = package + "/" + text if package else text
            if not whole and "/" not in path:
                return UNPLACED
            if path.split("/", 1)[0] in self.mounts:
                return path
        return None


class SandboxMounts(unittest.TestCase):
    """The source files that each action on a Rocq pool takes, read from the tree's rule files without a build
    (SourceFlow)."""

    @classmethod
    def setUpClass(cls):
        cls.files = rule_files()

    def test_no_action_on_a_rocq_pool_takes_a_source_under_a_sandbox_mount_as_it_is(self):
        flow = SourceFlow(RuleGraph(self.files))
        self.assertIn("dev", flow.mounts)
        self.assertEqual(flow.findings(), [])
        plain = {(m.path + ":" + name, attr): (m, name, attr, kind) for m, name, attr, kind, _, _ in flow.plain}
        self.assertNotIn((ROCQ_DEFS + ":_rocq_theory", "srcs"), plain)
        self.assertIn((ROCQ_DEFS + ":_rocq_code", "tools_dir"), plain)
        self.assertTrue(flow.given(*plain[(ROCQ_DEFS + ":_rocq_code", "tools_dir")]))


if __name__ == "__main__":
    unittest.main()
