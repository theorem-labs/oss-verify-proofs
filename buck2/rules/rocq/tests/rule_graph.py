"""The rules of a tree, read from its rule files without a build: the syntax tree of each .bzl file that may define a
rule and of each build file of the root cell (rule_files), what each name of them means and where each action call lands
(RuleGraph), and a run of one rule's implementation over the source files that its values can hold (_Reader).
test_shared_epoch.py and test_sandbox_mounts.py read the rules through it."""
import ast
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
NAME = "OSSV_SHARED_EPOCH"


def literal(path, name):
    """The value of name's assignment in the Starlark or Python file at path, which is a literal."""
    for node in ast.parse(path.read_text()).body:
        if isinstance(node, ast.Assign) and [getattr(t, "id", None) for t in node.targets] == [name]:
            return ast.literal_eval(node.value)
    raise LookupError("%s assigns no %s" % (path, name))


def _label(package, label):
    if label.startswith(":"):
        return "root//%s%s" % (package, label)
    return "root" + label if label.startswith("//") else label


def remote_platforms(package, tree):
    """{label: (its constraints, its properties)} of each remote_platform that the build file of package, a syntax
    tree, declares, the file run as Python over stand-ins of Buck2's functions and the constants that it loads; a
    configured property has the key of the configuration that gives its value."""
    found = {}

    def remote_platform(name, constraints, properties={}, configured={}, **_):
        found[_label(package, ":" + name)] = ({_label(package, c) for c in constraints},
                                              {**properties, **configured})

    def load(module, *symbols):
        path = ROOT / _load_path(module, str(pathlib.PurePosixPath(package, "BUCK")))
        consts = {n.targets[0].id: n.value for n in ast.parse(path.read_text()).body
                  if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
        for symbol in symbols:
            if symbol in consts and symbol not in ("remote_platform", "load"):
                try:
                    scope[symbol] = ast.literal_eval(consts[symbol])
                except ValueError:
                    pass

    scope = {n.id: (lambda *a, **k: None) for n in ast.walk(tree) if isinstance(n, ast.Name)}
    scope.update(remote_platform=remote_platform, load=load, __builtins__={})
    exec(compile(tree, package + "/BUCK", "exec"), scope)
    return found


# ---- every action of the tree's rules, read from the rule files without a build

EPOCH_DEFS = "buck2/platforms/defs.bzl"
CELLS = {"": "", "root": "", "toolchains": "buck2/toolchains"}


def _load_path(label, path):
    """The file, from the root, that a load of label from the file at path reads; None for a file of another cell."""
    label = label.removeprefix("@")
    if label.startswith(":"):
        return str(pathlib.PurePosixPath(path).parent / label[1:])
    cell, sep, rest = label.partition("//")
    if not sep or cell not in CELLS:
        return None
    package, _, name = rest.partition(":")
    return str(pathlib.PurePosixPath(CELLS[cell], package, name))


class _Module:
    """A rule file: what each of its loads binds, and its functions and assignments at the top."""

    def __init__(self, path, tree):
        self.path, self.tree, self.loads, self.defs, self.assigns = path, tree, {}, {}, {}
        for node in tree.body:
            call = node.value if isinstance(node, ast.Expr) else None
            if isinstance(call, ast.Call) and getattr(call.func, "id", None) == "load" and call.args:
                target = _load_path(call.args[0].value, path) if isinstance(call.args[0], ast.Constant) else None
                for arg in call.args[1:]:
                    self.loads[arg.value] = (target, arg.value)
                for kw in call.keywords:
                    self.loads[kw.arg] = (target, kw.value.value)
            elif isinstance(node, ast.FunctionDef):
                self.defs[node.name] = node
            elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
                self.assigns[node.targets[0].id] = node.value


# The files that may define a rule, from the root: each .bzl file under buck2/, the toolchains cell's among them, and
# each .bzl file of a folder of tests/, whose build file may call rules of its own. The one list of them, which the scan
# of the rules for a run's date reads too.
RULE_GLOBS = ("buck2/**/*.bzl", "tests/*/*.bzl")
# The build files of the root cell, which call the rules.
BUILD_GLOBS = ("BUCK", "buck2/**/BUCK", "projects/*/BUCK", "tests/*/BUCK")


def rule_files(root=ROOT):
    """{path from root: syntax tree} of each file of RULE_GLOBS and of BUILD_GLOBS, and of each .bzl file that they
    load. A load of a file of the root cell that root does not hold is a LookupError: a test's action lays no .bzl file
    but those of the two lists, and the rules of another would go unread."""
    paths = sorted({p for pattern in RULE_GLOBS + BUILD_GLOBS for p in root.glob(pattern) if p.is_file()})
    files = {str(p.relative_to(root)): ast.parse(p.read_text(), str(p)) for p in paths}
    todo = list(files)
    while todo:
        path = todo.pop()
        for target, _ in _Module(path, files[path]).loads.values():
            if target is None or target in files:
                continue
            if not (root / target).is_file():
                raise LookupError("%s loads %s, which is not in this tree" % (path, target))
            files[target] = ast.parse((root / target).read_text(), target)
            todo.append(target)
    return files


def _own(node):
    """The nodes under node, outside the bodies of the functions nested in it."""
    stack = list(ast.iter_child_nodes(node))
    while stack:
        n = stack.pop()
        yield n
        if not isinstance(n, ast.FunctionDef):
            stack.extend(ast.iter_child_nodes(n))


def _full(label):
    """label as a full label of the root cell, or None where it is relative to a package that the rule does not know."""
    label = label.removeprefix("@")
    if label.startswith("//"):
        return "root" + label
    return label if "//" in label and not label.startswith(":") else None


class RuleGraph:
    """The rules of a tree, from the syntax trees of its rule files ({path: tree}, rule_files): what each name of
    each function means, the functions that each rule's implementation may run (those that it names, its dynamic
    outputs' among them, through every file, and so on), the platform constraints that each target of each rule asks
    for at least, and each action call, with the platforms that it can land on and the environment that it takes."""

    def __init__(self, files):
        self.modules = {path: _Module(path, tree) for path, tree in files.items()}
        self.functions, self.enclosing, self.nested, self.locals, self.calls = [], {}, {}, {}, []
        for module in self.modules.values():
            self._index(module, module.tree, None)
        defs = self.modules.get(EPOCH_DEFS)
        self.listed = ast.literal_eval(defs.assigns["SHARED_POOL_PLATFORMS"]) if defs else []
        self.platforms = {}
        for path, module in self.modules.items():
            if path.startswith("buck2/platforms/") and path.endswith("/BUCK"):
                self.platforms.update(remote_platforms(path.rsplit("/", 1)[0], module.tree))

    def _index(self, module, node, func):
        for child in ast.iter_child_nodes(node):
            if isinstance(child, ast.FunctionDef):
                self.functions.append((module, child))
                self.enclosing[id(child)] = func
                if func is not None:
                    self.nested.setdefault(id(func), []).append(child)
                args = child.args
                self.locals[id(child)] = ({a.arg for a in args.posonlyargs + args.args + args.kwonlyargs}
                                          | {a.arg for a in (args.vararg, args.kwarg) if a}
                                          | {n.id for n in _own(child)
                                             if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)})
                self._index(module, child, child)
            else:
                if isinstance(child, ast.Call) and isinstance(child.func, ast.Name):
                    self.calls.append((module, child, func))
                self._index(module, child, func)

    def resolve(self, module, name, func=None):
        """What name means in module inside func: ("def", module, node), ("assign", module, name), or None for a
        parameter, a local variable, a builtin or a name of another cell."""
        while func is not None:
            for d in self.nested.get(id(func), []):
                if d.name == name:
                    return ("def", module, d)
            if name in self.locals[id(func)]:
                return None
            func = self.enclosing[id(func)]
        if name in module.defs:
            return ("def", module, module.defs[name])
        if name in module.assigns:
            return ("assign", module, name)
        if name in module.loads:
            target, symbol = module.loads[name]
            if target in self.modules:
                return self.resolve(self.modules[target], symbol)
        return None

    @staticmethod
    def _rule_impl(value):
        if isinstance(value, ast.Call) and getattr(value.func, "id", None) == "rule":
            impl = {k.arg: k.value for k in value.keywords}.get("impl")
            return impl.id if isinstance(impl, ast.Name) else ""
        return None

    def rules(self):
        """(module, name, its implementation's meaning) of each rule that a file binds."""
        for module in self.modules.values():
            for name, value in module.assigns.items():
                impl = self._rule_impl(value)
                if impl is not None:
                    yield module, name, self.resolve(module, impl) if impl else None

    def reach(self, impl):
        """id of each function that the implementation impl may run: each that it names, and so on, through
        assignments such as dynamic_actions(impl = ...), but through no rule's binding, which runs nothing."""
        seen, out, todo = set(), set(), [impl]
        while todo:
            item = todo.pop()
            kind, module, what = item
            mark = (kind, module.path, id(what) if kind == "def" else what)
            if mark in seen:
                continue
            seen.add(mark)
            if kind == "def":
                out.add(id(what))
                names, scope = [n for n in _own(what) if isinstance(n, ast.Name)], what
            elif self._rule_impl(module.assigns[what]) is None:
                names, scope = [n for n in ast.walk(module.assigns[what]) if isinstance(n, ast.Name)], None
            else:
                continue
            todo += [r for r in (self.resolve(module, n.id, scope) for n in names if isinstance(n.ctx, ast.Load)) if r]
        return out

    def binding(self, module, name, func):
        """(module, expression, func) that name is bound to in func or at the top of a file, or None."""
        if func is not None and name in self.locals[id(func)]:
            assigned = [n.value for n in _own(func) if isinstance(n, ast.Assign)
                        and [getattr(t, "id", None) for t in n.targets] == [name]]
            return (module, assigned[0], func) if len(assigned) == 1 else None
        meaning = self.resolve(module, name, func)
        if meaning and meaning[0] == "assign":
            return (meaning[1], meaning[1].assigns[meaning[2]], None)
        return None

    def constraints(self, module, expr, func):
        """The constraint labels that exec_compatible_with's expression surely holds: a lower bound, since a part
        that this reading cannot evaluate only adds constraints."""
        if isinstance(expr, (ast.List, ast.Tuple)):
            return {_full(e.value) for e in expr.elts
                    if isinstance(e, ast.Constant) and isinstance(e.value, str) and _full(e.value)}
        if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
            return self.constraints(module, expr.left, func) | self.constraints(module, expr.right, func)
        if isinstance(expr, ast.Name):
            bound = self.binding(module, expr.id, func)
            if bound:
                return self.constraints(*bound)
        return set()

    def targets(self):
        """{(file, rule): the constraints of each call that declares a target of it, in a .bzl or a build file}: a
        target that names no exec_compatible_with asks for nothing, so lands on the first platform, `shared`."""
        out = {}
        for module, call, func in self.calls:
            meaning = self.resolve(module, call.func.id, func)
            if meaning and meaning[0] == "assign" and self._rule_impl(meaning[1].assigns[meaning[2]]) is not None:
                platforms = {k.arg: k.value for k in call.keywords}.get("exec_compatible_with")
                found = self.constraints(module, platforms, func) if platforms is not None else set()
                out.setdefault((meaning[1].path, meaning[2]), []).append(found)
        return out

    def on_pool(self, constraints):
        """Whether a target that asks for constraints at least can land on a platform of SHARED_POOL_PLATFORMS."""
        return any(label in self.platforms and constraints <= self.platforms[label][0] for label in self.listed)

    def is_shared_env(self, module, expr, func):
        """Whether expr calls the one shared_env() of buck2/platforms/defs.bzl."""
        if not (isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and not expr.args):
            return False
        meaning = self.resolve(module, expr.func.id, func)
        return (bool(meaning) and meaning[0] == "def" and meaning[1].path == EPOCH_DEFS
                and meaning[2].name == "shared_env")

    def own_dict(self, module, expr, func):
        """Whether expr is a dict literal of string keys that calls no shared_env()."""
        return (isinstance(expr, ast.Dict) and all(isinstance(k, ast.Constant) and isinstance(k.value, str)
                                                   for k in expr.keys)
                and not any(self.is_shared_env(module, n, func) for n in ast.walk(expr)))

    def env(self, module, expr, func):
        """What an action's env expression holds: "shared" (shared_env(), or it merged with a dict of keys of its
        own, which can stand under a name at the top of a file), "own" (a dict of string keys alone), "names" where it
        names NAME itself, else "unknown"."""
        if any(isinstance(n, ast.Constant) and n.value == NAME for n in ast.walk(expr)):
            return "names"
        if self.is_shared_env(module, expr, func):
            return "shared"
        if (isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitOr)
                and self.is_shared_env(module, expr.left, func)):
            own = (module, expr.right, func)
            if isinstance(expr.right, ast.Name):
                own = self.binding(module, expr.right.id, func)
                if own is None or own[2] is not None:
                    return "unknown"
            return {"own": "shared", "names": "names"}.get(self.env(*own), "unknown")
        if self.own_dict(module, expr, func):
            return "own"
        if isinstance(expr, ast.Name) and func is not None:
            name = expr.id
            bound = self.binding(module, name, func)
            changed = [n for n in _own(func) if (isinstance(n, ast.AugAssign) and getattr(n.target, "id", None) == name)
                       or (isinstance(n, ast.Attribute) and getattr(n.value, "id", None) == name)]
            keys = [t.slice for n in _own(func) if isinstance(n, ast.Assign) for t in n.targets
                    if isinstance(t, ast.Subscript) and getattr(t.value, "id", None) == name]
            if bound and bound[2] is func and not changed and all(
                    isinstance(k, ast.Constant) and isinstance(k.value, str) and k.value != NAME for k in keys):
                return self.env(*bound)
        return "unknown"

    def actions(self):
        """Each action call of the rules, as {path, line, category, pool, env, rules, problem}: pool whether it can
        land on a platform of SHARED_POOL_PLATFORMS, and problem why it fails, or None."""
        targets = self.targets()
        reached = [(module, name, self.reach(impl) if impl and impl[0] == "def" else set(),
                    targets.get((module.path, name))) for module, name, impl in self.rules()]
        out = []
        for module, func in self.functions:
            funcs = {id(n.func) for n in _own(func) if isinstance(n, ast.Call)}
            for node in _own(func):
                if not (isinstance(node, ast.Attribute) and node.attr == "run"):
                    continue
                action = {"path": module.path, "line": node.lineno, "category": None, "pool": None, "env": None,
                          "rules": sorted("%s:%s" % (m.path, n) for m, n, reach, _ in reached if id(func) in reach)}
                out.append(action)
                receiver = node.value
                if id(node) not in funcs or not (getattr(receiver, "attr", None) == "actions"
                                                 or getattr(receiver, "id", None) == "actions"):
                    action["problem"] = "a run that is no call of an actions object"
                    continue
                call = next(n for n in _own(func) if isinstance(n, ast.Call) and n.func is node)
                keywords = {k.arg: k.value for k in call.keywords}
                category = keywords.get("category")
                action["category"] = category.value if isinstance(category, ast.Constant) else None
                sites = [s for m, n, reach, s in reached if id(func) in reach]
                if not sites:
                    action["problem"] = "no rule's implementation runs it"
                    continue
                if any(s is None for s in sites):
                    action["problem"] = "a rule that runs it declares no target, so its platform is unknown"
                    continue
                action["pool"] = any(self.on_pool(c) for s in sites for c in s)
                action["env"] = "unknown" if None in keywords else (
                    self.env(module, keywords["env"], func) if "env" in keywords else "none")
                action["problem"] = {
                    "names": "its env names %s itself, not through shared_env()" % NAME,
                    "unknown": "its env is not one that this reading can place",
                }.get(action["env"])
                if action["problem"] is None and action["pool"] and action["env"] != "shared":
                    action["problem"] = "it can land on a platform of SHARED_POOL_PLATFORMS and takes no shared_env()"
                if action["problem"] is None and not action["pool"] and action["env"] == "shared":
                    action["problem"] = "it lands off the pool and takes shared_env()"
        return out


# ---- a run of one rule's implementation over the source files that its values can hold

ROCQ_DEFS = "buck2/rules/rocq/defs.bzl"
EMPTY = frozenset()
# The actions that write a copy in buck-out, beside reachable(): a link (symlinked_dir) leads back to the source's own
# path, which the sandbox hides.
COPIES = {"copied_dir", "copy_file"}
STRING_FIELDS = {"basename", "extension", "is_source", "short_path"}
SCALARS = {"bool", "hash", "int", "len", "repr", "str", "type"}
NOT_INPUTS = {"category", "exec_group", "identifier", "timeout_seconds"}
MUTATORS = {"add", "append", "extend", "insert", "setdefault", "update"}


def _actions_run(node):
    """Whether node, an attribute, is the run of an actions object, as RuleGraph.actions reads one."""
    return node.attr == "run" and "actions" in (getattr(node.value, "attr", None), getattr(node.value, "id", None))


def _union(values):
    return frozenset().union(*values)


def _join(env, other):
    """Adds to env what each name of other carries; whether env changed."""
    changed = False
    for name, carried in other.items():
        if not carried <= env.get(name, EMPTY):
            env[name], changed = env.get(name, EMPTY) | carried, True
    return changed


def _parameters(func):
    a = func.args
    return [p.arg for p in a.posonlyargs + a.args + a.kwonlyargs + [p for p in (a.vararg, a.kwarg) if p]]


def _bound(func, call, args, keywords):
    """{parameter of func: what it carries} for call, whose arguments carry args and keywords ([(name, carried)]): an
    argument that this reading cannot match to one parameter goes to each."""
    positional = [p.arg for p in func.args.posonlyargs + func.args.args]
    names = _parameters(func)
    out, spread, loose = {}, EMPTY, False
    for i, (node, carried) in enumerate(zip(call.args, args)):
        loose = loose or isinstance(node, ast.Starred) or i >= len(positional)
        if loose:
            spread |= carried
        else:
            out[positional[i]] = carried
    for name, carried in keywords:
        if name in names:
            out[name] = carried
        else:
            spread |= carried
    return {n: out.get(n, EMPTY) | spread for n in names if out.get(n, EMPTY) | spread}


class _Reader:
    """One rule's implementation, run over what each value carries, the names of the rule's source attributes
    (sources) whose files it can hold, statement by statement and through each function of the tree that it calls:
    found holds (path, line, attribute) of each action call whose inputs carry one, runs (path, line) of each action
    call that the run reaches."""

    def __init__(self, graph, sources):
        self.graph, self.sources = graph, frozenset(sources)
        self.found, self.runs, self.memo, self.active = set(), set(), {}, set()

    def call(self, module, func, args, closure):
        """What func returns, run with args ({parameter: what it carries}) inside closure, the names of the functions
        around it."""
        key = (id(func), frozenset(args.items()), frozenset(closure.items()))
        if key in self.memo or key in self.active:
            return self.memo.get(key, EMPTY)
        self.active.add(key)
        env = dict(closure)
        env.update((name, args.get(name, EMPTY)) for name in _parameters(func))
        returned = set()
        self.block(module, func, func.body, env, returned)
        self.active.discard(key)
        self.memo[key] = frozenset(returned)
        return self.memo[key]

    def closure(self, func, env):
        """What func sees of env, where it is called: all of it where func is nested in a function, else nothing."""
        return {k: v for k, v in env.items() if v} if self.graph.enclosing.get(id(func)) is not None else {}

    def block(self, module, func, body, env, returned):
        for s in body:
            if isinstance(s, ast.Assign):
                for target in s.targets:
                    self.bind(module, func, target, s.value, env)
            elif isinstance(s, ast.AnnAssign) and s.value is not None:
                self.bind(module, func, s.target, s.value, env)
            elif isinstance(s, ast.AugAssign):
                self.store(module, func, s.target, self.value(module, func, s.value, env), env, weak=True)
            elif isinstance(s, ast.Return):
                if s.value is not None:
                    returned |= self.value(module, func, s.value, env)
            elif isinstance(s, ast.If):
                self.value(module, func, s.test, env)
                other = dict(env)
                self.block(module, func, s.body, env, returned)
                self.block(module, func, s.orelse, other, returned)
                _join(env, other)
            elif isinstance(s, ast.For):
                while True:
                    inner = dict(env)
                    self.each(module, func, s.target, s.iter, inner)
                    self.block(module, func, s.body, inner, returned)
                    if not _join(env, inner):
                        break
            elif not isinstance(s, ast.FunctionDef):
                for child in ast.iter_child_nodes(s):
                    if isinstance(child, ast.expr):
                        self.value(module, func, child, env)

    def bind(self, module, func, target, value, env):
        if isinstance(target, (ast.Tuple, ast.List)) and isinstance(value, (ast.Tuple, ast.List)) \
                and len(target.elts) == len(value.elts):
            for t, v in zip(target.elts, value.elts):
                self.bind(module, func, t, v, env)
        else:
            self.store(module, func, target, self.value(module, func, value, env), env)

    def store(self, module, func, target, carried, env, weak=False):
        """Binds target to carried: a name in place of what it held, unless weak, and an item or a field beside what
        its container held."""
        if isinstance(target, ast.Name):
            env[target.id] = carried | (env.get(target.id, EMPTY) if weak else EMPTY)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for t in target.elts:
                self.store(module, func, t, carried, env, weak)
        elif isinstance(target, ast.Starred):
            self.store(module, func, target.value, carried, env, weak)
        elif isinstance(target, (ast.Subscript, ast.Attribute)):
            if isinstance(target, ast.Subscript):
                self.value(module, func, target.slice, env)
            self.store(module, func, target.value, carried, env, weak=True)

    def each(self, module, func, target, iterable, env):
        """Binds target to each item of iterable. The key of a pair of .items() and the index of enumerate() carry
        nothing: a key of the rules' dicts is a string."""
        carried = self.value(module, func, iterable, env)
        if isinstance(target, ast.Tuple) and len(target.elts) == 2 and isinstance(iterable, ast.Call) and (
                getattr(iterable.func, "attr", None) == "items" or getattr(iterable.func, "id", None) == "enumerate"):
            self.store(module, func, target.elts[0], EMPTY, env)
            self.store(module, func, target.elts[1], carried, env)
        else:
            self.store(module, func, target, carried, env)

    def value(self, module, func, expr, env):
        """The source attributes whose files the value of expr can hold. A lambda's body is not read, so an action
        call there is one that the run does not reach."""
        if isinstance(expr, ast.Name):
            if expr.id in env:
                return env[expr.id]
            meaning = self.graph.resolve(module, expr.id, func)
            if meaning and meaning[0] == "def":
                self.call(meaning[1], meaning[2], {}, self.closure(meaning[2], env))
            return EMPTY
        if isinstance(expr, ast.Attribute):
            if expr.attr == "attrs":
                return self.sources
            if getattr(expr.value, "attr", None) == "attrs":
                return self.sources & {expr.attr}
            carried = self.value(module, func, expr.value, env)
            return EMPTY if expr.attr in STRING_FIELDS else carried
        if isinstance(expr, ast.Call):
            return self.called(module, func, expr, env)
        if isinstance(expr, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            inner = dict(env)
            for gen in expr.generators:
                self.each(module, func, gen.target, gen.iter, inner)
                for cond in gen.ifs:
                    self.value(module, func, cond, inner)
            if isinstance(expr, ast.DictComp):
                self.value(module, func, expr.key, inner)
                return self.value(module, func, expr.value, inner)
            return self.value(module, func, expr.elt, inner)
        if isinstance(expr, ast.Dict):
            for k in expr.keys:
                if k is not None:
                    self.value(module, func, k, env)
            return _union(self.value(module, func, v, env) for v in expr.values)
        if isinstance(expr, ast.IfExp):
            self.value(module, func, expr.test, env)
            return self.value(module, func, expr.body, env) | self.value(module, func, expr.orelse, env)
        if isinstance(expr, ast.Subscript):
            self.value(module, func, expr.slice, env)
            return self.value(module, func, expr.value, env)
        if isinstance(expr, ast.Lambda):
            return EMPTY
        parts = _union(self.value(module, func, c, env) for c in ast.iter_child_nodes(expr) if isinstance(c, ast.expr))
        return EMPTY if isinstance(expr, (ast.Compare, ast.UnaryOp)) else parts

    def called(self, module, func, call, env):
        """What call's value carries, running each function of the tree that it calls and recording each action
        call."""
        args = [self.value(module, func, a, env) for a in call.args]
        keywords = [(k.arg, self.value(module, func, k.value, env)) for k in call.keywords]
        given = _union(args) | _union(c for _, c in keywords)
        f = call.func
        if isinstance(f, ast.Attribute):
            if _actions_run(f):
                self.runs.add((module.path, f.lineno))
                inputs = _union(args) | _union(c for k, c in keywords if k not in NOT_INPUTS)
                self.found |= {(module.path, f.lineno, attr) for attr in inputs}
                return EMPTY
            receiver = self.value(module, func, f.value, env)
            if f.attr in COPIES or f.attr == "keys":
                return EMPTY
            if f.attr in ("write", "write_json"):
                return given if any(k in ("allow_args", "with_inputs") for k, _ in keywords) else EMPTY
            if f.attr in MUTATORS and isinstance(f.value, ast.Name) and f.value.id in env:
                env[f.value.id] = receiver | given
            return receiver | given
        if isinstance(f, ast.Name) and f.id not in env:
            meaning = self.graph.resolve(module, f.id, func)
            if meaning and meaning[0] == "def":
                if meaning[1].path == ROCQ_DEFS and meaning[2].name == "reachable":
                    return EMPTY
                return self.call(meaning[1], meaning[2], _bound(meaning[2], call, args, keywords),
                                 self.closure(meaning[2], env))
            if meaning and meaning[0] == "assign":
                bound = meaning[1].assigns[meaning[2]]
                impl = self.dynamic_impl(meaning[1], bound)
                if impl:
                    return self.call(impl[1], impl[2], {k: c for k, c in keywords if k and c}, {})
                if RuleGraph._rule_impl(bound) is not None:
                    return EMPTY
            if f.id in SCALARS:
                return EMPTY
        return given | self.value(module, func, f, env)

    def dynamic_impl(self, module, value):
        """The meaning of the implementation of value where it is a dynamic_actions() call, else None."""
        if isinstance(value, ast.Call) and getattr(value.func, "id", None) == "dynamic_actions":
            impl = {k.arg: k.value for k in value.keywords}.get("impl")
            meaning = self.graph.resolve(module, impl.id) if isinstance(impl, ast.Name) else None
            return meaning if meaning and meaning[0] == "def" else None
        return None
