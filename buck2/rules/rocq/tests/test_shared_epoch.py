"""The shared pool's epoch (buck2/platforms/defs.bzl, shared_env and SHARED_POOL_PLATFORMS): every rule that sends an
action to a platform of the pool takes its environment from shared_env().

SHARED_POOL_PLATFORMS is exactly the pool platforms of buck2/platforms/, those with the :image constraint or a
container-image property, read from the build files' text.

The rules of the commit where the test runs, every .bzl file under buck2/ and every build file of the root cell, read
without a build (RuleGraph): each action call, a dynamic output's and a helper's of any file included, is placed on or
off the pool from the platform constraints that each target of each rule that runs it asks for at least, a target that
asks for none landing on `shared`; on the pool its env must be shared_env(), alone or merged with keys of its own, off
it no env may hold that, and nowhere may an env name OSSV_SHARED_EPOCH itself. A call that this reading cannot place
fails."""
import ast
import pathlib
import re
import shutil
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE))

from rule_graph import NAME, RuleGraph, literal, remote_platforms, rule_files  # noqa: E402

PLATFORMS = ROOT / "buck2" / "platforms"
IMAGE = "root//buck2/platforms:image"
SHARED = "root//buck2/platforms:shared"
COMPILE = "rocq_compile"
# The categories of the actions that the rules run on the shared pool: the launcher's build (defs.bzl,
# rocq_static_program) and each check (buck2/rules/check.bzl, run_check).
SHARED_CATEGORIES = {"check", "rocq_static_program"}


def shared_pool_platforms(root=ROOT):
    return literal(root / "buck2" / "platforms" / "defs.bzl", "SHARED_POOL_PLATFORMS")


def pool_platforms(package, text):
    """The label of each remote_platform of the build file text of package that the router sends to the shared pool:
    one with the :image constraint or with a container-image property."""
    return [label for label, (constraints, properties) in remote_platforms(package, ast.parse(text)).items()
            if IMAGE in constraints or "container-image" in properties]


def build_files():
    """{package: text} of each build file under buck2/platforms/."""
    return {str(p.parent.relative_to(ROOT)): p.read_text() for p in sorted(PLATFORMS.rglob("BUCK"))}


def platform_mismatch(found, listed):
    """(each pool platform of found that listed lacks, each label of listed that is no pool platform of found)."""
    return sorted(set(found) - set(listed)), sorted(set(listed) - set(found))


def action_findings(files):
    """"path:line: why" of each action call of the rule files that fails."""
    return ["%s:%d: %s" % (a["path"], a["line"], a["problem"]) for a in RuleGraph(files).actions() if a["problem"]]


class SharedPool(unittest.TestCase):
    def found(self, text=None):
        files = build_files()
        if text is not None:
            files["buck2/platforms"] = text
        return sorted(label for package, t in files.items() for label in pool_platforms(package, t))

    def test_every_pool_platform_of_buck2_platforms_is_listed_and_each_listed_label_is_one(self):
        self.assertIn(SHARED, self.found())
        self.assertEqual(platform_mismatch(self.found(), shared_pool_platforms()), ([], []))

    def test_a_planted_image_platform_missing_from_the_list_fails(self):
        text = build_files()["buck2/platforms"] + (
            '\nremote_platform(name = "planted", constraints = _HOST + [":image", ":std"], '
            'configured = {"container-image": "planted_image"})\n')
        self.assertEqual(platform_mismatch(self.found(text), shared_pool_platforms()),
                         (["root//buck2/platforms:planted"], []))

    def test_a_planted_image_platform_with_no_container_image_property_missing_from_the_list_fails(self):
        text = build_files()["buck2/platforms"] + (
            '\nremote_platform(name = "planted", constraints = _HOST + [":image", ":std"])\n')
        self.assertEqual(platform_mismatch(self.found(text), shared_pool_platforms()),
                         (["root//buck2/platforms:planted"], []))

    def test_a_planted_platform_with_a_container_image_property_missing_from_the_list_fails(self):
        text = build_files()["buck2/platforms"] + (
            '\nremote_platform(name = "planted", constraints = _HOST + [":inputs", ":std"], '
            'properties = {"container-image": "docker://planted@sha256:%s"})\n' % ("0" * 64))
        self.assertEqual(platform_mismatch(self.found(text), shared_pool_platforms()),
                         (["root//buck2/platforms:planted"], []))

    def test_a_planted_listed_label_that_is_no_pool_platform_fails(self):
        listed = shared_pool_platforms() + ["root//buck2/platforms:rocq_std"]
        self.assertEqual(platform_mismatch(self.found(), listed), ([], ["root//buck2/platforms:rocq_std"]))

    def test_each_image_platform_has_its_rows_properties_and_a_name_of_its_digest_and_speed(self):
        """A fast builder is the ordinary one's image on the fast cores, which only a target that asks for them takes;
        a scripted checker is one of images.bzl, and the old and the new one can stand side by side."""
        rows = literal(PLATFORMS / "defs.bzl", "IMAGE_PLATFORMS")
        checkers = literal(ROOT / "buck2" / "toolchains" / "rocq" / "images.bzl", "IMAGES")
        platforms = remote_platforms("buck2/platforms", ast.parse((PLATFORMS / "BUCK").read_text()))
        made = {name: platforms["root//buck2/platforms:" + name] for name in rows}
        for name, row in rows.items():
            with self.subTest(platform=name):
                constraints, properties = made[name]
                self.assertEqual(properties, {"container-image": "docker://" + row["image"],
                                              **{p: value for p, value in row.items() if p != "image"}})
                kind, digits, fast = re.fullmatch("(builder_|checker-)([0-9a-f]{8})(_fast)?", name).groups()
                self.assertEqual(row["image"].partition("@sha256:")[2][:8], digits)
                self.assertEqual(row.get("core-speed"), "fast" if fast else None)
                if kind == "checker-":
                    self.assertIn(row["image"], checkers)
                else:
                    self.assertRegex(row["image"], r"^ghcr\.io/theorem-labs/oss-fuzz-theorems-toolchain(-rust)?@")
                if fast:
                    ordinary = name.removesuffix(fast)
                    self.assertEqual(row["image"], rows[ordinary]["image"])
                    self.assertFalse(made[ordinary][0] <= constraints or constraints <= made[ordinary][0])
        self.assertTrue([name for name in rows if name.endswith("_fast")])


# A planted rule, `planted` in buck2/planted/defs.bzl, and the build file that declares a target of it asking for no
# platform, so on `shared`: RUN is its action call, inside its implementation (DIRECT), inside a dynamic output's
# function (DYNAMIC), or inside a helper of another file that the dynamic output's function calls (HELPER).
PLANTED_BUILD = 'load(":defs.bzl", "planted")\n\nplanted(name = "planted"%s)\n'
RUN = "ctx.actions.run(cmd_args(\"/bin/sh\", \"-c\", ': >\"$1\"', \"planted\", %s), category = \"planted\"%s)"
DIRECT = """\
load("@root//buck2/platforms:defs.bzl", "shared_env")

def _planted_impl(ctx):
    out = ctx.actions.declare_output("out")
    {run}
    return [DefaultInfo(default_output = out)]

planted = rule(impl = _planted_impl, attrs = {{}})
"""
DYNAMIC = """\
load("@root//buck2/platforms:defs.bzl", "shared_env")
load(":helper.bzl", "scan")

def _planted_impl(ctx):
    seed = ctx.actions.write("seed", "")
    out = ctx.actions.declare_output("out")

    def declare(ctx, artifacts, outputs):
        {run}

    ctx.actions.dynamic_output(dynamic = [seed], inputs = [], outputs = [out.as_output()], f = declare)
    return [DefaultInfo(default_output = out)]

planted = rule(impl = _planted_impl, attrs = {{}})
"""
HELPER = """\
load("@root//buck2/platforms:defs.bzl", "shared_env")

def scan(ctx, out):
    {run}
"""


class Rules(unittest.TestCase):
    """Every action call of the tree's rule files, as a commit holds them, read without a build (RuleGraph)."""

    @classmethod
    def setUpClass(cls):
        cls.files = rule_files()

    def findings(self, defs, helper=None, build=PLANTED_BUILD % "", out="out.as_output()", env=None):
        """The findings of the planted rule, whose run call writes out and takes env where given, beside the files of
        the epoch and of the platforms: no other file declares a target of it."""
        tail = ", env = " + env if env else ""
        planted = {"buck2/planted/BUCK": build,
                   "buck2/planted/defs.bzl": defs.format(run=RUN % (out, tail) if helper is None
                                                         else "scan(ctx, %s)" % out)}
        if helper is not None:
            planted["buck2/planted/helper.bzl"] = helper.format(run=RUN % ("out", tail))
        files = {path: tree for path, tree in self.files.items() if path.startswith("buck2/platforms/")}
        return action_findings(dict(files, **{path: ast.parse(text) for path, text in planted.items()}))

    def test_every_action_of_the_tree_s_rules_takes_the_epoch_on_the_pool_alone(self):
        actions = RuleGraph(self.files).actions()
        self.assertEqual([a for a in actions if a["problem"]], [])
        self.assertLessEqual(SHARED_CATEGORIES, {a["category"] for a in actions if a["pool"]})
        self.assertIn(COMPILE, {a["category"] for a in actions if not a["pool"]})

    def test_a_file_planted_in_a_new_folder_fails_the_scan(self):
        with tempfile.TemporaryDirectory() as tmp:
            tree = pathlib.Path(tmp)
            shutil.copytree(PLATFORMS, tree / "buck2" / "platforms")
            for path in ("buck2/gen/checker.bzl", "buck2/toolchains/rocq/images.bzl"):
                (tree / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / path, tree / path)
            (tree / "tests" / "planted").mkdir(parents=True)
            (tree / "tests" / "planted" / "defs.bzl").write_text(DIRECT.format(run=RUN % ("out.as_output()", "")))
            (tree / "tests" / "planted" / "BUCK").write_text(PLANTED_BUILD % "")
            self.assertEqual(action_findings(rule_files(tree)), [
                "tests/planted/defs.bzl:5: it can land on a platform of SHARED_POOL_PLATFORMS and takes no "
                "shared_env()"])

    def test_a_load_of_a_rule_file_that_the_tree_lacks_fails(self):
        """The load is of a file that the declared scans do not lay, or of one that is gone. The control is the same
        tree with the file there, whose own load is read too; a load of another cell is no load of this tree's."""
        for label, target in ((":lost.bzl", "buck2/planted/lost.bzl"),
                              ("//tools/planted:lost.bzl", "tools/planted/lost.bzl"),
                              ("@root//planted:lost.bzl", "planted/lost.bzl"),
                              ("@toolchains//planted:lost.bzl", "buck2/toolchains/planted/lost.bzl")):
            with self.subTest(label=label), tempfile.TemporaryDirectory() as tmp:
                tree = pathlib.Path(tmp)
                (tree / "buck2" / "planted").mkdir(parents=True)
                (tree / "buck2" / "planted" / "defs.bzl").write_text(
                    'load("@prelude//:rules.bzl", "alias")\nload("%s", "lost")\n' % label)
                with self.assertRaises(LookupError) as raised:
                    rule_files(tree)
                self.assertEqual(str(raised.exception),
                                 "buck2/planted/defs.bzl loads %s, which is not in this tree" % target)
                (tree / target).parent.mkdir(parents=True, exist_ok=True)
                (tree / target).write_text('load(":next.bzl", "next")\n\nlost = next\n')
                (tree / target).with_name("next.bzl").write_text("next = 1\n")
                self.assertEqual(sorted(rule_files(tree)), sorted(
                    {"buck2/planted/defs.bzl", target, target.replace("lost.bzl", "next.bzl")}))

    def test_a_planted_rule_on_the_shared_pool_without_shared_env_fails(self):
        self.assertEqual(self.findings(DIRECT), ["buck2/planted/defs.bzl:5: it can land on a platform of "
                                                 "SHARED_POOL_PLATFORMS and takes no shared_env()"])
        self.assertEqual(self.findings(DIRECT, env="shared_env()"), [])

    def test_a_planted_dynamic_output_on_the_shared_pool_without_shared_env_fails(self):
        out = "outputs[out].as_output()"
        self.assertEqual(self.findings(DYNAMIC.replace('load(":helper.bzl", "scan")\n', ""), out=out),
                         ["buck2/planted/defs.bzl:8: it can land on a platform of SHARED_POOL_PLATFORMS and takes "
                          "no shared_env()"])
        self.assertEqual(self.findings(DYNAMIC.replace('load(":helper.bzl", "scan")\n', ""), out=out,
                                       env="shared_env() | {\"HOME\": \"/tmp\"}"), [])

    def test_a_helper_of_another_file_that_a_dynamic_output_calls_is_read(self):
        out = "outputs[out].as_output()"
        self.assertEqual(self.findings(DYNAMIC, HELPER, out=out),
                         ["buck2/planted/helper.bzl:4: it can land on a platform of SHARED_POOL_PLATFORMS and takes "
                          "no shared_env()"])
        self.assertEqual(self.findings(DYNAMIC, HELPER, out=out, env="shared_env()"), [])

    def test_a_planted_rule_off_the_pool_that_takes_shared_env_fails(self):
        build = PLANTED_BUILD % ', exec_compatible_with = ["root//buck2/platforms:inputs", "root//buck2/platforms:std"]'
        self.assertEqual(self.findings(DIRECT, build=build, env="shared_env()"),
                         ["buck2/planted/defs.bzl:5: it lands off the pool and takes shared_env()"])
        self.assertEqual(self.findings(DIRECT, build=build), [])

    def test_an_action_that_this_reading_cannot_place_fails_closed(self):
        own = DIRECT.replace('load("@root//buck2/platforms:defs.bzl", "shared_env")', "") + (
            "\ndef shared_env():\n    return {{}}\n")
        unread = "its env is not one that this reading can place"
        for why, defs, env, finding in (
                ("an env of a function's making", DIRECT, "make_env()", unread),
                ("an env of a target's attribute", DIRECT, "ctx.attrs.env", unread),
                ("a shared_env() of its own", own, "shared_env()", unread),
                ("the variable by its name", DIRECT, '{"%s": "0"}' % NAME,
                 "its env names %s itself, not through shared_env()" % NAME)):
            with self.subTest(why=why):
                self.assertEqual(self.findings(defs, env=env), ["buck2/planted/defs.bzl:5: " + finding])
        alias = DIRECT.replace("    {run}", '    run = ctx.actions.run\n    run(out.as_output(), category = "planted")')
        self.assertEqual(self.findings(alias), ["buck2/planted/defs.bzl:5: a run that is no call of an actions object"])
        loose = DIRECT + '\ndef _unused(ctx):\n    ctx.actions.run(cmd_args("true"), category = "planted")\n'
        self.assertEqual(self.findings(loose, env="shared_env()"),
                         ["buck2/planted/defs.bzl:11: no rule's implementation runs it"])


if __name__ == "__main__":
    unittest.main()
