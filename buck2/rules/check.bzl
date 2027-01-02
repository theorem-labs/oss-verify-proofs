"""A check as a build action whose output records its result.

The action runs the check's command on the build service with the check's declared inputs alone,
and passes when the command exits 0. Its output, `<name>.pass`, is written only then, so the action
cache holds a check's pass as it holds a compile's output, keyed by every input, and a run whose
inputs did not change takes the pass from the cache. The output's bytes are fixed, so a check whose
messages differ from run to run, such as a time, still gives the same output on every build. What
the command prints stays in the action's own stdout and stderr: Buck2 prints them when the check
fails, and the service stores no result of a failed action.
"""

load("@root//buck2/platforms:defs.bzl", "IN_IMAGE", "shared_env")
load("@root//buck2/rules:run_inputs.bzl", "PerRunInfo")

# What each rule of a check holds beside its own attributes: what a build of its target must hold, one action of the
# check's category. CI asks Buck2 for each target that holds `_must_hold` and fails a build whose log lacks an action
# of it, since an action that Buck2 never began leaves no other trace.
CHECK_ATTRS = {"_must_hold": attrs.default_only(attrs.string(default = "check:1"))}

# The mark of a rule whose targets a pull request leaves out. Alone, it is for a rule that has no one `check`:
# CHECK_ATTRS there would fail each merge group for an action that the target never has.
PER_RUN_MARK = {
    "_per_run": attrs.default_only(attrs.string(default = "each")),
    "per_run": attrs.list(attrs.dep(providers = [PerRunInfo])),
}

PER_RUN_ATTRS = CHECK_ATTRS | PER_RUN_MARK

def _place(artifact: Artifact | OutputArtifact) -> OutputArtifact:
    """Where an action writes artifact. The body of a dynamic action is given that place, and no artifact."""
    return artifact if isinstance(artifact, OutputArtifact) else artifact.as_output()

def mapped_run(actions, command: cmd_args, inputs: dict[str, Artifact],
               outputs: dict[str, Artifact | OutputArtifact], category: str, identifier: [str, None] = None,
               timeout_seconds: [int, None] = None):
    """An action that finds each of inputs, {path: artifact}, at its path and writes each of outputs at its own. Its key
    then holds no name of a target, so two targets with equal files share one result. A path names what the action does
    with the file and never whose it is. Buck2 refuses an artifact of command that has no path here."""
    actions.run(
        cmd_args(command, hidden = inputs.values()),
        env = shared_env(),
        artifact_paths = [(artifact, path) for path, artifact in inputs.items()] +
                         [(_place(artifact), path) for path, artifact in outputs.items()],
        category = category,
        identifier = identifier,
        timeout_seconds = timeout_seconds,
    )

def check_action(actions, marker: Artifact | OutputArtifact, command: cmd_args,
                 inputs: [dict[str, Artifact], None] = None, outputs: dict[str, Artifact | OutputArtifact] = {},
                 timeout_seconds: [int, None] = None):
    """The action that writes marker when `command` exits 0. With inputs it is a mapped_run, whose outputs are also what
    the check writes beside its marker."""
    run = cmd_args("/bin/sh", "-c", 'pass=$1; shift; "$@" && echo pass >"$pass"', "check", _place(marker), command)
    if inputs != None:
        mapped_run(actions, run, inputs, {"out/pass": marker} | outputs, category = "check",
                   timeout_seconds = timeout_seconds)
    elif timeout_seconds != None:
        actions.run(run, env = shared_env(), category = "check", timeout_seconds = timeout_seconds)
    else:
        actions.run(run, env = shared_env(), category = "check")

def run_check(ctx: AnalysisContext, command: cmd_args, timeout_seconds: [int, None] = None) -> list[Provider]:
    """The check action of the rule's target: `command` must exit 0. Its platform must have /bin/sh, as the shared
    pool's image does, whose environment (shared_env) it takes. The rule holds CHECK_ATTRS."""
    if getattr(ctx.attrs, "_must_hold", None) != "check:1":
        fail("{}: its rule holds no CHECK_ATTRS, so CI would not miss its check".format(ctx.label))
    marker = ctx.actions.declare_output(ctx.label.name + ".pass")
    check_action(ctx.actions, marker, command, timeout_seconds = timeout_seconds)
    return [DefaultInfo(default_output = marker)]

def _check_impl(ctx: AnalysisContext) -> list[Provider]:
    return run_check(ctx, cmd_args(ctx.attrs.command, hidden = ctx.attrs.srcs))

_check = rule(
    impl = _check_impl,
    attrs = {
        "command": attrs.list(attrs.arg(), doc = "The check's command and its arguments, run from the root of the tree; $(location) names an input."),
        "srcs": attrs.list(attrs.source(), default = [], doc = "The files the command reads, at their paths in the tree."),
    } | CHECK_ATTRS,
)

def check(name, command, srcs = [], **kwargs):
    """A check of `command` over `srcs`, run through the /bin/sh of the shared pool's image (buck2/platforms/defs.bzl, IN_IMAGE)."""
    _check(
        name = name,
        command = command,
        srcs = srcs,
        exec_compatible_with = IN_IMAGE,
        **kwargs
    )

def _checks_impl(ctx: AnalysisContext) -> list[Provider]:
    return [DefaultInfo(default_outputs = [file for dep in ctx.attrs.srcs for file in dep[DefaultInfo].default_outputs])]

checks = rule(impl = _checks_impl, attrs = {"srcs": attrs.list(attrs.dep())})
