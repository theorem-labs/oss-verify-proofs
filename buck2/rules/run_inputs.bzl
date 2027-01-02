"""Stored files selected before the build, with changing inputs identified for their consumers."""

load("@toolchains//rocq:defs.bzl", "stored_blob")

PerRunInfo = provider(fields = {"files": provider_field(list[Artifact])})
RunInputMapInfo = provider(fields = {
    "files": provider_field(dict[str, Artifact]),
    "name": provider_field(str),
})

def stored_file(actions, label, sha256s: list[str], path: str, digest: str, size: int, is_executable = False) -> Artifact:
    """The stored file of digest and size, at path, for the target label whose attribute sha256s is sha256s. CI finds the
    targets that wait for a file which the store lacks by that attribute alone: a target that left the file out of it
    would start without it, and fail a correct change."""
    if digest not in sha256s:
        fail("{}: it takes the stored file {} ({}), which its attribute sha256s does not name".format(label, path, digest))
    return stored_blob(actions, path, digest, size, is_executable = is_executable)

def stored(ctx: AnalysisContext, path: str, digest: str, size: int) -> Artifact:
    """stored_file for the target of ctx."""
    return stored_file(ctx.actions, ctx.label, ctx.attrs.sha256s, path, digest, size)

def _run_inputs_impl(ctx: AnalysisContext) -> list[Provider]:
    blobs, files = {}, {}
    for name, value in ctx.attrs.values.items():
        digest, _, size = value.partition(":")
        if value not in blobs:
            blobs[value] = stored(ctx, "run-inputs/" + digest, digest, int(size))
        files[name] = blobs[value]
    if ctx.attrs.date:
        files["date"] = ctx.actions.write("date", ctx.attrs.date + "\n")

    def providers(items):
        return [DefaultInfo(default_outputs = items)] + ([PerRunInfo(files = items)] if ctx.attrs.per_run else [])

    return [DefaultInfo(default_outputs = list(files.values()),
                        sub_targets = {name: providers([file]) for name, file in files.items()})] + (
        [PerRunInfo(files = list(files.values()))] if ctx.attrs.per_run else [])

_run_inputs = rule(impl = _run_inputs_impl, attrs = {
    "values": attrs.dict(attrs.string(), attrs.string()),
    "per_run": attrs.bool(),
    "date": attrs.string(),
    "sha256s": attrs.list(attrs.string()),
})

def run_inputs(name, values, per_run = False, date = False):
    pins = {key: read_config("ossv_run_inputs", row, "") for key, row in values.items()}
    for key, value in pins.items():
        if value:
            digest, separator, size = value.partition(":")
            if len(digest) != 64 or digest.strip("0123456789abcdef") or not separator or not size or size.strip("0123456789"):
                fail("{}: {} is no <sha256>:<size>: {}".format(name, values[key], value))
    run_date = read_config("ossv", "run_date", "") if date else ""
    unset = [values[key] for key in pins if not pins[key]]
    if date and not run_date:
        unset.append("ossv.run_date")
    if unset:
        native.constraint_setting(name = name + ".run_inputs")
        for row in unset:
            native.constraint_value(name = name + "." + row + ".unset",
                                    constraint_setting = ":" + name + ".run_inputs")
    _run_inputs(name = name, values = {k: v for k, v in pins.items() if v},
                per_run = per_run, date = run_date,
                sha256s = sorted({v.partition(":")[0]: True for v in pins.values() if v}),
                target_compatible_with = [":" + name + "." + row + ".unset" for row in unset],
                visibility = ["PUBLIC"])

def _run_input_map_impl(ctx: AnalysisContext) -> list[Provider]:
    if not ctx.attrs.supplied:
        fail("run input map {} has no value of this run".format(ctx.label))
    blobs, files = {}, {}
    for key, value in ctx.attrs.values.items():
        digest, _, size = value.partition(":")
        if value not in blobs:
            blobs[value] = stored(ctx, "run-inputs/" + digest, digest, int(size))
        files[key] = blobs[value]
    return [
        DefaultInfo(default_outputs = list(files.values()),
                    sub_targets = {key: [DefaultInfo(default_output = file)] for key, file in files.items()}),
        RunInputMapInfo(files = files, name = str(ctx.label)),
    ]

ossv_py_run_input_map = rule(impl = _run_input_map_impl, attrs = {
    "values": attrs.dict(attrs.string(), attrs.string()),
    "supplied": attrs.bool(),
    "sha256s": attrs.list(attrs.string()),
})

def run_input_map(name):
    """One map: old_files uses unit/part or rest/part; public_proofs uses the project name."""
    reader = read_config("ossv_run_inputs", "reader", "") == "stage3"
    text = read_config("ossv_run_maps", name) if reader else None
    values = json.decode(text) if text != None else {}
    if type(values) != "dict":
        fail("{}: run input map is no object".format(name))
    for key, value in values.items():
        if not key or " " in key or "\t" in key or "\r" in key or "\n" in key or "=" in key or type(value) != "string":
            fail("{}: invalid map entry {}".format(name, key))
        digest, separator, size = value.partition(":")
        if len(digest) != 64 or digest.strip("0123456789abcdef") or not separator or not size or size.strip("0123456789"):
            fail("{}: {} is no <sha256>:<size>: {}".format(name, key, value))
    incompatible = []
    if not reader:
        native.constraint_setting(name = name + ".run_inputs")
        native.constraint_value(name = name + ".reader.unset", constraint_setting = ":" + name + ".run_inputs")
        incompatible = [":" + name + ".reader.unset"]
    ossv_py_run_input_map(name = name, values = values, supplied = text != None,
                         sha256s = sorted({v.partition(":")[0]: True for v in values.values()}),
                         target_compatible_with = incompatible, visibility = ["PUBLIC"])

def run_inputs_equal(first, second):
    a = read_config("ossv_run_inputs", first, "")
    b = read_config("ossv_run_inputs", second, "")
    return bool(a and b and a == b)

def run_input_map_keys(name):
    """The keys of a map, for a macro that declares one target for each; none where the run gives no map. A package
    must load there too, since another build of the run can want its other targets. So one target that every reader of
    these files needs takes the map itself as a dependency: with no value the map's own target refuses it."""
    if read_config("ossv_run_inputs", "reader", "") != "stage3":
        return []
    text = read_config("ossv_run_maps", name)
    return sorted(json.decode(text)) if text != None else []

def run_input_map_file(dep, key):
    info = dep[RunInputMapInfo]
    if key not in info.files:
        fail("{}: run input map has no entry {}".format(info.name, key))
    return info.files[key]
