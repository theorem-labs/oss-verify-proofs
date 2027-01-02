"""The REv2 Command of each action that a Buck2 build ran on the build service, read back from the service's CAS.

Buck2's aquery prints no action's environment, and its event log and `buck2 log what-ran` give a remote action's
digest and nothing of its Command. So commands(project, digests) takes, in the build's own tree and so on its own
instance, each Action by its digest and then its Command, as `cas_artifact` outputs of a planted package, and reads
from the Command the arguments, the environment and the platform properties that the service ran the action with.
project is a make_rule_records.Project or alike: its tree, plant(files), session() and buck2(args, **subprocess
options).
"""
import json
from pathlib import Path

PACKAGE = "rev2_blobs"
DEFS = """\
load("@toolchains//rocq:defs.bzl", "stored_blob")

def _blob_impl(ctx):
    sha256, size = ctx.attrs.digest.split(":")
    return [DefaultInfo(default_output = stored_blob(ctx.actions, ctx.label.name, sha256, int(size)))]

# The CAS blob of `digest`, <sha256>:<size>.
blob = rule(impl = _blob_impl, attrs = {"digest": attrs.string()})
"""


def _varint(data, i):
    value = shift = 0
    while True:
        byte = data[i]
        i += 1
        value |= (byte & 0x7F) << shift
        if byte < 0x80:
            return value, i
        shift += 7


def fields(data):
    """Each (field number, value) of a protobuf message's bytes: an int, or the bytes of a length-delimited field or
    of a fixed-width one."""
    out, i = [], 0
    while i < len(data):
        key, i = _varint(data, i)
        number, wire = key >> 3, key & 7
        if wire == 0:
            value, i = _varint(data, i)
        elif wire == 2:
            size, i = _varint(data, i)
            value, i = data[i:i + size], i + size
        elif wire in (1, 5):
            width = 8 if wire == 1 else 4
            value, i = data[i:i + width], i + width
        else:
            raise ValueError("a protobuf field of wire type %d" % wire)
        out.append((number, value))
    return out


def _pairs(data, number):
    """{name: value} of the repeated name/value messages of field number (an EnvironmentVariable or a Property)."""
    out = {}
    for n, value in fields(data):
        if n == number:
            pair = dict(fields(value))
            out[pair.get(1, b"").decode()] = pair.get(2, b"").decode()
    return out


def command_digest(action):
    """The digest, <sha256>:<size>, of the Command of an Action's bytes (field 1, a Digest)."""
    digest = dict(fields(dict(fields(action))[1]))
    return "%s:%d" % (digest[1].decode(), digest.get(2, 0))


def command(data):
    """The arguments, the environment and the platform properties of a Command's bytes (fields 1, 2 and 5)."""
    platform = dict(fields(data)).get(5, b"")
    return {"arguments": [value.decode() for n, value in fields(data) if n == 1], "env": _pairs(data, 2),
            "platform": _pairs(platform, 1)}


def _fetch(project, digests):
    """{digest: the blob's bytes} of each digest, built as an output of the planted package in project's tree."""
    names = {"b%d" % i: d for i, d in enumerate(sorted(set(digests)))}
    project.plant({PACKAGE + "/defs.bzl": DEFS, PACKAGE + "/BUCK": 'load(":defs.bzl", "blob")\n\n' + "".join(
        "blob(name = %s, digest = %s)\n" % (json.dumps(n), json.dumps(d)) for n, d in names.items())})
    with project.session():
        run = project.buck2(["build", "--remote-only", "--materializations", "all", "--show-full-output",
                             *("//%s:%s" % (PACKAGE, n) for n in names)], capture_output=True, text=True)
    if run.returncode != 0:
        raise RuntimeError("the build of the CAS blobs exited %d: %s" % (run.returncode, run.stderr[-2000:]))
    out = {}
    for line in run.stdout.splitlines():
        label, _, path = line.partition(" ")
        name = label.rpartition(":")[2]
        if name in names:
            out[names[name]] = (Path(project.tree) / path).read_bytes()
    missing = sorted(set(names.values()) - set(out))
    if missing:
        raise RuntimeError("the build of the CAS blobs gave no output of %s" % ", ".join(missing))
    return out


def commands(project, digests):
    """{action digest: command(its Command)} of each action digest, from the CAS of project's instance."""
    actions = _fetch(project, digests)
    of = {d: command_digest(a) for d, a in actions.items()}
    blobs = _fetch(project, of.values())
    return {d: command(blobs[c]) for d, c in of.items()}
