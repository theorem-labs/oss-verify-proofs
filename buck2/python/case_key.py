"""The key of a test case by which gen.py sorts a file's cases and bounds its parts, and by which select_cases.py keeps
a part's cases, so that both sides read one order. It imports no pytest, since gen.py runs where pytest is absent."""

import hashlib
import re

HASHED = re.compile(r"#[0-9a-f]{8}")


def case_key(nodeid):
    """nodeid in the form of dev/stream's timing table (its ci/leg_share.py's case_id) less the `@<xdist group>`: the
    text in its brackets as `#<the first 8 hex digits of its sha256>`. The table's own ids are keys already, so text that
    is such a hash stays as it is; an id with no brackets and no group is its own key."""
    head, at, group = nodeid.rpartition("@")
    if at and group and "]" not in group and "::" not in group:
        nodeid = head
    path, sep, rest = nodeid.partition("::")
    name, bracket, params = rest.partition("[")
    if bracket and params.endswith("]") and not HASHED.fullmatch(params[:-1]):
        rest = "%s[#%s]" % (name, hashlib.sha256(params[:-1].encode("utf-8")).hexdigest()[:8])
    return path + sep + rest
