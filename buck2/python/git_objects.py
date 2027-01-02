"""The one reader of an archive of fixed commits, which buck2/internal/ci/commit_archive.py writes: in object-id
order, for each object the line `<id> <type> <size>` and then its raw content. lay checks each object from each
commit id down, as git checks a fetch, and writes the objects as a bare repository, so that a case's own git
commands run there over those objects and no other. run_test.py loads this file by path from beside itself."""

import hashlib
import itertools
import os
import re
import struct
import subprocess
import zlib

WALKS = ("commit",)

_HEX40 = re.compile(r"[0-9a-f]{40}")
_LINE = re.compile(rb"([0-9a-f]{40}) (commit|tree|blob|tag) ([0-9]+)")
_REF = re.compile(r"refs/(?:[A-Za-z0-9_][A-Za-z0-9_.-]*/)*[A-Za-z0-9_][A-Za-z0-9_.-]*")
_TREE = b"40000"
_GITLINK = b"160000"
# Each type's number in a pack's object header (gitformat-pack(5)).
_PACK_TYPES = {"commit": 1, "tree": 2, "blob": 3, "tag": 4}
# The first pack offset that an index of version 2 gives in its table of 8-byte offsets rather than in the 4-byte one.
_LARGE_OFFSET = 1 << 31


class ObjectMismatch(Exception):
    """An object that the check from the commit ids down refuses, named with its path in the tree and its commit."""


def _parse(archive: bytes) -> dict[str, tuple[str, bytes]]:
    objects, at, last = {}, 0, ""
    while at < len(archive):
        end = archive.find(b"\n", at)
        line = _LINE.fullmatch(archive[at:end]) if end >= 0 else None
        if line is None:
            raise ObjectMismatch("the archive's line at byte %d is not `<id> <type> <size>`: %r"
                                 % (at, archive[at:at + 100]))
        oid, size = line.group(1).decode(), int(line.group(3))
        if oid <= last:
            raise ObjectMismatch("object %s comes after %s: the archive is not in id order, each object once"
                                 % (oid, last))
        content = archive[end + 1:end + 1 + size]
        if len(content) != size:
            raise ObjectMismatch("object %s: the archive ends inside its content" % oid)
        objects[oid] = (line.group(2).decode(), content)
        last, at = oid, end + 1 + size
    return objects


def _header(content: bytes) -> tuple[str, list[str]]:
    """A commit's root tree and its parents."""
    tree, parents = "", []
    for line in content.split(b"\n"):
        if not line:
            break
        key, _, value = line.partition(b" ")
        if key == b"tree":
            tree = value.decode()
        elif key == b"parent":
            parents.append(value.decode())
    return tree, parents


def _entries(content: bytes) -> list[tuple[str, bytes, str]]:
    """A tree's entries: each name, mode and object id."""
    entries, at = [], 0
    while at < len(content):
        space = content.index(b" ", at)
        nul = content.index(b"\0", space)
        entries.append((content[space + 1:nul].decode("utf-8", "surrogateescape"), content[at:space],
                        content[nul + 1:nul + 21].hex()))
        at = nul + 21
    return entries


def _is_commit(objects: dict, oid: str) -> bool:
    return objects.get(oid, ("",))[0] == "commit"


def _walk(objects: dict, row: tuple[str, str]) -> list[str]:
    """The commits of row's walk from row's commit, which the archive must hold exactly."""
    start, walk = row
    if walk not in WALKS:
        raise ValueError("walk '%s' is not one of %s" % (walk, ", ".join(WALKS)))
    if not _is_commit(objects, start):
        raise ObjectMismatch("commit %s, the commit of the walk %s: the archive does not hold it" % (start, walk))
    extra = sorted(set(oid for oid, (kind, _) in objects.items() if kind == "commit") - {start})
    if extra:
        raise ObjectMismatch("commit %s: the archive holds it, and it is no commit of the walk %s from %s"
                             % (extra[0], walk, start))
    return [start]


def _verify(objects: dict, oid: str, kind: str, path: str, commit: str) -> None:
    held, content = objects[oid]
    where = "%s at %s of commit %s" % (oid, path or "the root", commit)
    if held != kind:
        raise ObjectMismatch("%s: the archive gives a %s where its parent names a %s" % (where, held, kind))
    digest = hashlib.sha1(b"%s %d\0" % (held.encode(), len(content)) + content).hexdigest()
    if digest != oid:
        raise ObjectMismatch("%s %s: its content hashes to %s, not to the id that its line and its parent give"
                             % (kind, where, digest))


def _check(objects: dict, commits: list[str]) -> dict[str, str | None]:
    """Check each object from each commit down; give each commit's first parent."""
    reached, first_parents = set(commits), {}
    for commit in commits:
        _verify(objects, commit, "commit", "the commit itself", commit)
        root, parents = _header(objects[commit][1])
        first_parents[commit] = parents[0] if parents else None
        if root not in objects:
            raise ObjectMismatch("tree %s, the root tree of commit %s: the archive does not hold it" % (root, commit))
        stack = [(root, "tree", "")]
        while stack:
            oid, kind, path = stack.pop()
            if oid in reached:
                continue
            _verify(objects, oid, kind, path, commit)
            reached.add(oid)
            if kind == "tree":
                stack.extend((child, "tree" if mode == _TREE else "blob", path + "/" + name if path else name)
                             for name, mode, child in _entries(objects[oid][1])
                             if mode != _GITLINK and child in objects)
    unreached = sorted(set(objects) - reached)
    if unreached:
        oid = unreached[0]
        raise ObjectMismatch("%s %s: no walk from the commits %s through the trees that the archive holds reaches it, "
                             "so it has no path in their trees" % (objects[oid][0], oid, ", ".join(sorted(commits))))
    return first_parents


def _write(path: str, data: bytes) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(data)


def _write_pack(folder: str, objects: dict[str, tuple[str, bytes]]) -> None:
    """objects as one pack in folder with its index, both of version 2 and named by the pack's checksum, as git writes
    them: each object whole, none a delta of another, in id order."""
    names = sorted(objects)
    checksum, crcs, offsets = hashlib.sha1(), [], []
    part = os.path.join(folder, "tmp_pack")
    with open(part, "wb") as f:
        def put(data: bytes) -> None:
            f.write(data)
            checksum.update(data)
        put(b"PACK" + struct.pack(">II", 2, len(names)))
        at = 12
        for oid in names:
            kind, content = objects[oid]
            size = len(content)
            header, byte, size = bytearray(), _PACK_TYPES[kind] << 4 | size & 15, size >> 4
            while size:
                header.append(byte | 128)
                byte, size = size & 127, size >> 7
            header.append(byte)
            # Stored (level 0), not compressed: the repository serves one action, and compressing a history archive
            # of about 1 GB costs more time than writing its bytes whole.
            data = zlib.compress(content, 0)
            put(header)
            put(data)
            crcs.append(zlib.crc32(data, zlib.crc32(header)))
            offsets.append(at)
            at += len(header) + len(data)
        pack = checksum.digest()
        f.write(pack)
    counts = [0] * 256
    for oid in names:
        counts[int(oid[:2], 16)] += 1
    small, large = [], []
    for at in offsets:
        if at < _LARGE_OFFSET:
            small.append(at)
        else:
            small.append(1 << 31 | len(large))
            large.append(at)
    index = b"".join((b"\377tOc", struct.pack(">I", 2), struct.pack(">256I", *itertools.accumulate(counts)),
                      bytes.fromhex("".join(names)), struct.pack(">%dI" % len(crcs), *crcs),
                      struct.pack(">%dI" % len(small), *small), struct.pack(">%dQ" % len(large), *large), pack))
    stem = os.path.join(folder, "pack-" + pack.hex())
    os.rename(part, stem + ".pack")
    _write(stem + ".idx", index + hashlib.sha1(index).digest())


def lay(archive: bytes, dest: str, row: tuple[str, str] | None, refs: dict[str, str] | None = None,
        beside: bytes | None = None) -> None:
    """Check archive's objects and write them as a bare repository at dest.

    beside, where given, is another archive laid with archive as one: what follows says of archive holds of the two
    together, and an object that both hold must have the same type and content in each, else ObjectMismatch names it.

    Each object's content must hash to its id; each commit must be present, with its root tree, and each object that
    a walk from there through the trees that the archive holds reaches must be the one its parent names, and every
    object must be reached so; ObjectMismatch names the object, its path and the commit where one is not. row is
    the caller's (commit, walk), whose commits the archive's commit objects must be exactly; None takes every commit
    object of the archive. An object the archive does not hold is left out: a git command that reads it fails.

    The repository has every object in one pack; a `shallow` file naming each commit whose first parent the archive
    does not hold but for one that a refs/replace/ ref of refs replaces, only where there is one; a tag
    refs/tags/c-<commit> for each commit; and each ref of refs as given, HEAD as a detached HEAD."""
    objects = _parse(archive)
    if beside is not None:
        held = _parse(beside)
        for oid, entry in objects.items():
            if held.setdefault(oid, entry) != entry:
                raise ObjectMismatch("object %s: the archive and the one beside it give it two contents" % oid)
        objects = held
    commits = sorted(oid for oid, (kind, _) in objects.items() if kind == "commit") if row is None \
        else _walk(objects, row)
    first_parents = _check(objects, commits)
    refs = dict(refs or {})
    for name, oid in refs.items():
        if not ((name == "HEAD" or _REF.fullmatch(name)) and ".." not in name and not name.endswith(".lock")):
            raise ValueError("ref '%s' is not HEAD or a ref name under refs/" % name)
        if not _HEX40.fullmatch(oid):
            raise ValueError("ref %s names '%s', which is no object id" % (name, oid))
    replaced = {name[len("refs/replace/"):] for name in refs if name.startswith("refs/replace/")}
    boundaries = sorted(commit for commit, parent in first_parents.items()
                        if parent is not None and parent not in first_parents and commit not in replaced)
    # The pack and the refs below are written by hand as SHA-1 objects and files refs, whatever the box's defaults for
    # a new repository.
    subprocess.run(["git", "init", "--bare", "-q", "--template=", dest], check=True, capture_output=True,
                   env={**os.environ, "GIT_DEFAULT_HASH": "sha1", "GIT_DEFAULT_REF_FORMAT": "files"})
    _write_pack(os.path.join(dest, "objects", "pack"), objects)
    # An empty shallow file still makes git call the repository shallow.
    if boundaries:
        _write(os.path.join(dest, "shallow"), "".join(c + "\n" for c in boundaries).encode())
    for name, oid in {**{"refs/tags/c-" + c: c for c in commits}, **refs}.items():
        _write(os.path.join(dest, *name.split("/")), (oid + "\n").encode())
