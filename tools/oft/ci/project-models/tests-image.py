"""tests-image.py ROOT BEFORE LISTED | tests-image.py --image REPO REV | tests-image.py --name: the test image's one pin,
tests_image in [ossv_platforms] of Buck2's local configuration (the file .buckconfig with the suffix .local at the root),
read from a commit's tree (.github/workflows/images.yml's header), and the place of shared_image, the image of the
shared pool's actions, in the same section.  This docstring is the one statement of what the reader reads and refuses;
the workflows, the scripts and the documents that call it point here.

ROOT BEFORE LISTED is model-projects.py's form: ROOT the git repository whose HEAD is the change, BEFORE the commit to
compare it with ("" for none) and LISTED the file of changed paths ("" for none: the file is compared whatever
changed).  It prints two lines.  tests_repin=true where HEAD's value differs from BEFORE's (a file BEFORE lacks, or no
BEFORE, gives "" to compare with), and false where they are one or LISTED does not list the file.  tests_image= the
image of the test image's package that HEAD's value names by digest, or nothing, as before its first pin.  It refuses
a move to a value that names no such image, so that a pin removed, or its file deleted, is never read as no pin.
pr.yml's reach step runs the base's copy, and release-check.yml's lps_pin step the pushed commit's, each with the
BEFORE and LISTED it gives model-projects.py; where the base has no copy, the reach step reads the file's text itself
(its block "the test image's pin").  --image REPO REV prints REV's image alone, for images.yml's verify-pins.  Either
form refuses a value that names the package with another scheme than Buck2's docker, by tag or by no digest.  --name
prints the package, NAME, for images.yml's name step and verify-pins' message.

The file is read from git, never from a checkout: `git ls-tree` answers from the commit's trees, which a blobless
clone holds, whether the file is there, and only then is its blob read, which there is a lazy fetch.  Its lines are
read as Buck2's parser reads them (legacy_configs/parser.rs, parse_lines; records), each record with its line's
number.  Each of these exits 1 with an ::error:: line, so that no caller takes a failed fetch for a file with no pin,
nor this file's value for the one Buck2 takes:
  - a failed read, a file that is no regular file (git mode 100644 or 100755) and a file that is not UTF-8 text;
  - an include line, <file:...> or <?file:...>, naming each: Buck2 reads an included file's keys as the including
    file's, and tests_image is read from this file alone;
  - tests_image under any section but [ossv_platforms], or before every section, naming each line, as stage 1's guard
    allows the key in [ossv_platforms] alone: a name with blanks inside its brackets, such as [ ossv_platforms ], is
    another section, as the guard and the pinned Buck2 (parse_section_marker) both read it untrimmed;
  - a second tests_image line of [ossv_platforms], whole, split by a backslash or in a second block of the section,
    naming every tests_image line of the section: one value is the pin.

ROOT BEFORE LISTED also reads shared_image, at HEAD alone, over each file that Buck2 reads the root's configuration
from: each file under .buckconfig.d/, .buckconfig and the local file, with each file that one of them includes, named
from the including file's folder (shared_at).  Buck2 takes a key's last value over them all, so one line of the local
file's [ossv_platforms] may set it.  Each other line that sets it, both lines where that section sets it twice, each
include line of the local file, and an include that names no path inside the tree are refused, naming the file and the
line, and so is a file that cannot be read as above or that lies under a symbolic link.  A tree that sets the key
nowhere passes, as a release does, which has no local file, and so does a change that removes the key.  The value is
neither printed nor judged.  --image leaves the key unread: the clone of images.yml's verify-pins holds the blob of the
local file alone, and no credential to fetch another.

It sits in the project-models action's folder because keys.NOT_THE_CHECKER leaves that folder out whole: no check
opens this script, and a change to it moves no unit's key.
"""
import collections
import os
import posixpath
import re
import subprocess
import sys

# The file's name in two parts, and the scheme apart from its image: lint reads the whole name as a private host name,
# and a scheme with its image as a link.
LOCAL = ".buckconfig" ".local"
SECTION, KEY = "[ossv_platforms]", "tests_image"
# The root's other configuration files, and the key that is read over them all
ROOT_FILE, FOLDER, SHARED = ".buckconfig", ".buckconfig.d", "shared_image"
# Rust's str::trim, which Buck2 applies to each line, key and value: the characters of Unicode's White_Space property.
WHITESPACE = "\t\n\v\f\r \x85\xa0\u1680" + "".join(map(chr, range(0x2000, 0x200B))) + "\u2028\u2029\u202f\u205f\u3000"
# Buck2's include, which it finds anywhere in a line that is neither a section nor a key
INCLUDE = re.compile(r"<(\?)?file:(.+)>")
SCHEME = "docker"
NAME = "ghcr.io/theorem-labs/oss-verify-tests"
DIGEST = re.compile(re.escape(NAME) + r"@sha256:[0-9a-f]{64}")
PINNED = SCHEME + ":" + "//" + NAME + "@sha256:<64 hex digits>"
# a value's scheme, as a URL writes one
SCHEMED = re.compile(r"([a-z][a-z0-9+.-]*)://(.*)", re.S)


class Refused(Exception):
    """The pin cannot be read, or names the package in a form that no check takes, or shared_image is set out of its
    place."""


def git(repo, *args):
    # git reads the path :/x of a commit as x unless told that paths are literal, and then lists no file there
    return subprocess.run(["git", "--literal-pathspecs", "-C", repo, *args], capture_output=True)


def entries(repo, rev, option, *paths):
    """What `git ls-tree OPTION` lists at rev for paths, the last of them the one asked for: {path: (its git mode, its
    kind, its object's id)}."""
    listed = git(repo, "ls-tree", "-z", option, rev, "--", *paths)
    if listed.returncode:
        raise Refused("git ls-tree cannot list %s at %s: %s" % (paths[-1], rev, listed.stderr.decode(errors="replace")))
    split = (entry.split(b"\t", 1) for entry in listed.stdout.split(b"\0")[:-1])
    return {os.fsdecode(path): tuple(about.decode().split()) for about, path in split}


def text_at(repo, rev, path=LOCAL):
    """The text of the file path at rev, or "" where rev's tree has no such path."""
    parts = path.split("/")
    folders = ["/".join(parts[:end]) for end in range(1, len(parts))]
    found = entries(repo, rev, "-t", *folders, path)
    for folder in folders:
        # git lists nothing under a link, where a checkout holds the link's target
        if folder in found and found[folder][1] != "tree":
            raise Refused("%s at %s is under %s, which is no folder (git mode %s)" % (path, rev, folder,
                                                                                      found[folder][0]))
    if path not in found:
        return ""
    mode, kind, blob = found[path]
    if kind != "blob" or mode not in ("100644", "100755"):
        raise Refused("%s at %s is no regular file (git mode %s)" % (path, rev, mode))
    read = git(repo, "cat-file", "blob", blob)
    if read.returncode:
        raise Refused("%s at %s cannot be read, its blob %s neither in the clone nor fetched: %s"
                      % (path, rev, blob, read.stderr.decode(errors="replace").strip()))
    try:
        return read.stdout.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused("%s at %s is not UTF-8 text" % (path, rev)) from None


# One line of the file as Buck2's parser reads it: the number of its first line, the line as joined, the section it is
# in (None before every section, and after a section line with no closing ]), and its key and value where it has them.
Record = collections.namedtuple("Record", "number line section key value")


def comment(line):
    return line.startswith(("#", ";"))


def records(text):
    """The file's records: each line of the file (split at newline alone) trimmed, a line that ends in a backslash and
    is no comment joined to the next, then blank lines and comments dropped; a section line opens with [ and closes
    with ] before any ` #` comment, the name between them untrimmed; any other line with = is a key line, `key =
    value`, both trimmed."""
    lines = text.split("\n")
    if text.endswith("\n"):
        lines.pop()
    joined = []
    for number, line in enumerate((line.strip(WHITESPACE) for line in lines), start=1):
        if joined and joined[-1][1].endswith("\\") and not comment(joined[-1][1]):
            first, previous = joined[-1]
            joined[-1] = (first, previous[:-1] + ("" if comment(line) else line))
        else:
            joined.append((number, line))
    out, section = [], None
    for number, line in joined:
        if not line or comment(line):
            continue
        key = value = None
        if line.startswith("["):
            body = line.split(" #", 1)[0]
            section = body if body.endswith("]") else None
        elif "=" in line:
            key, value = (part.strip(WHITESPACE) for part in line.split("=", 1))
        out.append(Record(number, line, section, key, value))
    return out


def included(record):
    """The path that the record names where it is an include line, else None."""
    if record.key is not None or record.line.startswith("["):
        return None
    m = INCLUDE.search(record.line)
    return m and m.group(2)


def value_of(text):
    """tests_image of SECTION in text, as Buck2 reads a key, or "" for none; the module's docstring gives what it
    refuses, and each refusal names its records."""
    rows = records(text)
    includes = [r for r in rows if included(r)]
    if includes:
        raise Refused("%s has the include %s: Buck2 takes the included file's keys as this file's, and the test "
                      "image's pin is read from this file alone"
                      % (LOCAL, "; ".join("line %d, %s" % (r.number, r.line) for r in includes)))
    elsewhere = [r for r in rows if r.key == KEY and r.section != SECTION]
    if elsewhere:
        raise Refused("%s sets %s outside %s, %s: only %s may set it, as the pin is read there alone"
                      % (LOCAL, KEY, SECTION, "; ".join("line %d, %s, under %s" % (r.number, r.line,
                                                                                  r.section or "no section")
                                                        for r in elsewhere), SECTION))
    pins = [r for r in rows if r.key == KEY and r.section == SECTION]
    if len(pins) > 1:
        raise Refused("%s sets %s of %s %d times, %s: one value is the pin"
                      % (LOCAL, KEY, SECTION, len(pins), "; ".join("line %d, %s" % (r.number, r.line) for r in pins)))
    return pins[0].value if pins else ""


def shared_at(repo, rev):
    """shared_image of SECTION at rev, as Buck2 reads a key over the root's configuration files, or None where no line
    sets it; the module's docstring gives what it refuses, and the refusal names each line."""
    files = [(path, None) for path in (*entries(repo, rev, "-r", FOLDER), ROOT_FILE, LOCAL)]
    home, astray, followed = [], [], set()
    # each include line adds its file here, once, so that a cycle of includes ends
    for path, by in files:
        for r in records(text_at(repo, rev, path)):
            line = "%s line %d, %s" % (path, r.number, r.line)
            target = included(r)
            if target:
                file = posixpath.normpath(posixpath.join(posixpath.dirname(path), target))
                if file == ".." or file.startswith(("/", "../")):
                    raise Refused("%s, names no file of the commit's tree" % line)
                if path == LOCAL and not by:
                    astray.append("%s, an include line" % line)
                if file not in followed:
                    followed.add(file)
                    files.append((file, path))
            elif r.key == SHARED and by:
                astray.append("%s, in a file that %s includes" % (line, by))
            elif r.key == SHARED and (path, r.section) == (LOCAL, SECTION):
                home.append(r)
            elif r.key == SHARED:
                astray.append("%s, under %s" % (line, r.section or "no section"))
    if len(home) > 1:
        astray += ["%s line %d, %s, under %s" % (LOCAL, r.number, r.line, SECTION) for r in home]
    if astray:
        raise Refused("%s may be set only on one line of %s in %s, which includes no file, but: %s"
                      % (SHARED, SECTION, LOCAL, "; ".join(astray)))
    return home[0].value if home else None


def image_of(value):
    """The test image value names, NAME@sha256:<64 hex>, or "" where it names no image of NAME."""
    m = SCHEMED.fullmatch(value)
    scheme, image = (m.group(1), m.group(2)) if m else ("", value)
    if image != NAME and not image.startswith((NAME + "@", NAME + ":")):
        return ""
    if scheme != SCHEME or not DIGEST.fullmatch(image):
        raise Refused("%s of %s in %s must name the test image by one digest, %s, not %r"
                      % (KEY, SECTION, LOCAL, PINNED, value))
    return image


def listed_here(listed):
    """Whether LISTED, the file of changed paths, is "" or lists the file, as git lists a path."""
    if not listed:
        return True
    try:
        with open(listed, encoding="utf-8", errors="surrogateescape") as f:
            return LOCAL in f.read().split("\n")
    except OSError as e:
        raise Refused("the list of changed paths %s cannot be read: %s" % (listed, e)) from None


def move(root, before, listed):
    """The two lines ROOT BEFORE LISTED prints (the module's docstring); shared_image is read for its refusals alone."""
    now = value_of(text_at(root, "HEAD"))
    image = image_of(now)
    shared_at(root, "HEAD")
    moved = False
    if listed_here(listed):
        was = value_of(text_at(root, before)) if before else ""
        moved = now != was
        print("tests_image of %s compared with %s: moved: %s; the test image it pins: %s"
              % (LOCAL, before or "nothing", "true" if moved else "false", image or "none"), file=sys.stderr)
    else:
        print("tests_image of %s: the file is not among the changed paths, so not moved; the test image it pins: %s"
              % (LOCAL, image or "none"), file=sys.stderr)
    if moved and not image:
        raise Refused("tests_image of %s moves to '%s', which names no image of %s by digest" % (LOCAL, now, NAME))
    return ["tests_repin=%s" % ("true" if moved else "false"), "tests_image=%s" % image]


def main(argv):
    if argv == ["--name"]:
        print(NAME)
        return 0
    if len(argv) != 3:
        print("usage: tests-image.py ROOT BEFORE LISTED | tests-image.py --image REPO REV | tests-image.py --name",
              file=sys.stderr)
        return 2
    try:
        lines = [image_of(value_of(text_at(*argv[1:])))] if argv[0] == "--image" else move(*argv)
    except Refused as e:
        print("::error::%s" % e, file=sys.stderr)
        return 1
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
