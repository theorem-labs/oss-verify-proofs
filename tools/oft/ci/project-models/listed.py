"""Whether a list of git pathspecs names a path, for the checks that may read no other file of the tree."""
import re

GLOB = ":(glob)"


def listed(path, patterns):
    """Whether one of patterns matches path, as git matches it. A pattern is a path, which also names what is under it,
    or `:(glob)` before a path with a `*` inside a name. ValueError for each other form: git would read it by a rule
    that is not written here."""
    return any([_form(pattern).fullmatch(path) for pattern in patterns])


def _form(pattern):
    glob = pattern.startswith(GLOB)
    text = pattern[len(GLOB):] if glob else pattern
    if not text or re.search(r"[?\[\]\\:]|\*\*|//|^/|/$", text) or ("*" in text) != glob:
        raise ValueError("the pattern %r is neither a path nor %s with a * inside a name" % (pattern, GLOB))
    return re.compile(re.escape(text).replace(r"\*", "[^/]*") + ("" if glob else "(?:/.*)?"), re.S)
