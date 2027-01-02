"""The one loader of this repository's workflow files (.github/workflows/), which may hold YAML anchors and aliases.

For every text that tools/oft/yamlio.py accepts and that holds no merge key, its values: the same four implicit
resolvers, so that a workflow's key `on` stays the string "on", and the same refusal of a repeated key; and for a text
that yamlio refuses for another reason than an alias, its message.  Where yamlio refuses every alias, this loader:

- expands each alias into a copy of its own of the anchored node, so that a reader that rewrites one step rewrites no
  other, and places that copy, each node of it, at the alias's own marks;
- refuses an alias whose copy would bring the document past MAX_NODES nodes or nest it more than MAX_DEPTH deep, so
  that a few aliases of aliases cannot build a document far larger than its file;
- refuses a merge key (`<<`), plain or tagged `!!merge`.

It imports PyYAML alone, not tools/oft, so that a reader outside tools/ loads it by its path with no import path set;
its resolvers and refusals repeat yamlio's.  It parses with libyaml, as yamlio does, and composes in Python, where it
can copy an alias; a text libyaml cannot parse is parsed once more by the pure-Python parser, only so that the error
reads as yamlio's.
"""
import re

import yaml
from yaml.composer import Composer, ComposerError


class WorkflowYamlError(ValueError):
    pass


# yamlio's: far deeper than any facts file nests, and shallow enough for every reader of the data to recurse.
MAX_DEPTH = 64
# More than ten times the nodes of the largest workflow file (pr.yml, under 6,000), and few enough that a reader walks
# every node of the expanded document in well under a second.
MAX_NODES = 100_000
_OPEN = (yaml.SequenceStartEvent, yaml.MappingStartEvent)
_CLOSE = (yaml.SequenceEndEvent, yaml.MappingEndEvent)
_MERGE = "tag:yaml.org,2002:merge"


def _merges(node):
    return node.tag == _MERGE or (isinstance(node, yaml.ScalarNode) and node.value == "<<" and not node.style)


def _copy(node, event, depth, where):
    """NODE and each node under it made anew, each at the marks of EVENT, an alias; DEPTH collections hold it."""
    if isinstance(node, yaml.ScalarNode):
        return yaml.ScalarNode(node.tag, node.value, event.start_mark, event.end_mark, style=node.style)
    depth += 1
    if depth > MAX_DEPTH:
        raise WorkflowYamlError("%s: its copy nests collections more than %d deep" % (where, MAX_DEPTH))
    if isinstance(node, yaml.SequenceNode):
        value = [_copy(item, event, depth, where) for item in node.value]
    else:
        value = [(_copy(k, event, depth, where), _copy(v, event, depth, where)) for k, v in node.value]
    return type(node)(node.tag, value, event.start_mark, event.end_mark, flow_style=node.flow_style)


class _Expanding(Composer):
    """PyYAML's composer, which counts the nodes and the depth of the document as it composes it, and composes each
    alias as a copy of its anchored node."""

    def __init__(self):
        Composer.__init__(self)
        self._nodes, self._depth, self._sizes = 0, 0, {}

    def compose_node(self, parent, index):
        node = self._alias() if self.check_event(yaml.AliasEvent) else self._composed(parent, index)
        if index is None and isinstance(parent, yaml.MappingNode) and _merges(node):
            raise WorkflowYamlError("a merge key at line %d: a workflow writes each key itself, since actionlint "
                                    "refuses a merge key" % (node.start_mark.line + 1))
        return node

    def _composed(self, parent, index):
        anchor = self.peek_event().anchor
        before = self._nodes
        self._nodes += 1
        opens = self.check_event(*_OPEN)
        self._depth += opens
        node = Composer.compose_node(self, parent, index)
        self._depth -= opens
        if anchor is not None:
            self._sizes[anchor] = self._nodes - before
        return node

    def _alias(self):
        event = self.get_event()
        if event.anchor not in self.anchors:
            raise ComposerError(None, None, "found undefined alias %r" % event.anchor, event.start_mark)
        where = "an alias (*%s) at line %d" % (event.anchor, event.start_mark.line + 1)
        # No size yet: the anchored collection is still open, and the alias is inside it.
        size = self._sizes.get(event.anchor)
        if size is None or self._nodes + size > MAX_NODES:
            raise WorkflowYamlError("%s: the document expanded passes %d nodes" % (where, MAX_NODES))
        self._nodes += size
        return _copy(self.anchors[event.anchor], event, self._depth, where)


# Composer comes before CParser in the order of its bases, so its composing, which calls compose_node, takes the
# place of libyaml's, which reads each alias as its anchored node.
class Loader(_Expanding, yaml.CSafeLoader):
    def __init__(self, stream):
        yaml.CSafeLoader.__init__(self, stream)
        _Expanding.__init__(self)


class _WordingLoader(_Expanding, yaml.SafeLoader):
    def __init__(self, stream):
        yaml.SafeLoader.__init__(self, stream)
        _Expanding.__init__(self)


def _mapping(loader, node, deep=False):
    loader.flatten_mapping(node)
    out = {}
    for key_node, value_node in node.value:
        key = loader.construct_object(key_node, deep=deep)
        if key in out:
            raise WorkflowYamlError("duplicate key %r at line %d" % (key, key_node.start_mark.line + 1))
        out[key] = loader.construct_object(value_node, deep=deep)
    return out


for _L in (Loader, _WordingLoader):
    _L.yaml_implicit_resolvers = {}
    _L.add_implicit_resolver("tag:yaml.org,2002:bool", re.compile(r"^(?:true|false)$"), list("tf"))
    _L.add_implicit_resolver("tag:yaml.org,2002:null", re.compile(r"^(?:~|null|)$"), ["~", "n", ""])
    _L.add_implicit_resolver("tag:yaml.org,2002:int", re.compile(r"^-?(?:0|[1-9][0-9]*)$"), list("-0123456789"))
    _L.add_implicit_resolver(
        "tag:yaml.org,2002:float", re.compile(r"^-?(?:0|[1-9][0-9]*)\.[0-9]+$"), list("-0123456789"))
    _L.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _mapping)


def _too_deep(text):
    """yamlio's refusal of collections nested more than MAX_DEPTH deep, or None, read from libyaml's events up to the
    first error, if any (the load reports it), before the composer recurses."""
    parser = yaml.CSafeLoader(text)
    depth = 0
    try:
        for event in iter(parser.get_event, None):
            if isinstance(event, _OPEN):
                depth += 1
                if depth > MAX_DEPTH:
                    return "collections nested more than %d deep" % MAX_DEPTH
            elif isinstance(event, _CLOSE):
                depth -= 1
    except yaml.YAMLError:
        pass
    finally:
        parser.dispose()
    return None


def load(text, where="<yaml>"):
    deep = _too_deep(text)
    if deep:
        raise WorkflowYamlError("%s: %s" % (where, deep))
    try:
        return yaml.load(text, Loader=Loader)
    except WorkflowYamlError as e:
        raise WorkflowYamlError("%s: %s" % (where, e)) from None
    except yaml.YAMLError as e:
        error = e
    try:
        yaml.load(text, Loader=_WordingLoader)
    except (WorkflowYamlError, yaml.YAMLError) as e:
        error = e
    raise WorkflowYamlError("%s: %s" % (where, error)) from None


def load_file(path):
    with open(path, encoding="utf-8") as f:
        return load(f.read(), where=str(path))


def compose(text):
    """The document's node tree, whose nodes carry the lines they are written on, an alias's copy its own, or None
    when the text is not one YAML document.  A text that load refuses for its depth, an alias or a merge key raises
    WorkflowYamlError."""
    deep = _too_deep(text)
    if deep:
        raise WorkflowYamlError(deep)
    try:
        return yaml.compose(text, Loader=Loader)
    except yaml.YAMLError:
        return None
