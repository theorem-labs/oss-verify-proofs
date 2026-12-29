"""The proofs rule: what lint's rule `proofs` refuses in a Rocq file of a fuzz target's proofs folder or of the shared
proof library, common/ (scan_proof), and the wall-clock rule that it holds every Rocq file of the repository to
(scan_wall_clock).  One part of the rule stays in lint.py: the refusal of the option of Theorem's fork of Rocq that
skips the kernel's check of a proof at Qed (lint.scan_skip_qed), which `oft lint` alone applies to common/.  This
module is the checker's (keys.NOT_THE_CHECKER does not name it), and lint.py, which is not, imports every name of it:
oft check holds each .v file of common/ to scan_proof for a fuzz target whose proofs use the library
(check._guard_common), since the gates' proof splits do not run lint on common/, and `oft lint` and the stream gate's
proof split (its lint_proofs step, which takes the rule from oft.lint) run the same code.  So a change to it re-keys
every unit, as a change to check.py does.  The reader of a Require (REQUIRE to require_text) is here too:
contracts.py's keys and lint's rule model-import read a Require with it, and oft check (check._common_use), lint's
rule of the marker of the shared proof library (lint.check_common_marker) and the release cut (release_tree._plan)
read a Require of that library with it.  It is not in rocq.py, which dev/licence/made_from.py loads alone, with no
package to import facts from.
"""
import bisect
import collections
import os
import re

from . import facts, rocq


class Finding:
    def __init__(self, rule, where, msg, key=None):
        self.rule, self.where, self.msg, self.key = rule, where, msg, key

    def __str__(self):
        return "%s %s: %s%s" % (self.rule, self.where, self.msg, " (key %s)" % self.key if self.key else "")


def read_text(path, cap=facts.MAX_BYTES):
    """The file's text, or None if it is binary, or is not a regular file of at most cap bytes: check_paths reports a
    link, a special file or a file over its cap, so none is followed, opened or read whole here."""
    try:
        data = facts.read_bounded(path, cap)
    except facts.BoundedFileError:
        return None
    if _binary(data):
        return None
    return data.decode("utf-8", errors="replace")


def _binary(data):
    """Whether data, a file's bytes, are binary: they hold a NUL byte in their first 8 KiB (read_text)."""
    return b"\0" in data[:8192]


# A Require command in a Rocq file with its comments and strings blanked (rocq.strip): the prefix From names, if it has
# one, and what follows Require up to the full stop that ends the sentence, a `.` before a blank or the end.
REQUIRE = re.compile(r"(?<![\w'.])(?:From\s+([^\W\d][\w'.]*?)\s+)?Require(?![\w'])(.*?)\.(?=\s|\Z)", re.S)
# a qualified name in a Require command, and an import category in parentheses, which names no library
_QUALID = re.compile(r"(?<![\w'.])[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
_CATEGORY = re.compile(r"\([^()]*\)")
# where REQUIRE ends a Require sentence: a full stop before a blank or the end (not _SENTENCE_DOT's rule)
_REQUIRE_END = re.compile(r"\.(?=\s|\Z)")


def requires(stripped):
    """(match, words, libraries) of each Require command of stripped, a Rocq text with its comments and strings blanked
    (rocq.strip), in order: its REQUIRE match (group 1 the From prefix, or None), the qualified names after Require
    with each import category left out, and those of them that name a library, all but Import and Export.
    contracts.py's keys, lint's rule model-import and the readers of a Require of the shared proof library
    (requires_under) read a Require with it."""
    for m in REQUIRE.finditer(stripped):
        words = _QUALID.findall(_CATEGORY.sub(" ", m.group(2)))
        yield m, words, [q for q in words if q not in ("Import", "Export")]


def requires_under(text, theory):
    """(line, full name) of the first Require of text, a Rocq file's text, in a form that can name a module of theory
    alone, or None.  theory is a library that oft check maps whole with -Q and under whose name no other library is
    mapped: the shared proof library's, `<namespace>.Common` (names.rocq_common).  Two forms can name nothing else: a
    From prefix that is theory or a module path under it (`From <namespace>.Common Require Import X.`,
    `From <namespace>.Common.Sub Require X.`), and with no From prefix a full name under theory
    (`Require <namespace>.Common.X.`).  No other form counts: a From prefix above theory
    (`From <namespace> Require Common.X.`) can name a fuzz target's own lib/Common/X.v, a partly qualified name with no
    From prefix (`Require Common.X.`) names a library only under a -R path, which oft check never maps, and the name of
    theory itself (`Require <namespace>.Common.`) names no file of it.  A Require is read as
    requires reads one, the From prefix joined to each library name in the answer.  A text that does not hold the last
    part of theory is not lexed.  oft check's hold of a fuzz target's marker of the shared proof library to its proofs
    (check._common_use) and the release cut's (release_tree._plan), both through requires_in, and lint's rule of that
    marker (lint.check_common_marker) read with it."""
    if theory.rsplit(".", 1)[-1] not in text:
        return None
    stripped = require_text(text)
    for m, _words, libraries in requires(stripped or ""):
        prefix = m.group(1)
        for library in libraries:
            if (library.startswith(theory + ".") if prefix is None
                    else prefix == theory or prefix.startswith(theory + ".")):
                return stripped.count("\n", 0, m.start()) + 1, library if prefix is None else prefix + "." + library
    return None


def requires_in(root, folder, theory, skip=()):
    """(path, line, full name) of the first Rocq file under folder, a fuzz target's proofs folder (relative to root),
    that requires a module of theory in a form requires_under counts, with its first such Require; or None.  Every .v
    file under folder is read, in sorted order, but those of its build record, provenance/ at its top, which nothing
    compiles, those at or under a path of skip (relative to root), and a symbolic link, which is never followed.  Each
    is read as lint's rule of the marker reads it (lint.check_common_marker): within its cap (facts.read_bounded,
    facts.file_cap), a file that is no regular file or is over its cap counting as one that requires nothing, as
    lint's check_paths refuses it.  A file whose bytes do not hold the last part of theory is not decoded.  oft check
    (check._common_use) and the release cut (release_tree._plan) read a proofs folder with it."""
    src = os.path.join(root, folder)
    skip = set(skip)
    last = theory.rsplit(".", 1)[-1].encode()
    for dp, dn, fn in os.walk(src):
        dn[:] = sorted(d for d in dn if not (dp == src and d == "provenance")
                       and os.path.relpath(os.path.join(dp, d), root) not in skip)
        for f in sorted(fn):
            full = os.path.join(dp, f)
            rel = os.path.relpath(full, root)
            if not f.endswith(".v") or os.path.islink(full) or rel in skip:
                continue
            try:
                data = facts.read_bounded(full, facts.file_cap(rel))
            except facts.BoundedFileError:
                continue
            found = requires_under(data.decode("utf-8", "replace"), theory) if last in data else None
            if found is not None:
                return (rel,) + found
    return None


def require_text(text):
    """rocq.strip(text) as far as REQUIRE reads it, or None for a text with no Require.  A long generated file requires
    its libraries at its top, so it is lexed only up to the first full stop in code after its last `Require`: every
    Require keyword is before that stop, so every Require sentence ends at it or earlier, and the prefix lexes as it
    does in the whole text.  When that stop is in a comment or a string, the whole text is lexed."""
    last = text.rfind("Require")
    if last < 0:
        return None
    stop = _REQUIRE_END.search(text, last)
    if stop is not None:
        stripped = rocq.strip(text[:stop.end()])
        if stripped[stop.start()] == ".":
            return stripped
    return rocq.strip(text)


# The commands of Rocq 9.2 that write a file a string literal names, each seen in rocq compile, which leaves the file in
# its working directory: Print Universes and Print Sorted Universes ('Universes written to file'), with the file name
# after an optional Subgraph ( ... ), whose names may be strings too, and an optional With or Without Constraint Sources
# (Print Grammar printable); and the control flag Profile with a file name, before a command, which writes <file>.json.
# Without the string each prints to the log alone and writes nothing, so each is matched only with its string, in the
# code with its comments blanked and its string literals' quotes kept (_quotes_kept).  Each is (its word, its pattern):
# every match of the pattern holds the word, so a text that holds no word holds no match (_quotes_kept's shortcut).
_FILE_NAMED_COMMANDS = (
    ("Universes", (r'Print\s+(?:Sorted\s+)?Universes(?=(?:\s+Subgraph\s*\((?:[^()"]|"[^"]*")*\))?'
                   r'(?:\s*\bWith(?:out)?\s+Constraint\s+Sources)?\s*")')),
    ("Profile", r'Profile(?=\s*")'))
_FILE_NAMED = "|".join(pattern for _word, pattern in _FILE_NAMED_COMMANDS)
_FILE_NAMED_WORDS = tuple(word for word, _pattern in _FILE_NAMED_COMMANDS)
# The proofs rule refuses each of them wherever it stands in the code, as it refuses a word of FORBIDDEN_IN_PROOFS,
# so Show Ltac Profile "<prefix>", which prints the Ltac profile and writes nothing, is refused with Profile
# "<file>".  scan_proof matches FILE_NAMED_IN_PROOFS over _quotes_kept, where the commands see their string:
# FORBIDDEN_IN_PROOFS cannot hold them, since the rules match it on the text with each string blanked, its quotes
# too (_Strip, _rule_word_matches).
FILE_NAMED_IN_PROOFS = re.compile(r"\b(?:" + _FILE_NAMED + r")\b")


def _blank(piece):
    """rocq.strip's blanking of a comment's or a string literal's piece, _BLANK.sub(" ", piece): each character a
    space but a line end, built a line at a time."""
    if "\n" not in piece:
        return " " * len(piece)
    return "\n".join(" " * len(line) for line in piece.split("\n"))


# a string literal that ends, with its quotes (_Strip.unclosed)
_CLOSED_STRING = re.compile(r'"(?:[^"]|"")*"')


class _Strip:
    """rocq.strip of one Rocq text in each variant the rules ask for: strip(comments, strings) is rocq.strip(text,
    comments, strings).  The text is lexed once (rocq.tokens), at the first ask, and each variant is built at its own
    first ask; a piece is blanked a line at a time (_blank), where rocq.strip's regular expression takes a character at
    a time, which was most of its cost.  sentences() and words() are what the proof rules read of strip(), each found
    once, at its first ask.  scan_file gives one to each rule that reads its text stripped."""

    def __init__(self, text):
        self.text, self._tokens, self._variants = text, None, {}
        self._sentences = self._words = None
        self._leads = {}

    def __call__(self, comments=True, strings=True):
        variant = self._variants.get((comments, strings))
        if variant is None:
            if self._tokens is None:
                self._tokens = list(rocq.tokens(self.text))
            variant = self._variants[comments, strings] = "".join(
                _blank(piece) if (strings and kind == "string") or (comments and inside) else piece
                for kind, piece, inside in self._tokens)
        return variant

    def sentences(self):
        """Where each sentence of strip() starts (_sentence_starts)."""
        if self._sentences is None:
            self._sentences = _sentence_starts(self())
        return self._sentences

    def words(self):
        """The matches of the patterns of _RULE_WORDS in _apart(strip()), at strip()'s offsets (_rule_word_matches)."""
        if self._words is None:
            self._words = _rule_word_matches(self())
        return self._words

    def lead(self, at):
        """The typed lead of the sentence holding at, bounded by that sentence and cached for every rule."""
        starts = self.sentences()
        i = bisect.bisect_right(starts, at)
        if i not in self._leads:
            self._leads[i] = _Lead(self(), starts[i - 1], starts[i] if i < len(starts) else len(self.text))
        return self._leads[i]

    def unclosed(self):
        """(where it opens, "comment" or "string literal") of the comment or the string literal that is never closed
        and so runs to the end of the text (rocq.tokens), or None when each one closes."""
        self()
        at = depth = 0
        outer = last = None
        for kind, piece, _ in self._tokens:
            if kind == "open":
                outer = at if depth == 0 else outer
                depth += 1
            elif kind == "close":
                depth -= 1
            last = (kind, piece, at)
            at += len(piece)
        if depth:
            return outer, "comment"
        if last is not None and last[0] == "string" and not _CLOSED_STRING.fullmatch(last[1]):
            return last[2], "string literal"
        return None


# The first word of each alternative is a word of _RULE_WORDS below, or starts with one (Conjectures with Conjecture):
# the rules match this pattern only where one of those words starts (_rule_word_matches), so an alternative led by
# another word would never be tried.
# Conjectures is refused only where no `.` follows it: the keyword always takes a name or a binder after it, and a `.`
# after the word makes it a module's name or a qualified name (`Module Conjectures.`, `End Conjectures.`,
# `Conjectures.x`).  Proof libraries here name a module Conjectures.
FORBIDDEN_IN_PROOFS = re.compile(
    r"\b(?:Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures(?!\s*\.)|Admitted|admit|give_up"
    r"|Declare\s+ML\s+Module"
    r"|Declare\s+(?:Instance|Module)|Admit\s+Obligations"   # each declares an axiom wherever it stands
    r"|Redirect|Add\s+(?:Rec\s+)?LoadPath|Add\s+ML\s+Path|(?:Separate\s+|Recursive\s+)?Extraction"
    r"|Unset\s+(?:\w+\s+)*Checking|bypass_check|ReadFile(?:Bytes|Int63|String)|Locate\s+File)\b"
    r"|\bPrimitive\s+\w+\s*:"                      # a primitive declaration, not Set Primitive Projections
    r"|\bRegister\s+(?:Inline\s+)?[\w.]+\s+as\b")
# An attribute that prints a note of the file's choosing wherever its constant is used: deprecated and warn.  The note
# can print the line oft check's audit takes for an empty list of assumptions (the Verified Linux team's report,
# 2026-10-29).  Strings are blanked first, so `#[warnings="-deprecated"]`, which silences warnings, is not one.  The
# command form, `Attributes deprecated(...).`, sets them for the whole file; it is refused below, as a sentence.
NOTE_ATTRIBUTE = re.compile(r"#\[[^\]]*?\b(deprecated|warn)\b")
# Variable, Hypothesis and Context are a Section's assumptions, which End turns into arguments; outside any Section
# each is a #[local] Axiom or Parameter of the file.  A sentence's first word, after its control flags, attributes and
# legacy attributes, identifies Section, Module (not `Module M := N.`, an alias) and End (_Lead.opens).  Under
# the control flag Fail or Succeed it opens or closes nothing: Rocq runs that sentence and then undoes it, so neither
# `Succeed Section S.` nor `Fail Section S.` (which succeeds inside a proof, where Section is an error) opens one.  The
# flag is a control word, never an attribute: `#[Fail] End S.` closes the Section (Rocq only warns of an unsupported
# attribute, and a proof can silence that warning).  A flag joined to a Timeout's number counts too: Rocq ends the
# number where its digits end (_TIMEOUT_NUMBER), so `Timeout 5Succeed Section S.` is `Timeout 5 Succeed Section S.`.
# A flag is a piece of the lead of its own (_LEAD_PIECES), never a part of a goal selector, whose name is
# data: `[Fail']:{` undoes nothing.  Section and Module open only after Rocq's blanks, a byte-order mark, Timeouts and
# flags but Export, which before a name is the Export command (`Export Section S.` exports modules Section and S).
# After a bullet, a brace or a goal selector a proof is open, where Rocq opens neither, so none opens there, whatever
# notation the text stands for (`Tactic Notation "[x]:{" "Section"`).  After an attribute Rocq opens one, but lint
# takes no attributed Section or Module for a scope (docs/proving.md).  End closes the innermost block after any lead
# but one with Fail or Succeed.  _SECTION_WORD and _BLOCK_WORD take a word only where no `'`, word character or
# character from U+0080 up follows it, as a flag word (_LEAD_PIECES): Rocq's identifiers go on with Unicode letters,
# digits and marks, and `\b` holds before a mark (`Section` and U+0323 is a name, not Section).
# Rocq's blanks are a space, a tab, a CR and a LF (_BLANKS, the body of a character class).  Rocq reads U+00A0 as a
# letter, so `\u00a0Section` is one name (a tactic, after `Tactic Notation "\u00a0Section" ident(x)`) and
# `\u00a0Section S.` opens no Section, and it reads VT, FF and the rest of re's `\s` as no blank.  So between two
# words of a sentence, and two tokens of a notation's string, lint takes only Rocq's blanks, never `\s`; but a
# pattern each of whose matches is a refusal may take `\s` between two words: a wider class only refuses more.
_BLANKS = r" \t\r\n"
# Reset goes back in the file (`Section S. Reset S.` leaves no Section open, and rocq compile accepts it), so it is
# refused, but for `Reset Ltac Profile`, which only clears a profile; and so is Attributes, the command form of the
# note attributes.
_SECTION_WORD = re.compile(r"(Section|Module|End|Variables?|Hypothes[ie]s|Context|Reset|Attributes)(?![\w'\x80-\U0010ffff])")
_LTAC_PROFILE = re.compile(rf"[{_BLANKS}]+Ltac[{_BLANKS}]+Profile\b")


def _assumptions_outside_sections(strip, where, what="a proof"):
    """The proofs rule's findings on the words of _SECTION_WORD in the Rocq text of strip (a _Strip).  A sentence counts
    by its first word after its lead (_COMMAND_LEAD), so each place _SECTION_WORD matches counts, in the text's order,
    when its sentence's lead ends there; no other sentence is read, and the lead of each sentence read is matched
    once, at its first word.

    A word that a word character precedes is no candidate (_rule_word_matches leaves it out), and none is needed: a
    lead ends at its sentence's start, which is the text's start or a blank (the `.` of _SENTENCE_DOT has one after it),
    after a byte-order mark, which _COMMAND_LEAD takes before the pieces and not as one of them, or after one of its
    pieces (_LEAD_PIECES): Rocq's blanks, a bullet or brace of `[-+*{}]`, the `]` of an attribute, the `{` of a goal
    selector, a flag word, after which no word starts, since no word character follows it, or a Timeout's number, which
    _apart blanks where a letter follows it."""
    out, opened = [], []
    stripped = strip()
    line = _line_counter(stripped)
    for m in strip.words()[_SECTION_WORD]:
        lead = strip.lead(m.start())
        stop = lead.stop
        if lead.end != m.start():
            continue
        word = m.group(1)
        if word == "Reset":
            if not _LTAC_PROFILE.match(stripped, m.end()):
                out.append(Finding("proofs", "%s:%d" % (where, line(m.start())), "'Reset' goes back in the file, "
                                   "past an open Section too, which is not allowed in %s" % what))
            continue
        if word == "Attributes":
            out.append(Finding("proofs", "%s:%d" % (where, line(m.start())), "'Attributes' sets attributes of the "
                               "whole file (a deprecated or warn note prints wherever it is used), which is not "
                               "allowed in %s" % what))
            continue
        if word in ("Section", "Module", "End") and not lead.opens(word):
            continue
        if word == "Section":
            opened.append(word)
        elif word == "Module":
            if ":=" not in stripped[m.end():stop]:
                opened.append(word)
        elif word == "End":
            if opened:
                opened.pop()
        elif "Section" not in opened:
            out.append(Finding("proofs", "%s:%d" % (where, line(m.start())),
                               "%r outside a Section declares an axiom, which is not allowed in %s" % (word, what)))
    return out


# A sealed tie (OSSV-523; Verification v131's C6): `Module Type X_seal_t.`, each sentence of which is a field,
# `Parameter <name> : <type>.`, and right after its End, `Module X_seal : X_seal_t.`, which ascribes the
# type opaquely and defines each field by a Definition, Fixpoint, Lemma or Theorem of its own.  Such a Parameter is a
# field that a module of the file implements, no axiom, so the proofs rule passes it: Rocq checks the module against the
# type, and each theorem's Print Assumptions, which oft check's audit reads, still names any axiom that enters.  No other
# Parameter passes: none outside a module type; none of a type that no module implements, or that one implements
# transparently (`<:`), or that a functor implements, or a module that leaves a field undefined (an `Include X_seal_t.`
# there declares it); and none of a type whose name stands anywhere but in those three sentences (a functor's argument,
# a `Declare Module`, an Include).  None of the sentences named here, nor the module's End, has a flag, an attribute
# or a legacy attribute.
_SEAL_TYPE = re.compile(rf"Module[{_BLANKS}]+Type[{_BLANKS}]+(\w+_seal_t)[{_BLANKS}]*\.")
_SEAL_MODULE = re.compile(rf"Module[{_BLANKS}]+(\w+_seal)[{_BLANKS}]*:[{_BLANKS}]*(\1_t)[{_BLANKS}]*\.")
_SEAL_FIELD = re.compile(rf"Parameter[{_BLANKS}]+([^\W\d][\w']*)[{_BLANKS}]*:(?!=)")
_SEAL_DEFINITION = re.compile(rf"(?:Definition|Fixpoint|Lemma|Theorem)[{_BLANKS}]+([^\W\d][\w']*)(?![\w'])")
_BLOCK_WORD = re.compile(rf"(Section|Module|End)(?![\w'\x80-\U0010ffff])(?:[{_BLANKS}]+Type\b)?"
                         rf"(?:[{_BLANKS}]+(?:Import|Export)\b)?[{_BLANKS}]*([^\W\d][\w']*)?")


class _Block:
    """An open block of _sealed_parameters: seal, its match of _SEAL_TYPE or _SEAL_MODULE, else None; names, a type's
    fields (name: where its Parameter starts) or the names a module defines; plain, whether a type holds fields alone;
    types, the type whose End is its last sentence, holding fields alone (name: its fields), kept while the module that
    the next sentence opens is open; name, the name it opened with (None for the file's own)."""

    __slots__ = ("seal", "names", "plain", "types", "name")

    def __init__(self, seal, name):
        self.seal, self.names, self.plain, self.types, self.name = seal, {}, True, {}, name


def _sealed_parameters(strip):
    """Where each Parameter of a sealed tie (_SEAL_TYPE) starts in the Rocq text of strip (a _Strip): the matches of
    FORBIDDEN_IN_PROOFS that the proofs rule passes.  Blocks open and close as _assumptions_outside_sections reads
    them, and each End must name the innermost block: where one does not, or a `Module` sentence has both `:=` and
    `with` (`Module A <: T with Definition t := nat.` opens a module, which the test of `:=` takes for an alias), none
    passes.  A module implements only the type whose End is the sentence before it, so that nothing between them (an
    Import) rebinds the type's name; each identifier of the text is counted once, at the first such module."""
    stripped, starts, sealed, counts = strip(), strip.sentences(), set(), None
    blocks = [_Block(None, None)]   # each open block, the innermost last
    for s, stop in zip(starts, starts[1:] + [len(stripped)]):
        lead = strip.lead(s)
        at, top, bare = lead.end, blocks[-1], lead.bare
        word = _BLOCK_WORD.match(stripped, at, stop)
        if word and lead.opens(word.group(1)):
            if word.group(1) == "End":
                if top.name is not None and word.group(2) == top.name:
                    block = blocks.pop()
                    seal, types = bare and block.seal, blocks[-1].types
                    if seal and seal.re is _SEAL_TYPE and block.plain:
                        types[seal.group(1)] = block.names
                    elif seal and seal.re is _SEAL_MODULE:
                        fields = types.get(seal.group(2))
                        if fields and fields.keys() <= block.names.keys():
                            counts = counts or collections.Counter(re.findall(r"[\w']+", stripped))
                            if counts[seal.group(2)] == 3:
                                sealed.update(fields.values())
                    continue
                return set()   # an End that closes no block read here, or not the innermost one: tracking is lost
            if word.group(1) == "Section" or ":=" not in stripped[word.end():stop]:
                seal = bare and (_SEAL_TYPE.fullmatch(stripped, at, stop) or _SEAL_MODULE.fullmatch(stripped, at, stop))
                if not (seal and seal.re is _SEAL_MODULE and seal.group(2) in top.types):
                    top.types.clear()
                blocks.append(_Block(seal or None, word.group(2)))
                top.plain = False
                continue
            if re.search(r"\bwith\b", stripped[word.end():stop]):
                return set()
        top.types.clear()
        if top.seal is not None:
            named = bare and (_SEAL_FIELD if top.seal.re is _SEAL_TYPE else _SEAL_DEFINITION).match(stripped, at, stop)
            if named:
                top.names[named.group(1)] = at
            elif top.seal.re is _SEAL_TYPE:
                top.plain = False
    return sealed


# Generated from the installed libraries by Proofs.test_library_module_type_list; one last name part per line.
LIBRARY_MODULE_TYPES = frozenset(
    """
ALLOC_CFG
ALLOWED_EXITS
AddSubMul
AddSubMul'
AddSubMulNotation
BUDGETS
Bits
Bits'
BitsNotation
BoolOrdSpecs
BoolOrderFacts
BooleanDecidableType
BooleanDecidableType'
BooleanEqualityType
BooleanEqualityType'
CmpNotation
CmpSpec
CompareBasedOrder
CompareBasedOrderFacts
CompareFacts
CyclicType
DISTRIBUTION
DecStrOrder
DecStrOrder'
DecidableSet
DecidableType
DecidableType'
DecidableTypeBoth
DecidableTypeBoth'
DecidableTypeFull
DecidableTypeFull'
DecidableTypeOrig
DecidableTypeOrig'
DivMod
DivMod'
DivModNotation
DivideNotation
Eq
Eq'
EqLe
EqLe'
EqLeNotation
EqLt
EqLt'
EqLtLe
EqLtLe'
EqLtLeNotation
EqLtNotation
EqNotation
EqbNotation
EqbSpec
EqdepElimination
EqualityType
EqualityType'
EqualityTypeBoth
EqualityTypeBoth'
EqualityTypeOrig
EqualityTypeOrig'
EuclidSpec
Gcd
GenericSgn
HasAbs
HasBoolOrdFuns
HasBoolOrdFuns'
HasCmp
HasCompare
HasEq
HasEqBool
HasEqDec
HasEqb
HasLe
HasLeb
HasLt
HasLtb
HasMax
HasMin
HasMinMax
HasOrdOps
HasSgn
HasUsualEq
HasWOps
IMAGE_WF
IN
InfoTyp
Int
IsAddSubMul
IsEq
IsEqOrig
IsNZDomain
IsNZOrd
IsOneTwo
IsOpp
IsStrOrder
IsTotalOrder
LeBool
LeBool'
LeIsLtEq
LeNotation
LebIsTotal
LebIsTransitive
LebNotation
LebSpec
Log2
LtBool
LtBool'
LtIsTotal
LtLeNotation
LtNotation
LtbNotation
LtbSpec
MSetInterface_S_Ext
MSetRemoveMin
MakeRaw
MemImage
MiniDecidableType
MiniOrderedType
NAxiom
NAxiomsFullSig
NAxiomsFullSig'
NAxiomsMiniSig
NAxiomsMiniSig'
NAxiomsRec
NAxiomsRecSig
NAxiomsRecSig'
NAxiomsSig
NAxiomsSig'
NBasicProp
NBitsProp
NDivProp
NDivProp0
NDivPropPrivate
NDivSpecific
NExtraPreProp
NExtraProp
NExtraProp0
NGcdProp
NLcmProp
NLcmProp0
NLcmPropPrivate
NLog2Prop
NMaxMinProp
NParityProp
NPowProp
NSubProp
NZAddOrderProp
NZAddProp
NZAxiomsSig
NZAxiomsSig'
NZBaseProp
NZBasicFunsSig
NZBasicFunsSig'
NZBits
NZBits'
NZBitsSpec
NZDecOrdAxiomsSig
NZDecOrdAxiomsSig'
NZDecOrdSig
NZDecOrdSig'
NZDiv
NZDiv'
NZDivProp
NZDivSpec
NZDivSpec0
NZDomainSig
NZDomainSig'
NZGcd
NZGcd'
NZGcdSpec
NZLog2
NZLog2Prop
NZLog2Spec
NZMulOrderProp
NZMulProp
NZOrd
NZOrd'
NZOrdAxiomsSig
NZOrdAxiomsSig'
NZOrdSig
NZOrdSig'
NZOrderProp
NZParity
NZParityProp
NZPow
NZPow'
NZPowProp
NZPowSpec
NZProp
NZSqrt
NZSqrt'
NZSqrtProp
NZSqrtSpec
NZSqrtUpProp
NZSquare
Nop
OMNI_SPEC
OMNI_SPEC_ERROR_FREE
OneTwo
OneTwo'
OneTwoNotation
Opp
Opp'
OppCstNotation
OppNotation
Ops
OrderFunctions
OrderFunctions'
OrderedType
OrderedType'
OrderedTypeAlt
OrderedTypeFull
OrderedTypeFull'
OrderedTypeOrig
OrderedTypeWithLeibniz
Pow
Pow'
PowNotation
PredSortOfSimplSignature
PrivateBitwiseSpec
ProofIrrelevance
Props
QuotRem
QuotRem'
QuotRemNotation
QuotRemSpec
RawSets
RbaseSymbolsSig
RinvSig
S
SPEC
SPEC_ABORT
SPEC_BUDGETS
SPEC_BUDGETS_ABORT
SPEC_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_BUDGETS_EITHER
SPEC_BUDGETS_HWCAP_RV64GC
SPEC_BUDGETS_HWCAP_RV64GCV
SPEC_CFG
SPEC_EITHER
SPEC_ERROR_FREE
SPEC_ERROR_FREE_ABORT
SPEC_ERROR_FREE_BUDGETS
SPEC_ERROR_FREE_BUDGETS_ABORT
SPEC_ERROR_FREE_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_ERROR_FREE_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_ERROR_FREE_BUDGETS_EITHER
SPEC_ERROR_FREE_BUDGETS_HWCAP_RV64GC
SPEC_ERROR_FREE_BUDGETS_HWCAP_RV64GCV
SPEC_ERROR_FREE_CFG
SPEC_ERROR_FREE_EITHER
SPEC_ERROR_FREE_HWCAP_RV64GC
SPEC_ERROR_FREE_HWCAP_RV64GCV
SPEC_ERROR_FREE_SCFG
SPEC_ERROR_FREE_SCFG_ABORT
SPEC_ERROR_FREE_SCFG_BUDGETS
SPEC_ERROR_FREE_SCFG_BUDGETS_ABORT
SPEC_ERROR_FREE_SCFG_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_ERROR_FREE_SCFG_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_ERROR_FREE_SCFG_BUDGETS_HWCAP_RV64GC
SPEC_ERROR_FREE_SCFG_BUDGETS_HWCAP_RV64GCV
SPEC_ERROR_FREE_SCFG_EITHER
SPEC_HALTS_ALLOWED
SPEC_HALTS_ALLOWED_SCFG
SPEC_HALTS_ALLOWED_SCFG_BUDGETS
SPEC_HWCAP_RV64GC
SPEC_HWCAP_RV64GCV
SPEC_PATCH_CLASSIFY
SPEC_PATCH_CLASSIFY_ERROR_FREE
SPEC_PATCH_CLASSIFY_SCFG
SPEC_PATCH_CLASSIFY_SCFG_ERROR_FREE
SPEC_PATCH_CLASSIFY_SCFG_ERROR_FREE_HWCAP_RV64GC
SPEC_PATCH_CLASSIFY_SCFG_ERROR_FREE_HWCAP_RV64GCV
SPEC_PATCH_CLASSIFY_SCFG_HWCAP_RV64GC
SPEC_PATCH_CLASSIFY_SCFG_HWCAP_RV64GCV
SPEC_SCFG
SPEC_SCFG_ABORT
SPEC_SCFG_BUDGETS
SPEC_SCFG_BUDGETS_ABORT
SPEC_SCFG_BUDGETS_ABORT_HWCAP_RV64GC
SPEC_SCFG_BUDGETS_ABORT_HWCAP_RV64GCV
SPEC_SCFG_BUDGETS_HWCAP_RV64GC
SPEC_SCFG_BUDGETS_HWCAP_RV64GCV
SPEC_SCFG_EITHER
SPEC_SV39
SPEC_SV57
SPEC_VA_ANY
SPURIOUS_CFG
SWithLeibniz
Sdep
Sets
SetsOn
Sfun
Sord
Sqrt
Sqrt'
SqrtNotation
StrOrder
StrOrder'
TotalLeBool
TotalLeBool'
TotalOrder
TotalOrder'
TotalTransitiveLeBool
TotalTransitiveLeBool'
Typ
TypElt
UNDER_REL
UsualBoolEq
UsualDecStrOrder
UsualDecStrOrder'
UsualDecidableType
UsualDecidableTypeBoth
UsualDecidableTypeFull
UsualDecidableTypeOrig
UsualEq
UsualEqualityType
UsualIsEq
UsualIsEqOrig
UsualOrderedType
UsualOrderedType'
UsualOrderedTypeFull
UsualOrderedTypeFull'
UsualStrOrder
UsualStrOrder'
UsualTotalOrder
UsualTotalOrder'
WOps
WRawSets
WS
WSets
WSetsOn
WSfun
ZAxiom
ZAxiomsMiniSig
ZAxiomsMiniSig'
ZAxiomsSig
ZAxiomsSig'
ZBasicProp
ZBitsProp
ZDecAxiomsSig
ZDecAxiomsSig'
ZDiv
ZDiv'
ZDivProp
ZDivSpecific
ZEuclid
ZExtraProp
ZGcdProp
ZLcmProp
ZMaxMinProp
ZMulOrderProp
ZParityProp
ZPowProp
ZQuot
ZQuot'
ZQuotProp
ZSgnAbsProp
ZeroSuccPred
ZeroSuccPred'
ZeroSuccPredNotation
""".split()
)
_MODULE_SENTENCE = re.compile(r"(?:Include|Module)(?![\w'\x80-\U0010ffff])|<\+")
_MODULE_TYPE_SENTENCE = re.compile(rf"Module[{_BLANKS}]+Type(?![\w'\x80-\U0010ffff])")
# _Strip blanks comments and strings.  Universe annotations stay code, as removing `@{...}` lets a notation token such
# as '@{|' hide a listed name up to a later `}`.  A name joins its parts around dots before its last part is tested.
_MODULE_NAME = re.compile(rf"(?<![\w'])[^\W\d][\w']*(?:[{_BLANKS}]*\.[{_BLANKS}]*[^\W\d][\w']*)*")


def _module_type_sentences(strip, where, what="a proof"):
    """Refuse a listed or sealed module type in an Include, a Module Type sentence holding `:=` or one holding `<+`.
    what: what the file is in each finding's words, as scan_proof takes it (a proof, or a shape file)."""
    stripped = strip()
    if "Include" not in stripped and "Module" not in stripped and "<+" not in stripped:
        return []
    out, starts, seen = [], strip.sentences(), set()
    line = _line_counter(stripped)
    for m in _MODULE_SENTENCE.finditer(stripped):
        i = bisect.bisect_right(starts, m.start())
        lead = strip.lead(m.start())
        if i in seen or m.group() != "<+" and lead.end != m.start():
            continue
        sentence = stripped[lead.end : lead.stop]
        if m.group() == "Module" and not (_MODULE_TYPE_SENTENCE.match(sentence) and ":=" in sentence):
            continue  # a `<+` in this sentence, if it holds one, reads it
        seen.add(i)
        for name in _MODULE_NAME.finditer(sentence):
            last = name.group().rsplit(".", 1)[-1].strip()
            if last in LIBRARY_MODULE_TYPES or last.endswith("_seal_t"):
                shown = " ".join(name.group().split())
                out.append(
                    Finding(
                        "proofs",
                        f"{where}:{line(lead.end)}",
                        f"this sentence names the module type {shown!r}, whose Parameters it can declare as "
                        f"axioms, which is not allowed in {what}",
                    )
                )
                break
    return out


# The commands that make a compile read a file: Load, Cd (which moves where Load and Extra Dependency look) and Extra
# Dependency.  Load and Cd are commands only where a sentence starts (the file's start, after a `.` and white space,
# or after a proof-mode bullet or brace), after any control flags (Time, Fail, Timeout 5, ...), attributes (#[...])
# and legacy attributes (Local, Program, ...); elsewhere they are ordinary names, such as the model's instruction
# constructor `Load`.  Extra Dependency is two keywords anywhere.  Every pattern runs over the whole text with comments
# and strings blanked, so a command split across lines is found.  The first word of each alternative is a word of
# _RULE_WORDS below, as FORBIDDEN_IN_PROOFS' are: _file_commands matches this pattern only where one of those words
# starts.
FILE_WORDS = re.compile(r"\b(?:(Load|Cd)|(Extra\s+Dependency))\b")
# A Timeout's number as Rocq reads it: `0x` and all the hexadecimal digits and `_` after it, or digits and `_`, each
# read whole.  Rocq ends the number there, so a word or another Timeout may follow it with no white space between:
# `Timeout 5Timeout 6Axiom` is `Timeout 5 Timeout 6 Axiom`.  So a lead takes each Timeout (_COMMAND_LEAD),
# and the rules' word scan reads the text with each such number that a letter follows blanked (_apart): white space
# stands before the number, so it starts a token wherever it stands, and so does the letter after it.
_TIMEOUT_NUMBER = r"(?:0[xX][0-9a-fA-F_]+(?![0-9a-fA-F_])|(?!0[xX])[0-9][0-9_]*(?![0-9_]))"
_TIMEOUT_JOINED = re.compile(rf"(Timeout[{_BLANKS}]+)({_TIMEOUT_NUMBER})(?=[A-Za-z])")
# The pieces of a lead, by kind: a blank of Rocq's, a bullet or brace, an attribute, a Timeout and its number
# (TIMEOUT_COMMAND), a goal selector and its brace, and a flag word.  A selector's name and an attribute's contents are
# data, never flag words.  A byte-order mark may stand first.  A flag word is one that no `'`, word character or
# character from U+0080 up follows: `Fail` and U+0323 is a name, and a symbol from U+0080 up, an arrow for one, right
# after a flag makes a sentence Rocq 9.2 rejects.  Rocq takes flags, attributes, then legacy attributes; taking them in
# any order also reads sentences Rocq rejects.
_LEAD_PIECES = {"space": rf"[{_BLANKS}]", "proof": r"[-+*{}]", "attribute": r"#\[[^\]]*\]",
                "timeout": rf"Timeout[{_BLANKS}]+{_TIMEOUT_NUMBER}",
                "selector": rf"(?:\d\w*(?:[{_BLANKS}]*[-,][{_BLANKS}]*\d\w*)*|\[[{_BLANKS}]*[^{_BLANKS}\[\]]+"
                            rf"[{_BLANKS}]*\]|!|all|par)[{_BLANKS}]*:[{_BLANKS}]*\{{",
                "flag": r"(?:Time|Instructions|Profile|Redirect|Fail|Succeed"
                        r"|Local|Global|Export|Polymorphic|Monomorphic|Cumulative|NonCumulative|Private|Program)"
                        r"(?![\w'\x80-\U0010ffff])"}
_COMMAND_LEAD = re.compile(r"\ufeff?(?:%s)*" % "|".join(_LEAD_PIECES.values()))
_LEAD_PIECE = re.compile("|".join("(?P<%s>%s)" % piece for piece in _LEAD_PIECES.items()))


class _Lead:
    """The lead of the sentence of code from start to stop (_COMMAND_LEAD), never read past stop, so a `#[` or a `[`
    that only a later sentence closes is no piece of it; _Strip.lead caches one for each sentence.  end: where it ends;
    stop: the stop given, where the sentence ends (_assumptions_outside_sections reads a Module sentence up to it);
    bare: whether it holds nothing but Rocq's blanks; undone: whether a flag of it is Fail or Succeed; structural:
    whether it holds only Rocq's blanks, a byte-order mark, Timeouts and flags but Export, so that a Section or Module
    may open after it (lint takes no attributed one for a scope, though Rocq does); timeouts: each Timeout's start."""
    def __init__(self, code, start, stop):
        lead = _COMMAND_LEAD.match(code, start, stop)
        self.end, self.stop, self.bare = lead.end(), stop, not lead.group().strip()
        self.undone, self.structural, self.timeouts = False, True, set()
        for m in _LEAD_PIECE.finditer(code, start, self.end):
            kind, flag = m.lastgroup, m.group("flag")
            self.undone = self.undone or flag in ("Fail", "Succeed")
            self.structural = self.structural and kind not in ("proof", "attribute", "selector") and flag != "Export"
            if kind == "timeout":
                self.timeouts.add(m.start())

    def opens(self, word):
        return not self.undone and (word == "End" or self.structural)


# A sentence ends at a `.` that a blank follows, but not at the second dot of a bare `..`, which Rocq lexes as one
# token (a recursive notation's body, stdpp's `λ..`, `∀..`, `∃..`): `(cons x .. Section (cons y nil) ..)` is one
# sentence, and no Section opens in it.  A third dot (`...`) ends one, as Rocq lexes `..` then `.`.  The test of the
# dots before the `.` stands after it (the `.` and the one before it are not a bare `..`), so that re's search skips
# from one `.` to the next, where a leading lookbehind has it try every character.
_SENTENCE_DOT = re.compile(rf"\.(?<!(?<!\.)\.\.)(?=[{_BLANKS}])")
# Rocq lexes a declared token whole, so a `(` or a `"` inside one opens no comment or string there, where rocq.strip
# opens one and blanks what follows: after `Notation "<(*" := 0.` and `Definition a := <(*.`, every later sentence is
# hidden from these rules.  Only a declared token with a `"`, or with a `(` after its first character, can do that.
# The libraries that proofs import declare four such tokens, `.(`, `` `( ``, `module:(` and `red_flags:(` (Print
# Keywords after importing each module a proof imports); so a proof declares no token with a `"`, or with a `(` after
# anything but `.`, `` ` `` or `:`, and writes no comment right after `.`, `` ` `` or `:`.  Nor does a proof declare a
# token that ends in `.` (but `..`, Rocq's own): after `Notation "x '+.' 'Section' y" := 0.`, the sentence
# `Check (1 +. Section 2).` reads to these rules as a sentence that ends at `+.` and one that opens a Section.
# no leading `\b`: _lexer_doubts matches it where a word of _RULE_WORDS starts, which no word character precedes
_TOKEN_DECLARATION = re.compile(r"(?:Notation|Infix|where)\b")
_UNSAFE_TOKEN = re.compile(rf'""|[^{_BLANKS}.`:]\(')
_COMMENT_AFTER = re.compile(r"[.`:](?=\(\*)")


def _sentence_starts(stripped):
    """Where each sentence of the stripped Rocq text starts, in order: at the text's start, and after each
    _SENTENCE_DOT."""
    return [0] + [e.end() for e in _SENTENCE_DOT.finditer(stripped)]


def _line_counter(text):
    """A function of a position in text, giving the number of its line, counting from 1, for positions asked in
    order: each count goes on from the position asked before it, so the line numbers of a rule's findings cost one
    pass over the text, where a count from the text's start for each cost one pass for each."""
    at, no = 0, 1

    def line(pos):
        nonlocal at, no
        no += text.count("\n", at, pos)
        at = pos
        return no
    return line


# Where the four patterns above can match, keyed by the pattern, as _SHAPE_TEXTS is: the first word of each of its
# alternatives.  _rule_word_matches finds the matches of all four in one pass over the text, where a pass for each
# cost four: re reads a character at a time to find the next place a pattern can start, so a pass costs a pass over
# the text whatever it looks for.  It finds each place where one of these words starts, and the word's pattern decides
# there (pattern.match), so the table holds no more of a pattern than its first words.
#
# The scan (_rule_word_scan) writes each word with the `\b` before it as a lookbehind after it -- `(?<!\wLoad)` is "no
# word character before Load", which is what `\b` tests before a word character, and which holds at the text's start.
# So written, each alternative starts with a literal letter, and re's search skips in C to a character one of them
# starts with; a leading `\b` stops that search and has re try the whole pattern at every character.  The words'
# alternation is factored by their common prefixes, each shared letter written once:
# `(?:A(?:d(?:d(?<!\wAdd)|mit(?<!\wAdmit))|ttributes(?<!\wAttributes)|xiom(?<!\wAxiom))|C(?:d(?<!\wCd)|on(?:...` -- so
# where a word can start, re reads each letter after it once, where with an alternative for each whole word it read
# the letters again for each word that starts with them.  On the proof files of a 1-in-100 sample of this repository's
# files (4,187 texts, 146 MB, stripped) in a gVisor pod, finditer over all the words took 1.23 s so, against 1.54 s
# for the alternation of whole words, longest first, and gave the same matches.  A match is its word alone, so no
# word is hidden inside the match of another: a word of this table holds word characters only, so a word that starts
# inside another is preceded by a word character, and its own lookbehind leaves it out.  Such a word is no match of
# FORBIDDEN_IN_PROOFS or of FILE_WORDS, which are led by `\b`, and _assumptions_outside_sections and _lexer_doubts
# refuse one (their docstrings say why), so leaving it out keeps every finding.  The scan tries the longer words
# first -- where a word ends and longer ones go on, their letters come before its lookbehind, as Extraction's before
# Extra's in `E(?:nd(?<!\wEnd)|xtra(?:ction(?<!\wExtraction)|(?<!\wExtra)))` -- so that where Extraction stands it
# gives Extraction, never the Extra of FILE_WORDS that starts it: FILE_WORDS cannot match there, since it takes Extra
# only before white space.
_RULE_WORDS = {
    FORBIDDEN_IN_PROOFS: ("Axiom", "Parameter", "Conjecture", "Admit", "admit", "give_up", "Declare", "Redirect", "Add",
                          "Separate", "Recursive", "Extraction", "Unset", "bypass_check", "ReadFile", "Locate",
                          "Primitive", "Register"),
    _SECTION_WORD: ("Section", "Module", "End", "Variable", "Hypothes", "Context", "Reset", "Attributes"),
    _TOKEN_DECLARATION: ("Notation", "Infix", "where"),
    FILE_WORDS: ("Load", "Cd", "Extra"),
}
_RULE_PATTERN_OF_WORD = {word: pattern for pattern, words in _RULE_WORDS.items() for word in words}


def _rule_word_scan(words):
    """A pattern that matches each of words where no word character precedes it, the longer words first: the words'
    alternation factored by their common prefixes (see _RULE_WORDS)."""
    def rest(prefix):
        # the pattern after prefix of the words that start with it: each next letter followed by its own rest, then,
        # where one of the words is prefix itself, that word's lookbehind, so that the longer words are tried first
        here = [word for word in words if word.startswith(prefix)]
        alternatives = [c + rest(prefix + c) for c in sorted({word[len(prefix)] for word in here if word != prefix})]
        alternatives += [r"(?<!\w%s)" % prefix] if prefix in here else []
        return alternatives[0] if len(alternatives) == 1 else "(?:%s)" % "|".join(alternatives)
    return re.compile(rest(""))


_RULE_WORD_SCAN = _rule_word_scan(_RULE_PATTERN_OF_WORD)
# The words above that start with a lower-case letter: a lower-case letter opens far more of a Rocq text's words
# than a capital does, so these alternatives have re's search stop at many more characters than the others.  A text
# that holds none of these words at all is scanned without them, which drops no match: a word that is nowhere in the
# text starts no match.  `in` reads the text as memchr does, where re's search reads a character at a time.
_RULE_LOWER_WORDS = tuple(word for word in _RULE_PATTERN_OF_WORD if not word[:1].isupper())
_RULE_WORD_SCAN_CAPITAL = _rule_word_scan([word for word in _RULE_PATTERN_OF_WORD if word[:1].isupper()])


def _apart(stripped):
    """stripped with the number of each _TIMEOUT_JOINED blanked, so that the word after it starts one (offsets kept)."""
    return _TIMEOUT_JOINED.sub(lambda m: m[1] + _blank(m[2]), stripped) if "Timeout" in stripped else stripped


def _rule_word_matches(stripped):
    """{pattern: its matches} for each pattern of _RULE_WORDS in _apart(stripped), each list in the text's order:
    the pattern at the first word of its own that no word character precedes, at or after the end of its match before
    it, which is the match its own finditer gives (but for one that a word character precedes: see _RULE_WORDS)."""
    stripped = _apart(stripped)   # so a word right after a Timeout's number starts a word (_TIMEOUT_JOINED)
    found = {pattern: [] for pattern in _RULE_WORDS}
    ends = dict.fromkeys(_RULE_WORDS, 0)
    for w in (_RULE_WORD_SCAN if any(word in stripped for word in _RULE_LOWER_WORDS)
              else _RULE_WORD_SCAN_CAPITAL).finditer(stripped):
        pattern = _RULE_PATTERN_OF_WORD[w.group()]
        if w.start() >= ends[pattern]:
            m = pattern.match(stripped, w.start())
            if m:
                ends[pattern] = m.end()
                found[pattern].append(m)
    return found


def _file_commands(strip, where, rule, what):
    """The findings on the commands of FILE_WORDS in the Rocq text of strip (a _Strip)."""
    out = []
    stripped = strip()
    line = _line_counter(stripped)
    for m in strip.words()[FILE_WORDS]:
        if m.group(1) and strip.lead(m.start()).end != m.start():
            continue
        word = " ".join(m.group().split())
        out.append(Finding(rule, "%s:%d" % (where, line(m.start())), "%r is not allowed in %s" % (word, what)))
    return out


# a string literal of a Rocq file's code ("" inside one is a quote; an unclosed one runs to the end), as rocq.tokens
# reads one: its text, then its closing quote
_STRING_LITERAL = re.compile(r'"((?:[^"]|"")*)("?)')
_NOT_LINE_END = re.compile(r"[^\n]")


def _quotes_kept(strip):
    """The code of the Rocq text of strip (a _Strip) with each string literal blanked but its quotes, lines and offsets
    kept: where strip() blanks the quotes too, a pattern sees here where a string stands (FILE_NAMED_IN_PROOFS).  None
    when the text holds no word of _FILE_NAMED_WORDS, where FILE_NAMED_IN_PROOFS then matches nothing."""
    if not any(word in strip.text for word in _FILE_NAMED_WORDS):
        return None
    # its comments blanked, so each `"` left is one of a string literal of the code (rocq.tokens)
    return _STRING_LITERAL.sub(lambda m: '"' + _NOT_LINE_END.sub(" ", m.group(1)) + m.group(2), strip(strings=False))


def _lexer_doubts(strip, where, what="a proof"):
    """The places where Rocq could lex the text of strip (a _Strip) otherwise than rocq.strip does (see
    _TOKEN_DECLARATION).  A declaration that a word character precedes is no candidate (_rule_word_matches leaves it
    out, as the test here did: re's `\\w` in a pattern of str is a character that `isalnum()` holds for, or `_`)."""
    out = []
    text, stripped = strip.text, strip()
    comment = _line_counter(text)
    for m in _COMMENT_AFTER.finditer(text) if ".(*" in text or "`(*" in text or ":(*" in text else ():
        if stripped[m.start()] == m.group() and stripped[m.end()] == " ":   # code, then a comment's `(*`
            out.append(Finding("proofs", "%s:%d" % (where, comment(m.end())),
                               "a comment right after %r, which a token can take its '(' into, is not allowed in %s"
                               % (m.group(), what)))
    line = _line_counter(text)
    stop = 0
    for m in strip.words()[_TOKEN_DECLARATION]:
        if m.start() < stop:
            continue
        starts = strip.sentences()
        # the string literals of this sentence after the keyword, up to the first _SENTENCE_DOT after it
        i = bisect.bisect_right(starts, m.end())
        stop, at = (starts[i] - 1 if i < len(starts) else len(stripped)), m.end()
        # every finding below is a string literal of the sentence, so a sentence with no `"` is not lexed
        for kind, piece, inside in rocq.tokens(text[at:stop]) if text.find('"', at, stop) >= 0 else ():
            if kind == "string" and not inside and _UNSAFE_TOKEN.search(piece, 1, len(piece) - 1):
                out.append(Finding("proofs", "%s:%d" % (where, line(at)),
                                   "a notation token with a '\"', or a '(' after anything but '.', '`' or ':', is not "
                                   "allowed in %s" % what, key=piece))
            if kind == "string" and not inside:
                for word in re.split(rf"[{_BLANKS}]+", piece[1:-1]):
                    token = word[1:-1] if len(word) > 2 and word[0] == word[-1] == "'" else word
                    if token.endswith(".") and token != "..":
                        out.append(Finding("proofs", "%s:%d" % (where, line(at)),
                                           "a notation token that ends in '.' is not allowed in %s: these rules "
                                           "would end a sentence there" % what, key=piece))
                        break
            at += len(piece)
    return out


# A wall-clock limit makes a check depend on the machine's load: a tactic that fits its limit on an idle machine can
# run out on a loaded one. So no Rocq file of the repository (proofs/, theories/, projects/, tests/ and the templates
# that render .v files) states one: no `timeout` or `timeoutf` used as a name at all (the Ltac tactical with a number
# or a variable, Ltac2's `Control.timeout` and `Control.timeoutf` under any qualifier or import), no
# `Set Default Timeout <n>.`, no `Timeout <n>` command prefix, unless the line that has it ends with a justification
# comment, `(* timeout-ok: <why> *)`, saying why an expiry cannot fail the check: it only makes the proof take another
# alternative that is itself a proof step. A reviewer judges the reason; lint checks only that one is there.
WALL_CLOCK = (
    re.compile(r"(?<![A-Za-z0-9_'])(?:[A-Za-z_][A-Za-z0-9_']*\.)*timeoutf?(?![A-Za-z0-9_'])"),
    re.compile(rf"Set[{_BLANKS}]+Default[{_BLANKS}]+Timeout[{_BLANKS}]+[0-9]+"),
)
# A Timeout control flag, `Timeout` and its number (_TIMEOUT_NUMBER), counts where it is a Timeout piece of its
# sentence's lead (_Lead.timeouts; timeout_violations), as Load and Cd count where their sentence's lead ends: Rocq
# reads one there as the flag whatever follows its number, since a notation may start a tactic with any character
# (`Timeout 5-~x.` after `Tactic Notation "-~x" := exact I.`), and one elsewhere as a name (`Check (Timeout 5(0)).`).
# The sentence ends are those _lexer_doubts guards, which scan_wall_clock runs on every file it reads.
TIMEOUT_COMMAND = re.compile(_LEAD_PIECES["timeout"])
TIMEOUT_JUSTIFIED = re.compile(r"\(\*\s*timeout-ok:\s*(?:(?!\*\))\S)(?:(?!\*\))[^\n])*\*\)[ \t]*$")
# A Ltac2 `@external` binds a name to any OCaml primitive of a plugin, `"timeout"` among them, under a name that need
# not say so. So each one must bind a primitive on this list, (plugin, primitive), and no justification comment
# allows another. The declaration is read with its comments blanked and its string literals kept.
EXTERNAL_ALLOWED = frozenset({("rocq-runtime.plugins.ltac2", "string_get")})
EXTERNAL = re.compile(r"@\s*external\b")
_STRING = r'"((?:[^"]|"")*)"'
EXTERNAL_PRIMITIVE = re.compile(r"[^\"]*?:=\s*" + _STRING + r"\s*" + _STRING)


def timeout_violations(code, commented, *, strip):
    """(line, text) of each wall-clock limit lint refuses: `code` is a file's text without comments or string
    literals, `commented` the same with its comments kept (rocq.strip, comments=False); both keep its offsets.
    strip: the text's _Strip, whose strip() is code; its leads tell a Timeout flag (_Lead.timeouts) from a name."""
    lines = commented.split("\n")
    out, justified = set(), {}
    for regex in WALL_CLOCK + (TIMEOUT_COMMAND,):
        line = _line_counter(code)
        for m in regex.finditer(code):
            if regex is TIMEOUT_COMMAND and m.start() not in strip.lead(m.start()).timeouts:
                continue
            no = line(m.start())
            if no not in justified:   # each line's comment read once
                justified[no] = TIMEOUT_JUSTIFIED.search(lines[no - 1])
            if not justified[no]:
                out.add((no, " ".join(m.group().split())))
    return sorted(out)


def external_violations(code, uncommented):
    """(line, primitive) of each Ltac2 `@external` that binds no primitive of EXTERNAL_ALLOWED: `code` is a file's text
    without comments or string literals, `uncommented` the same with its string literals kept (rocq.strip,
    strings=False); both keep its offsets. primitive is None where the declaration cannot be read."""
    out = []
    for m in EXTERNAL.finditer(code):
        p = EXTERNAL_PRIMITIVE.match(uncommented, m.end())
        prim = (p.group(1).replace('""', '"'), p.group(2).replace('""', '"')) if p else None
        if prim not in EXTERNAL_ALLOWED:
            out.append((code.count("\n", 0, m.start()) + 1, prim))
    return out


def scan_wall_clock(text, where, stripped=None, *, strip=None, doubts=True):
    """The findings of the wall-clock check (timeout_violations, external_violations) on the Rocq file `text`, and
    those of _lexer_doubts, which guard the sentence ends it reads, unless doubts is false (scan_proof gives them).
    strip: the text's _Strip, which scan_file shares among the rules that read the text stripped (None: its own)."""
    strip = _Strip(text) if strip is None else strip
    out = _lexer_doubts(strip, where, "Rocq source") if doubts else []
    if "imeout" not in text and "external" not in text:
        return out
    stripped = strip() if stripped is None else stripped
    out += [Finding("proofs", "%s:%d" % (where, no),
                   "'%s' is not allowed in Rocq source: a wall-clock limit can fail a check on a loaded machine "
                   "(keep one only on a line that ends with '(* timeout-ok: <why> *)')" % form)
           for no, form in timeout_violations(stripped, strip(comments=False), strip=strip)]
    out += [Finding("proofs", "%s:%d" % (where, no),
                    "a Ltac2 @external may bind only a primitive of lint.EXTERNAL_ALLOWED (%s); this one binds %s"
                    % (", ".join('"%s" "%s"' % a for a in sorted(EXTERNAL_ALLOWED)),
                       '"%s" "%s"' % prim if prim else "a primitive lint cannot read"))
            for no, prim in external_violations(stripped, strip(strings=False))]
    return out


def scan_proof(text, where, what="a proof", *, strip=None):
    """proofs.  The findings of the proof rules on the Rocq file text at where, what it is (a proof, or a shape file:
    scan_file) in each finding's words: no word of FORBIDDEN_IN_PROOFS and no command of FILE_NAMED_IN_PROOFS, no
    note attribute, no axiom outside a Section, nothing Rocq could lex otherwise than these rules, no command that
    reads a file, no sentence that names a listed or sealed module type (_module_type_sentences) and no wall-clock
    limit.  strip: as scan_wall_clock takes it."""
    out = []
    strip = _Strip(text) if strip is None else strip
    stripped = strip()
    line = _line_counter(stripped)
    found = strip.words()[FORBIDDEN_IN_PROOFS]
    sealed = _sealed_parameters(strip) if "_seal_t" in stripped and any(m.group() == "Parameter" for m in found) else ()
    words = found
    code = _quotes_kept(strip)
    if code is not None:   # each command of FILE_NAMED_IN_PROOFS too, in its place among the words
        words = sorted(words + list(FILE_NAMED_IN_PROOFS.finditer(code)), key=lambda m: m.start())
    for m in words:
        if m.start() in sealed:
            continue
        word = " ".join(m.group().split())
        out.append(Finding("proofs", "%s:%d" % (where, line(m.start())), "%r is not allowed in %s" % (word, what)))
    note = _line_counter(stripped)
    for m in NOTE_ATTRIBUTE.finditer(stripped) if "#[" in stripped else ():
        out.append(Finding("proofs", "%s:%d" % (where, note(m.start())),
                           "the attribute %r is not allowed in %s" % (m.group(1), what)))
    out += (
        _assumptions_outside_sections(strip, where, what)
        + _lexer_doubts(strip, where, what)
        + _file_commands(strip, where, "proofs", what)
        + _module_type_sentences(strip, where, what)
    )
    return out + scan_wall_clock(text, where, strip=strip, doubts=False)
