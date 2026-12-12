#!/usr/bin/env python3
"""Text parser and name resolver for one released Rocq proof library.

Reads `.v` files as text -- no Rocq runs -- and gives the census and the generator:

  * the sentences of a file, with the comments and the string literals blanked out
    (positions are kept, so every span still indexes into the original text);
  * the commands that matter: `From ... Require [Import|Export]`, `Import`/`Export`,
    `Section`/`Module`/`End`, `Variable(s)`/`Context`/`Hypothes(i|e)s`/`Let`,
    `Notation`/`Local Notation`/`Tactic Notation`, `Ltac`/`Ltac2`, `Arguments`, `Hint`,
    and the declarations (`Lemma`, `Theorem`, `Definition`, `Fixpoint`, `Inductive`,
    `Record`, `Class`, `Instance`, `Example`, `Corollary`, `Fact`, `Remark`, ...)
    with their proof up to `Qed.` / `Defined.` / `Admitted.` / `Abort.` / `Save x.` /
    `Proof <term>.`, each after any control flags and attributes (`Time Qed.`);
  * an index of every declaration, inductive constructor and record field of the tree,
    and a resolver from a name as it is written to the declaration it names.

The resolver follows Rocq's rule that a short name resolves to the LAST import that
brings it, so a file that imports a `BudgetWit` twin module after the released module
gets the twin.  Limits are in README.md.
"""
import itertools
import os
import re
import unicodedata
from collections import defaultdict


IDENT = r"[A-Za-z_][A-Za-z0-9_']*"
QID = r"%s(?:\.%s)*" % (IDENT, IDENT)
IDENT_RE = re.compile(IDENT)
QID_RE = re.compile(QID)
#: The boundaries of a token, an identifier or a number: no identifier character just before
#: it or just after it (`x` is no token of `x'` or `_x`, `8` none of `0x8` or `x8`).
TOKEN_BEFORE = r"(?<![A-Za-z0-9_'])"
TOKEN_AFTER = r"(?![A-Za-z0-9_'])"


def _category_classes():
    """The marks but U+111C9, and the numbers but the digits (Nl, No), of `unicodedata`: each the runs of a regex
    class, read over the planes that hold any (0, 1 and 14; test_groups checks every plane)."""
    runs = {"M": [], "N": []}
    for c in itertools.chain(range(0x20000), range(0xE0000, 0xE1000)):
        category = unicodedata.category(chr(c))
        if category[0] == "M" and c != 0x111C9 or category in ("Nl", "No"):
            found = runs[category[0]]
            if found and found[-1][1] == c - 1:
                found[-1][1] = c
            else:
                found.append([c, c])
    return ["".join(chr(a) + "-" + chr(b) for a, b in found) for found in runs.values()]


#: A whole Rocq identifier as Rocq 9.2 lexes one (clib/unicode.ml's `classify`, `is_valid_ident_initial` and
#: `is_valid_ident_trailing`; parsing/cLexer.ml's `ident_tail`): it starts with a letter (Lu, Ll, Lt, Lo, Lm), `_` or a
#: non-breaking space (U+00A0) and goes on with those, digits and other numbers (Nd, Nl, No) but the superscripts
#: `¹²³⁰⁴-⁹` (symbols to Rocq: `(3)%nat²` is the key `nat`, then `²`), non-spacing marks (Mn) and `'`; any other character
#: ends it. ROCQ_IDENT_CONT also takes Mc and Me, Unknown to Rocq 9.2's table (but U+1734, Mc to Python and Mn, a
#: trailing character, to Rocq), and the letters newer than it (`\w`), after each of which Rocq fails; and it leaves
#: out U+111C9, a mark to Python and a symbol to Rocq. A command's first word is read so, and a keyword only where no
#: character of ROCQ_IDENT_CONT follows it (`Lemmaα`, `Lemma'`, `Qed\u0323` and `Qed\u00a0` are names, not `Lemma` or
#: `Qed`). ROCQ_BLANKS: Rocq's white space (cLexer.ml's `next_token`), spelled here once, which a non-breaking space is
#: not (`\u00a0Qed` is a name too); ROCQ_BLANK is one of them, ROCQ_BLANK_RUN_RE a run of them (a splitter).
#: HIDDEN_BLANK_RE: a character Python reads as white space (`\s`, `str.split`) and Rocq does not: a non-breaking space,
#: a letter to Rocq, and a control or a separator (a vertical tab, U+2003), which Rocq lexes as no blank and fails at
#: unless a notation starts there.  A text that Python's white space reads (groups.py's `normalize`) differs there from
#: the text Rocq reads, so where the census compares one with such a text it fails closed.
_MARKS, _NUMBERS = _category_classes()
ROCQ_IDENT_START = r"(?:[^\W\d" + _NUMBERS + r"]|\u00a0)"
ROCQ_IDENT_CONT = r"(?:[^\W\u00b9\u00b2\u00b3\u2070\u2074-\u2079]|['\u00a0" + _MARKS + r"])"
ROCQ_IDENT = ROCQ_IDENT_START + ROCQ_IDENT_CONT + "*"
ROCQ_IDENT_RE = re.compile(ROCQ_IDENT)
ROCQ_IDENT_CONT_RE = re.compile(ROCQ_IDENT_CONT)
ROCQ_IDENT_AFTER = r"(?!" + ROCQ_IDENT_CONT + r")"
ROCQ_BLANKS = " \t\r\n"
ROCQ_BLANK = "[" + ROCQ_BLANKS + "]"
ROCQ_BLANK_RUN_RE = re.compile(ROCQ_BLANK + "+")
HIDDEN_BLANK_RE = re.compile(r"[^\S" + ROCQ_BLANKS + "]")


def token_re(name):
    """NAME, written as it is, as a whole token (TOKEN_BEFORE, TOKEN_AFTER)."""
    return re.compile(TOKEN_BEFORE + re.escape(name) + TOKEN_AFTER)


#: Every identifier-or-qualified-identifier occurrence, with its span.
REF_RE = re.compile(r"(?<![A-Za-z0-9_'.@])@?(" + QID + r")")

TERMINATORS = ("Qed", "Defined", "Admitted", "Abort", "Save")
#: The words of a command's lead: the control flags `Time`, `Instructions`, `Profile`, `Redirect "<file>"` (the text is
#: blanked, so its string is white space), `Timeout <n>`, `Fail` and `Succeed`, and the legacy attributes `Local`,
#: `Global`, `Export`, `Polymorphic`, `Monomorphic`, `Cumulative`, `NonCumulative`, `Private` and `Program`.
LEAD_WORDS = ("Timeout", "Time", "Instructions", "Profile", "Redirect", "Fail", "Succeed", "Local", "Global", "Export",
              "Polymorphic", "Monomorphic", "Cumulative", "NonCumulative", "Private", "Program")
#: The words a goal selector may be (`all:`, `par:`), and a goal selector (`1:`, `2-3:`, `[g]:`, `!:`, `all:`, `par:`),
#: with the white space after it.
SELECTOR_WORDS = ("all", "par")
SELECTOR = (r"(?:\d\w*(?:" + ROCQ_BLANK + r"*[-,]" + ROCQ_BLANK + r"*\d\w*)*|\[" + ROCQ_BLANK + "*[^" + ROCQ_BLANKS
            + r"\[\]]+" + ROCQ_BLANK + r"*\]|!|" + "|".join(SELECTOR_WORDS) + r")" + ROCQ_BLANK + r"*:" + ROCQ_BLANK + r"*")
#: `Timeout` and its number as Rocq reads it, lint.py's `_TIMEOUT_NUMBER`: `Timeout 5Lemma` is `Timeout 5 Lemma`.
TIMEOUT = r"Timeout" + ROCQ_BLANK + r"+(?:0[xX][0-9a-fA-F_]+(?![0-9a-fA-F_])|(?!0[xX])[0-9][0-9_]*(?![0-9_]))"
#: What may stand before a command's first word, as in tools/oft/lint.py's `_COMMAND_LEAD` but for white space, which
#: is Rocq's here (ROCQ_BLANK) and Python's `\s` there:
#: a byte-order mark (at a file's start); white space; proof-mode bullets and braces, which
#: share a sentence with the command after them (`... lia. }` + newline + `Qed.`), and a goal
#: selector before a brace (`1:{`, `[g]:{`); the words of LEAD_WORDS, each with no `'`, word character or
#: character from U+0080 up after it (the flag piece's own class, not ROCQ_IDENT_AFTER; `Timeout` with its
#: number, TIMEOUT); and attributes `#[...]`.  Rocq takes the flags, then the
#: attributes, then the legacy attributes; this takes them in any order, which reads no more
#: than sentences Rocq rejects.  It is the one rule for where a command starts: where a
#: declaration starts (`Time Lemma w : T.`), where a proof ends (`} Time Qed.`), and every
#: other command parse_file reads after `Require`, `Import` and `Export` (before a name,
#: `Export` is that command: Rocq reads `Export Lemma w` so too, and refuses it).
#: The same six piece kinds as lint.py's `_LEAD_PIECES`. Only flag and Timeout pieces feed Lead.words;
#: selector/attribute contents are data.
LEAD_PIECES = {"space": ROCQ_BLANK, "proof": r"[-+*{}]", "attribute": r"#\[[^\]]*\]", "timeout": TIMEOUT,
               "selector": SELECTOR + r"\{", "flag": "(?:" + "|".join(word for word in LEAD_WORDS if word != "Timeout")
               + r")(?![\w'\x80-\U0010ffff])"}
COMMAND_LEAD_RE = re.compile(r"\ufeff?(?:%s)*" % "|".join(LEAD_PIECES.values()))
LEAD_PIECE_RE = re.compile("|".join("(?P<%s>%s)" % piece for piece in LEAD_PIECES.items()))
#: `Proof <term>.`, which Rocq reads as `Proof. exact <term>. Qed.`; `Proof.`, `Proof using ...`,
#: `Proof with ...` and `Proof Mode "..."` open a proof.
PROOF_TERM_RE = re.compile(r"Proof\s*(?!(?:using|with|Mode)" + ROCQ_IDENT_AFTER + r"|\.)\S")

#: Keywords that always carry a proof script.
PROOF_KW = ("Lemma", "Theorem", "Corollary", "Fact", "Remark", "Proposition",
            "Property", "Goal")
#: Keywords that may be given by a term (`:= ...`) or by a proof script.
TERM_KW = ("Definition", "Fixpoint", "CoFixpoint", "Example", "Instance", "Let",
           "SubClass")
#: Keywords that introduce constructors or fields.
TYPE_KW = ("Inductive", "CoInductive", "Variant", "Record", "Structure", "Class")
#: The types whose body is a field block (`{ f : T ; ... }`), or a single field (`record_fields`).
RECORD_KW = ("Record", "Structure", "Class")

DECL_KW = PROOF_KW + TERM_KW + TYPE_KW
#: The commands that open or close a scope.
SCOPE_KW = ("Section", "Module", "End")


#: The `names` of a Lead that holds no attribute.
_NO_NAMES = frozenset()


class Lead(object):
    """The lead of a blanked sentence (COMMAND_LEAD_RE): where the command's first word starts
    (`end`), the words before it (control flags and legacy attributes), its attributes, and the
    names of their items (`names`): each `#[...]` split on its commas that nest in no bracket,
    an item's name its identifier before any `=` or `(` (`#[global, warnings="-x"]` has the
    items `global` and `warnings`, `#[universes(polymorphic, cumulative)]` the one `universes`); `flags`, each
    word with where it starts (`Timeout` for a Timeout and its number); and `in_proof`, whether a bullet, a brace
    or a goal selector stands in it, after which Rocq opens no Section or Module (parse_file)."""

    __slots__ = ("end", "words", "flags", "attributes", "names", "in_proof")

    def __init__(self, text):
        lead = COMMAND_LEAD_RE.match(text).group()
        self.end = len(lead)
        pieces = list(LEAD_PIECE_RE.finditer(lead))
        self.attributes = [m.group() for m in pieces if m.lastgroup == "attribute"]
        self.flags = [("Timeout" if m.lastgroup == "timeout" else m.group(), m.start())
                      for m in pieces if m.lastgroup in ("timeout", "flag")]
        self.words = [word for word, _ in self.flags]
        self.in_proof = any(m.lastgroup in ("proof", "selector") for m in pieces)
        self.names = _NO_NAMES if not self.attributes else frozenset(
            attribute[2:-1][start:end].split("=", 1)[0].split("(", 1)[0].strip()
            for attribute in self.attributes for start, end in _top_level_split(attribute[2:-1], (",",)))

    @property
    def undone(self):
        """The control flag `Fail` or `Succeed`: Rocq runs the command, then undoes it, so it
        declares nothing, opens or closes nothing and ends no proof (`Succeed Qed.` leaves the
        proof open).  `#[Fail]` is an attribute, not the flag."""
        return "Fail" in self.words or "Succeed" in self.words

    @property
    def program(self):
        """`Program` or an item `program` (`#[program]`): the declaration's obligations may be closed apart."""
        return "Program" in self.words or "program" in self.names

    @property
    def refine(self):
        """An item `refine` (`#[refine]`): the declaration opens a proof although it gives a body."""
        return "refine" in self.names

    @property
    def is_local_decl(self):
        """`Local` or an item `local` (`#[local]`, `#[local, warnings="-x"]`): the command's effect ends with its
        section or file."""
        return "Local" in self.words or "local" in self.names

    @property
    def crossing(self):
        """`Global` or `Export`, or an item `global` or `export` (`#[global, warnings="-x"]`): the command's effect
        crosses a Require of its file (Rocq 9.2: `#[global, warnings="-deprecated"] Set Program Mode.` in a file A
        turns Program Mode on in a file that requires A)."""
        return "Global" in self.words or "Export" in self.words or not self.names.isdisjoint(("global", "export"))


def command_head(sentence):
    """(Lead, the command's first word, a whole Rocq identifier (ROCQ_IDENT), or None) of a blanked
    sentence."""
    lead = Lead(sentence)
    m = ROCQ_IDENT_RE.match(sentence, lead.end)
    return lead, m.group() if m else None


def terminator(sentence, head):
    """The word that ends a proof at this blanked sentence, whose `command_head` is `head`, or None:
    after the lead, a word of TERMINATORS, or `Proof` given a term (PROOF_TERM_RE).  Under `Fail` or
    `Succeed` nothing ends: Rocq undoes the command, and the proof goes on."""
    lead, word = head
    if lead.undone:
        return None
    if word in TERMINATORS:
        return word
    if word == "Proof" and PROOF_TERM_RE.match(sentence, lead.end):
        return "Proof"
    return None


# --------------------------------------------------------------- lexing

#: The delimiters the lexer reads in a text of each type it reads, and what it blanks with: `(*`, `*)`, `"`, a newline
#: and a space.
_DELIMITERS = {str: ("(*", "*)", '"', "\n", " "), bytes: (b"(*", b"*)", b'"', b"\n", b" ")}


def _next(text, delimiter, start):
    """The offset of the next `delimiter` in `text` from `start`, or the text's length when there is none."""
    found = text.find(delimiter, start)
    return len(text) if found < 0 else found


def _blanked(text, newlines):
    """`text` (str or bytes) as spaces, of the same length; with `newlines`, its newlines kept."""
    _, _, _, newline, space = _DELIMITERS[type(text)]
    if not newlines:
        return space * len(text)
    return newline.join(space * len(line) for line in text.split(newline))


def _lex(text, stray, newlines=False, strings=True):
    """`text` (str or bytes) lexed from code, as Rocq lexes comments and strings: (the depth of the comments open at
    its end, whether it ends in a string, where the outermost of them opened, the text with each closed comment, and
    with `strings` each string closed outside comments, blanked to spaces, newlines too unless `newlines`); None for
    a `*)` that closes no comment, unless `stray`, which keeps it as code.  Comments nest; a string inside a comment
    is part of the comment, and a `*)` in that string does not close it; `""` inside a string stands for `"`.  It
    keeps the offset of each delimiter's next occurrence (`(*`, `*)`, `"`), takes the nearest (in a string, the next
    `"`), and goes on after it, as a scan for the three from the left would: a text holds few delimiters, and `find`
    passes over the text between them faster than a regular expression or a loop over its characters.  It is the one
    lexer of the census: blank_text (parse_file, the exact rule) and blank_bytes, code_text and command_at (layer 1
    and the byte prefilter) read through it."""
    opener, closer, quote_mark, _, _ = _DELIMITERS[type(text)]
    pieces, kept = [], 0        # the text before `kept`, with its closed comments and strings blanked
    depth, string, mark, size = 0, False, 0, len(text)
    opens, closes, quote = _next(text, opener, 0), _next(text, closer, 0), _next(text, quote_mark, 0)
    while True:
        at = quote if string else min(opens, closes, quote)
        if at == size:
            pieces.append(text[kept:])
            return depth, string, mark, text[:0].join(pieces)
        closed = False
        if at == quote:
            end = at + 1
            if string:
                string = False
                closed = strings and not depth
            else:
                string = True
                if not depth:
                    mark = at
        else:
            end = at + 2
            if at == opens:
                if not depth:
                    mark = at
                depth += 1
            elif depth:
                depth -= 1
                closed = not depth
            elif not stray:
                return None
        if closed:
            pieces += (text[kept:mark], _blanked(text[mark:end], newlines))
            kept = end
        if opens < end:
            opens = _next(text, opener, end)
        if closes < end:
            closes = _next(text, closer, end)
        if quote < end:
            quote = _next(text, quote_mark, end)


def blank_text(src, strings=True):
    """Return `src` with comments and string literals blanked (spaces), same length (`_lex`).

    Rocq comments `(* ... *)` nest; a string literal inside a comment is part of the
    comment, and a `*)` in it does not close the comment.  `"` inside a string is
    escaped by doubling.  Newlines are kept so that line numbers of the blanked text
    are the line numbers of the source.  With `strings=False` only comments are
    blanked: a string outside them is kept.  A comment or a string that does not
    close runs to the end.
    """
    depth, string, mark, out = _lex(src, True, newlines=True, strings=strings)
    if depth or (string and strings):
        out = out[:mark] + _blanked(out[mark:], True)
    return out


def blank_bytes(data, strings=True):
    """A file's bytes with its comments and strings blanked, every offset kept, as blank_text blanks a file's text
    (`_lex`): a comment or a string that does not close runs to the end.  It turns a newline in a comment or a string
    into a space too, where blank_text keeps the newline.  With `strings=False` only comments are blanked: a string
    outside them is kept."""
    depth, string, mark, out = _lex(data, True, strings=strings)
    if depth or (string and strings):
        out = out[:mark] + _blanked(out[mark:], False)
    return out


def code_text(text, quoted):
    """`text` (bytes) lexed as Rocq text that starts in code (`_lex`): (whether it ends in a comment, the text with its
    closed comments and its strings blanked); None when it cannot so start: a comment closes that it did not open, or
    it ends out of a string if `quoted`, or in one if not.  Where it starts in a string the quotes after give the
    other parity, and where it starts in a comment, a comment closes that it did not open, so a text that lexes is
    the text of a command, or of the comment that holds its end."""
    found = _lex(text, False)
    if found is None or found[1] != quoted:
        return None
    depth, string, mark, out = found
    if string and not depth:
        out = out[:mark] + _blanked(out[mark:], False)
    return depth > 0, out


def header_blocks(text):
    """The leading comment blocks of a file (each a list of lines) and its other lines."""
    lines, blocks, i = text.split("\n"), [], 0
    while i < len(lines) and lines[i].strip().startswith("(*"):
        block, depth = [], 0
        while True:
            block.append(lines[i])
            depth += lines[i].count("(*") - lines[i].count("*)")
            i += 1
            if depth <= 0 or i >= len(lines):
                break
        blocks.append(block)
    return blocks, lines[i:]


#: Where Rocq 9.2's lexer ends a sentence, before white space or the end of the text: at a `.` that is no part of
#: `..`, alone (`Z.lt.` ends at its last `.`), or the last of `...` (`split...`, the tactic `Proof with` completes),
#: and never at the second `.` of `..` (`x .. y`, `[ x ; .. ; y ]`, a recursive notation's).  A longer run of dots
#: (`....`) is a lexer error to Rocq; it ends a sentence here at its last `.`.  The pattern starts with the `.`, so that
#: the regular expression engine looks for one before it tries the rest.
_SENTENCE_END = r"\.(?:(?<!\.\.)|(?<=\.\.\.))"
_SENTENCE_END_RE = re.compile(_SENTENCE_END + "(?=" + ROCQ_BLANK + r"|\Z)")
_SPACES_RE = re.compile(ROCQ_BLANK + "*")


def split_sentences(blank):
    """Split blanked Rocq text into sentences; return [(start, end)] offsets.

    A sentence ends where Rocq ends one (_SENTENCE_END), at a `.` followed by whitespace or
    end of file: `..` (the recursive notation marker) and the `.` of a qualified name never end
    one, and `.(` (record projection) does not either; `...` does.
    """
    res = []
    start = _SPACES_RE.match(blank).end()     # the file's head comment is not part of the first command
    for m in _SENTENCE_END_RE.finditer(blank, start):
        res.append((start, m.end()))
        start = _SPACES_RE.match(blank, m.end()).end()
    if blank[start:].strip():
        res.append((start, len(blank)))
    return res


#: A sentence's start in a file's blanked bytes (`byte_sentences`), after the `.` that ends the one before it
#: (_SENTENCE_END, before white space or the end), and its first word after the part of COMMAND_LEAD_RE that ASCII
#: text holds most often: white space, bullets and braces.  groups.py's `library_commands` reads any other lead by
#: COMMAND_LEAD_RE itself.
_FAST_LEAD = b"[" + ROCQ_BLANKS.encode() + rb"\-+*{}]*(" + IDENT.encode() + rb")?"
_NEXT_SENTENCE_RE = re.compile(_SENTENCE_END.encode() + rb"(?![^\s])" + _FAST_LEAD)
_FIRST_SENTENCE_RE = re.compile(_FAST_LEAD)
#: A sentence end before white space (`command_at`).
_END_BEFORE_SPACE_RE = re.compile(_SENTENCE_END.encode() + rb"(?=\s)")
#: How far before a byte offset `command_at` looks for the sentence end its command follows.
REACH = 1 << 20


def byte_sentences(blank):
    """(start, end, the match of its fast lead and first word, `_FAST_LEAD`) of each sentence of a file's blanked bytes
    `blank` (blank_bytes), its end the offset of the `.` that ends it; then (start, None, match) of the text after the
    last one.  A `.` ends a sentence, as in split_sentences (_SENTENCE_END), before white space or the end; white
    space is here what `bytes.isspace` reads (a vertical tab and a form feed too, which split_sentences does not
    count)."""
    start, found = 0, _FIRST_SENTENCE_RE.match(blank)
    for m in _NEXT_SENTENCE_RE.finditer(blank):
        yield start, m.start(), found
        start, found = m.start() + 1, m
    yield start, None, found


def command_at(data, i, quoted=False):
    """(first word after its lead, its text before `i`, comments and strings blanked) of the command that a file's
    byte offset `i` is in, `quoted`: in a string; None when it cannot tell.  The command starts after the nearest
    sentence end before `i` (_SENTENCE_END before white space) from which the text to `i` lexes as `code_text`; None
    when there is none within REACH bytes.  (None, "") when that text ends in a comment it opens, which is so when
    `i` is in a comment that holds no sentence end before `i`; in a comment that holds one, the comment's text after
    that end is taken for the command's."""
    k = i
    while k >= 0 and i - k <= REACH:
        k = data.rfind(b".", 0, k)
        if k >= 0 and not _END_BEFORE_SPACE_RE.match(data, k):
            continue
        found = code_text(data[k + 1:i], quoted)
        if found is not None:
            if found[0]:
                return None, ""
            text = found[1].decode("utf8", errors="replace")
            return command_head(text)[1], text
    return None


# --------------------------------------------------------------- the model

class Item(object):
    """One parsed top-level command.

    A declaration (`decl`) records its `lead` (Lead: control flags, attributes, `Program`)
    and its `terminator`: the word of the sentence that ends its proof (`Qed`, `Abort`, ...,
    or `Proof` for `Proof <term>.`; see `terminator`), `:=` when its first sentence gives it
    a body, or None when no sentence of the file ends its proof.  Its `inner` lists the
    sentences of its proof extent whose first word (`command_head`) starts a declaration, a
    Section, a Module or an End (not under Fail or Succeed), each as (start, end, Lead, first
    word): the proof ended before it, at a terminator the reader does not read, or the proof is
    nested.  It is empty when no sentence ends the proof.
    A `notation` and an `other` command (and a binder command, which may be `other`) record
    their `lead` too.
    """

    __slots__ = ("kind", "name", "names", "kw", "start", "end", "line", "endline",
                 "text", "module", "sections", "modules", "stmt", "proof",
                 "constructors", "is_local", "lead", "terminator", "inner", "proof_using",
                 "notation_body", "args")

    def __init__(self, **kw):
        for s in self.__slots__:
            setattr(self, s, kw.get(s))

    @property
    def full(self):
        if self.name is None:
            return None
        pre = ".".join([self.module] + list(self.modules or []))
        return pre + "." + self.name

    def __repr__(self):
        return "<%s %s @%s>" % (self.kind, self.name, self.line)


class VFile(object):
    def __init__(self, path, module, src):
        self.path = path
        self.module = module
        self.src = src
        self.blank = blank_text(src)
        self.items = []
        #: (kind, module) in textual order; kind in {'require','import','export'}
        self.requires = []
        self._lines = None

    def lineno(self, off):
        if self._lines is None:
            self._lines = [0]
            for m in re.finditer("\n", self.src):
                self._lines.append(m.end())
        lo, hi = 0, len(self._lines) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self._lines[mid] <= off:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1

    def decls(self):
        return [i for i in self.items if i.kind == "decl"]


#: `Require` and `Import`/`Export`, read before the lead: a byte-order mark may stand first.
REQ_RE = re.compile(r"^\ufeff?" + ROCQ_BLANK + r"*(?:From" + ROCQ_BLANK + r"+(" + QID + r")" + ROCQ_BLANK
                    + r"+)?Require" + ROCQ_BLANK + r"+(Import|Export)?" + ROCQ_BLANK + r"*(.*)$", re.S)
IMPORT_RE = re.compile(r"^\ufeff?" + ROCQ_BLANK + r"*(Import|Export)" + ROCQ_BLANK + r"+(.*)$", re.S)
#: `Module`, then `Type` or the export token and its import category (`Import(notations)`), or neither: a keyword is the
#: name only after one of them (`Module Import Import`) or where no blank follows it (`Module Import:T.`, Rocq fails).
MODULE_PREFIX = (rf"Module{ROCQ_BLANK}+(?:Type{ROCQ_BLANK}+|(?:Import|Export)(?:{ROCQ_BLANK}+|{ROCQ_BLANK}*-?"
                 rf"{ROCQ_BLANK}*\([^()]*\){ROCQ_BLANK}*)|(?!(?:Type|Import|Export){ROCQ_BLANK}))")
#: A scope's name after `Section`, MODULE_PREFIX or `End`: its ASCII name (IDENT, as the index reads one), then the rest
#: of the Rocq identifier it starts, so that `End M\u00a0.` closes `Module M\u00a0.` (both `M`).  Only Rocq's blanks, or
#: a module's binders or type, follow it: `Section S\x0b.` and `Module M².`, where Rocq fails, open no scope.
_SCOPE_NAME = "(" + IDENT + ")" + ROCQ_IDENT_CONT + "*"
SECTION_RE = re.compile(r"^Section" + ROCQ_BLANK + "+" + _SCOPE_NAME + ROCQ_BLANK + "*$")
MODULE_RE = re.compile("^" + MODULE_PREFIX + _SCOPE_NAME + "(?=[" + ROCQ_BLANKS + r"(:<]|$)(.*)$", re.S)
END_RE = re.compile(r"^End" + ROCQ_BLANK + "+" + _SCOPE_NAME + ROCQ_BLANK + "*$")
BINDER_RE = re.compile(r"^(Variables?|Context|Hypothes[ie]s|Let|Universe|"
                       r"Implicit" + ROCQ_BLANK + r"+Types?)" + ROCQ_IDENT_AFTER, re.S)
NOTATION_RE = re.compile(r"^(Reserved" + ROCQ_BLANK + r"+Notation|Tactic" + ROCQ_BLANK + r"+Notation|Notation|"
                         r"Abbreviation|Infix|Declare" + ROCQ_BLANK + r"+Scope)" + ROCQ_IDENT_AFTER, re.S)
ARGS_RE = re.compile(r"^Arguments" + ROCQ_BLANK + r"+(" + QID + r")", re.S)
HINT_RE = re.compile(r"^(?:Hint|Existing" + ROCQ_BLANK + r"+(?:Instance|Class))" + ROCQ_IDENT_AFTER, re.S)
LTAC_RE = re.compile(r"^Ltac2?" + ROCQ_IDENT_AFTER)
DECL_RE = re.compile(r"^(" + "|".join(DECL_KW) + r")" + ROCQ_IDENT_AFTER + r"(.*)$", re.S)
#: `Proof using ...`, its `using` a whole word after Rocq's blanks (`Proof using\u0323.`, `Proof using\u00a0x.` and
#: `Proof using'.` are `Proof <term>.`, as Rocq 9.2 reads them); parse_file keeps no list that holds a HIDDEN_BLANK_RE
#: character, which census.py and gen_v.py would split by Python's white space where Rocq reads one name (`x\u00a0y`).
PROOF_USING_RE = re.compile(r"^" + ROCQ_BLANK + r"*Proof" + ROCQ_BLANK + r"+using" + ROCQ_IDENT_AFTER + r"([^.]*)\.",
                            re.S)


def _top_level_split(s, seps):
    """Yield spans of `s` split on `seps` at bracket depth 0."""
    depth = 0
    last = 0
    i = 0
    while i < len(s):
        c = s[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0:
            for sep in seps:
                if s.startswith(sep, i):
                    yield (last, i)
                    last = i + len(sep)
                    i += len(sep) - 1
                    break
        i += 1
    yield (last, len(s))


def _find_top(s, sub, start=0):
    """Offset of `sub` in `s` at bracket depth 0, or -1."""
    depth = 0
    i = 0
    while i < len(s):
        c = s[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and i >= start and s.startswith(sub, i):
            return i
        i += 1
    return -1


def _constructors(body):
    """Constructor names of an `Inductive`/`Variant` body (the text after `:=`)."""
    names = []
    for a, b in _top_level_split(body, ["|"]):
        chunk = body[a:b].strip()
        if not chunk:
            continue
        m = re.match(r"^(" + IDENT + r")\b", chunk)
        if m and ":" in chunk or (m and "forall" in chunk):
            names.append(m.group(1))
        elif m:
            names.append(m.group(1))
    return names


def parse_binders(text, ident_re=IDENT_RE):
    """Binder groups of a `Variable`/`Context`/`Hypothesis` command.

    Returns [(names, type text, open bracket)]; the bracket is `(`, `{`, `[`, `` ` ``
    or `` for the unbracketed `Variable x y : T` form.  A name is what `ident_re` finds:
    IDENT_RE, as parse_file and the index read every name, or ROCQ_IDENT_RE for a whole
    Rocq identifier.
    """
    s = text.strip(ROCQ_BLANKS)
    out = []
    i = 0
    if not s.startswith(("(", "{", "[", "`")):
        k = _find_top(s, ":")
        if k < 0:
            return [([n for n in ident_re.findall(s)], "", "")]
        return [([n for n in ident_re.findall(s[:k])], s[k + 1:].strip(), "")]
    while i < len(s):
        if s[i] in ROCQ_BLANKS:
            i += 1
            continue
        br = ""
        if s[i] == "`":
            br = "`"
            i += 1
            if i < len(s) and s[i] in "({":
                br += s[i]
        if i >= len(s):
            break
        if s[i] not in "({[":
            break
        if not br:
            br = s[i]
        depth = 0
        j = i
        while j < len(s):
            if s[j] in "({[":
                depth += 1
            elif s[j] in ")}]":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        inner = s[i + 1:j]
        k = _find_top(inner, ":")
        if k < 0:
            out.append(([n for n in ident_re.findall(inner)[:1]], inner.strip(), br))
        else:
            out.append(([n for n in ident_re.findall(inner[:k])],
                        inner[k + 1:].strip(), br))
        i = j + 1
    return out


#: What opens and closes a nesting in a declaration's text (`outer_text`), each closer with what it closes; what may
#: stand between a type's `:=` and its field block, the name of its constructor; a `with` that starts a block of a
#: mutual type; the attributes before a field; where a field's type ends (its body, its priority `| 2`, its `where`
#: notation); and a `where` (groups.py's where_strings and library_commands read it too).
_NEST_RE = re.compile(r"[()\[\]{}]|" + TOKEN_BEFORE + r"(?:match|end|let|in)" + TOKEN_AFTER)
_OPENERS = {")": "(", "]": "[", "}": "{", "end": "match", "in": "let"}
_FIELD_BLOCK_RE = re.compile(ROCQ_BLANK + r"*(?:(" + ROCQ_IDENT + r")" + ROCQ_BLANK + r"*)?")
_WITH_RE = re.compile(TOKEN_BEFORE + r"with" + TOKEN_AFTER)
_ATTRIBUTES_RE = re.compile(ROCQ_BLANK + r"*(?:#\[[^\]]*\]" + ROCQ_BLANK + r"*)*")
_FIELD_TYPE_END_RE = re.compile(r":=|\||" + TOKEN_BEFORE + r"where" + TOKEN_AFTER)
WHERE_RE = re.compile(TOKEN_BEFORE + r"where" + TOKEN_AFTER)


def outer_text(text):
    """A blanked declaration's `text` with what nests in it blanked: what brackets, `match ... end` and `let ... in`
    hold, so a constructor, a field or a `with` block is read only where the declaration declares one; a nesting that
    does not close runs to the end."""
    out = list(text)
    stack = []          # (opener, its offset)
    for m in _NEST_RE.finditer(text):
        word = m[0]
        if word in ("(", "[", "{", "match", "let"):
            stack.append((word, m.start()))
        elif stack and stack[-1][0] == _OPENERS[word]:
            start = stack.pop()[1]
            if not stack:
                out[start:m.end()] = " " * (m.end() - start)
    if stack:
        out[stack[0][1]:] = " " * (len(out) - stack[0][1])
    return "".join(out)


#: `:=` or what opens and closes a nesting (`assigns`).
_ASSIGNS_RE = re.compile(r":=|" + _NEST_RE.pattern)


def assigns(text):
    """Whether a blanked declaration's `text` holds a `:=` that nests in nothing: whether `":=" in outer_text(text)`,
    read up to the first such `:=` only, with outer_text's nesting."""
    stack = []          # the openers
    for m in _ASSIGNS_RE.finditer(text):
        word = m[0]
        if word == ":=":
            if not stack:
                return True
        elif word in ("(", "[", "{", "match", "let"):
            stack.append(word)
        elif stack and stack[-1] == _OPENERS[word]:
            stack.pop()
    return False


def record_fields(word, text):
    """The constructors and the fields a `Record`, `Structure` or `Class` command declares, or an `Inductive`,
    `CoInductive` or `Variant` command with a record's syntax, from its `text` (from its keyword `word`, blanked, up to
    its final `.`): (the name of each field block's constructor, where it names one; its fields, each as (its name,
    whether it carries a `where` notation, its type after `:>` up to a `:=`, `|` or `where` when it declares a
    coercion, else None)).  In each of its blocks (`with` blocks too) whose body, after its `:=`, is a field block (`{
    ... }`, after the name of its constructor, if any), each field where it nests in nothing in the block, its name
    read as a whole Rocq identifier after any attributes (`#[canonical=no] False : Prop`); and a definitional class's
    one field (`Class C := f : T`).  None when a field it cannot read so may be declared: a Record, Structure or Class
    block with no `:=` or no field block, a field block that does not close, a field with no name.  It is the one
    reader of a type's fields: of parse_file (a record's constructors), and of groups.py's refusal of a field
    (`library_commands`) and exact rule (`redefinitions`)."""
    outer = outer_text(text)
    starts = [0] + [m.start() for m in _WITH_RE.finditer(outer)]
    constructors, fields = [], []
    for start, end in zip(starts, starts[1:] + [len(text)]):
        assign = outer.find(":=", start, end)
        if assign < 0:
            if word in RECORD_KW:
                return None
            continue
        block = _FIELD_BLOCK_RE.match(text, assign + 2)
        brace = block.end()
        if brace < end and text[brace] == "{":
            depth, parts, mark = 0, [], brace + 1
            for k in range(brace, end):
                if text[k] in "([{":
                    depth += 1
                elif text[k] in ")]}":
                    depth -= 1
                    if not depth:
                        parts.append(text[mark:k])
                        break
                elif text[k] == ";" and depth == 1:
                    parts.append(text[mark:k])
                    mark = k + 1
            else:
                return None
            if block[1]:
                constructors.append(block[1])
        elif word == "Class":
            parts = [text[assign + 2:end]]
        elif word in RECORD_KW:
            return None
        else:
            continue
        for part in parts:
            if part.strip(ROCQ_BLANKS):
                name = ROCQ_IDENT_RE.match(part, _ATTRIBUTES_RE.match(part).end())
                if name is None:
                    return None
                coercion = part.find(":>", name.end())
                coercion = None if coercion < 0 else _FIELD_TYPE_END_RE.split(part[coercion + 2:], 1)[0]
                fields.append((name[0], WHERE_RE.search(part) is not None, coercion))
    return constructors, fields


def parse_file(path, module, src=None):
    if src is None:
        with open(path, encoding="utf8", errors="replace") as fh:
            src = fh.read()
    vf = VFile(path, module, src)
    bl = vf.blank
    sents = split_sentences(bl)
    sections = []
    modules = []
    i = 0
    while i < len(sents):
        a, b = sents[i]
        raw = bl[a:b]
        body = raw.rstrip()
        if body.endswith("."):
            body = body[:-1]
        head = body.lstrip("\ufeff").lstrip()      # a file's byte-order mark stands before its first command

        def mk(kind, **kw):
            kw.setdefault("start", a)
            kw.setdefault("end", b)
            kw.setdefault("line", vf.lineno(a))
            kw.setdefault("endline", vf.lineno(b - 1))
            kw.setdefault("text", vf.src[a:b])
            kw.setdefault("module", module)
            kw.setdefault("sections", list(sections))
            kw.setdefault("modules", list(modules))
            return Item(kind=kind, **kw)

        m = REQ_RE.match(body)
        if m and head.startswith(("From ", "Require")):
            frm, how, rest = m.group(1), m.group(2) or "", m.group(3)
            mods = [w for w in ROCQ_BLANK_RUN_RE.split(rest) if w]
            full = [((frm + "." + w) if frm else w) for w in mods]
            kind = {"Import": "import", "Export": "export"}.get(how, "require")
            for f in full:
                vf.requires.append((kind, f))
            vf.items.append(mk("require", names=full, name=how or "", kw=kind))
            i += 1
            continue

        m = IMPORT_RE.match(body)
        if m and head.split(None, 1)[0] in ("Import", "Export"):
            how = m.group(1)
            mods = [w for w in ROCQ_BLANK_RUN_RE.split(m.group(2)) if w]
            kind = "import" if how == "Import" else "export"
            for f in mods:
                vf.requires.append((kind, f))
            vf.items.append(mk("require", names=mods, name=how, kw=kind))
            i += 1
            continue

        lead = Lead(body)
        if lead.undone:
            # `Fail ...` and `Succeed ...` run the command and undo it
            vf.items.append(mk("other", lead=lead))
            i += 1
            continue
        stripped = body[lead.end:]
        is_local = lead.is_local_decl

        # after a bullet, a brace or a goal selector a proof is open, and Rocq opens no Section or Module there; before
        # a name, Export is the Export command (`Time Export Section S.` exports the modules Section and S)
        m = None if lead.in_proof or "Export" in lead.words else SECTION_RE.match(stripped)
        if m:
            vf.items.append(mk("section_open", name=m.group(1)))
            sections.append(m.group(1))
            i += 1
            continue

        m = END_RE.match(stripped)
        if m:
            nm = m.group(1)
            if sections and sections[-1] == nm:
                sections.pop()
                vf.items.append(mk("section_close", name=nm))
            elif modules and modules[-1] == nm:
                modules.pop()
                vf.items.append(mk("module_close", name=nm))
            else:
                if sections:
                    sections.pop()
                vf.items.append(mk("section_close", name=nm))
            i += 1
            continue

        m = None if lead.in_proof or "Export" in lead.words else MODULE_RE.match(stripped)
        if m:
            nm = m.group(1)
            rest = m.group(2) or ""
            if ":=" in rest:            # module alias / application, no scope
                vf.items.append(mk("other", name=nm, lead=lead))
            else:
                vf.items.append(mk("module_open", name=nm))
                modules.append(nm)
            i += 1
            continue

        if NOTATION_RE.match(stripped):
            mm = re.match(r"^\s*(?:Tactic\s+Notation|Notation|Abbreviation|"
                          r"Infix)\s+(.*)$",
                          stripped, re.S)
            nm = None
            nbody = None
            if mm:
                rest = mm.group(1).strip()
                k = _find_top(rest, ":=")
                if k >= 0:
                    lhs, nbody = rest[:k].strip(), rest[k + 2:].strip()
                    mi = re.match(r"^(" + IDENT + r")\b", lhs)
                    if mi:
                        nm = mi.group(1)
            vf.items.append(mk("notation", name=nm, notation_body=nbody,
                               is_local=is_local, lead=lead))
            i += 1
            continue

        if LTAC_RE.match(stripped):
            mm = re.match(r"^Ltac2?" + ROCQ_BLANK + r"+(?:Notation" + ROCQ_BLANK + r"+)?(" + QID + r")", stripped)
            nm = mm.group(1) if mm else None
            k = _find_top(stripped, ":=")
            if k < 0:
                k = _find_top(stripped, "::=")
            lbody = stripped[k + 2:] if k >= 0 else ""
            vf.items.append(mk("ltac", name=nm, notation_body=lbody, is_local=is_local))
            i += 1
            continue

        m = ARGS_RE.match(stripped)
        if m:
            vf.items.append(mk("arguments", name=m.group(1)))
            i += 1
            continue

        if HINT_RE.match(stripped):
            vf.items.append(mk("hint"))
            i += 1
            continue

        if BINDER_RE.match(stripped):
            kw = re.match(r"^\s*(\S+)", stripped).group(1)
            mm = re.match(r"^\s*\S+\s+(.*)$", stripped, re.S)
            groups = parse_binders(mm.group(1)) if mm else []
            names = [n for g in groups for n in g[0]]
            kind = {"Variable": "variable", "Variables": "variable",
                    "Context": "context", "Hypothesis": "hypothesis",
                    "Hypotheses": "hypothesis", "Let": "let"}.get(kw, "other")
            if kind == "let":
                # `Let x := e.` (or `Let Fixpoint x ...`) is a definition in the section; keep it as a decl too
                mm2 = re.match(r"^\s*Let\s+(?:(?:Co)?Fixpoint\s+)?(" + IDENT + r")", stripped)
                vf.items.append(mk("let", name=mm2.group(1) if mm2 else None,
                                   kw="Let", is_local=is_local))
                i += 1
                continue
            vf.items.append(mk(kind, names=names, kw=kw, is_local=is_local,
                               args=groups, lead=lead))
            i += 1
            continue

        mkw = DECL_RE.match(stripped)
        if mkw:
            kw = mkw.group(1)
            rest = mkw.group(2)
            mn = re.match(r"\s*(" + IDENT + r")", rest)
            nm = mn.group(1) if mn else None
            assign = _find_top(rest, ":=")
            end_i = i
            proof_txt = ""
            pusing = None
            inner = []
            ended = ":=" if assign >= 0 else None
            needs_proof = kw in PROOF_KW or assign < 0
            if needs_proof:
                ended = None
                j = i + 1
                while j < len(sents):
                    sentence = bl[sents[j][0]:sents[j][1]]
                    sentence_head = command_head(sentence)
                    inner_lead, word = sentence_head
                    if not inner_lead.undone and word in DECL_KW + SCOPE_KW:
                        inner.append(sents[j] + sentence_head)
                    ended = terminator(sentence, sentence_head)
                    if ended:
                        break
                    j += 1
                if j < len(sents):
                    end_i = j
                    proof_txt = vf.src[sents[i + 1][0]:sents[j][1]] if j > i else ""
                    pm = PROOF_USING_RE.match(bl[sents[i + 1][0]:sents[i + 1][1]]) \
                        if j > i else None
                    if pm and not HIDDEN_BLANK_RE.search(pm[1]):
                        pusing = pm.group(1).strip()
                else:
                    end_i = i
                    inner = []
            cons = []
            if kw in TYPE_KW and assign >= 0:
                if kw in RECORD_KW:
                    # the record's constructors and fields, each by its ASCII prefix, as the index reads every name
                    record = record_fields(kw, stripped) or ((), ())
                    cons = [m.group() for m in map(IDENT_RE.match, [*record[0], *(f[0] for f in record[1])]) if m]
                else:
                    cons = _constructors(rest[assign + 2:])
            a2, b2 = sents[i][0], sents[end_i][1]
            it = mk("decl", name=nm, kw=kw, constructors=cons, is_local=is_local,
                    lead=lead, terminator=ended, inner=inner, proof=proof_txt, proof_using=pusing,
                    stmt=vf.src[a2:sents[i][1]], start=a2, end=b2,
                    line=vf.lineno(a2), endline=vf.lineno(b2 - 1),
                    text=vf.src[a2:b2])
            vf.items.append(it)
            i = end_i + 1
            continue

        vf.items.append(mk("other", lead=lead))
        i += 1
    return vf


# --------------------------------------------------------------- the index

class Index(object):
    """Every declaration of the tree, and name resolution for one file."""

    def __init__(self, root, pkg, only=None, profile=None, twin_dir="BudgetWit"):
        self.root = os.fspath(root)
        self.pkg = pkg
        self.profile = profile
        self.twin_dir = twin_dir
        self.files = {}            # module -> VFile
        self.by_full = {}          # full name -> Item
        self.module_names = defaultdict(dict)   # module -> {short: exported full}
        self.file_names = defaultdict(dict)     # module -> {short: full}, locals too
        self.short = defaultdict(list)          # short name -> [full]
        self._resolved = {}
        self._rawcache = {}
        self._aliascache = {}
        self._modcands = {}        # name -> the modules _full_module may take for it, in self.files' order
        self.mod_by_suffix = defaultdict(list)
        paths = []
        for d, dirs, fs in os.walk(root):
            dirs[:] = sorted(n for n in dirs if n != twin_dir)
            for f in sorted(fs):
                if f.endswith(".v"):
                    paths.append(os.path.join(d, f))
        for p in sorted(paths):
            rel = os.path.relpath(p, root)[:-2].replace(os.sep, ".")
            mod = pkg + "." + rel
            if only is not None and rel.split(".")[0] not in only:
                continue
            self.files[mod] = None
            self._path = getattr(self, "_path", {})
            self._path[mod] = p
        for mod in self.files:
            self.load(mod)
        for mod in self.files:
            parts = mod.split(".")
            for k in range(1, len(parts) + 1):
                self.mod_by_suffix[".".join(parts[-k:])].append(mod)

    def load(self, mod):
        if self.files.get(mod) is not None:
            return self.files[mod]
        vf = parse_file(self._path[mod], mod)
        self.files[mod] = vf
        tbl = self.module_names[mod]
        loc = self.file_names[mod]
        rank = {"decl": 3, "let": 2, "ltac": 1, "notation": 0}
        for it in vf.items:
            if it.kind in ("decl", "let", "ltac", "notation") and it.name:
                full = it.full
                # A local notation can have
                # the same qualified name as the inductive it abbreviates.  The
                # declaration is what the name means; the notation is an alias of it.
                old = self.by_full.get(full)
                if old is None or rank[it.kind] >= rank[old.kind]:
                    self.by_full[full] = it
                short = full[len(mod) + 1:]
                loc[short] = full
                # A `Local` notation or tactic, or one declared inside a `Section`,
                # is gone for an importer: Rocq scopes it to the section / the file.
                hidden = (it.kind in ("notation", "ltac")
                          and (it.is_local or it.sections)
                          and not re.match(r"^\s*Global\b", it.text))
                if not hidden:
                    tbl[short] = full
                    self.short[it.name].append(full)
                for c in (it.constructors or []):
                    cfull = ".".join([mod] + list(it.modules or []) + [c])
                    self.by_full.setdefault(cfull, it)
                    loc.setdefault(cfull[len(mod) + 1:], cfull)
                    tbl.setdefault(cfull[len(mod) + 1:], cfull)
                    self.short[c].append(cfull)
        return vf

    def alias(self, full, _depth=0):
        """Follow a `Notation x := (@y ...)` alias to the declaration it names."""
        if _depth == 0:
            got = self._aliascache.get(full)
            if got is not None:
                return got
            got = self._alias_un(full, 0)
            self._aliascache[full] = got
            return got
        return self._alias_un(full, _depth)

    def _alias_un(self, full, _depth):
        it = self.by_full.get(full)
        if it is None or it.kind != "notation" or _depth > 8:
            return full
        body = it.notation_body or ""
        m = REF_RE.search(blank_text(body))
        if not m:
            return full
        head = m.group(1)
        if head == it.name:
            # A self-named notation abbreviates the imported declaration.
            tgt = self.scope(it.module).get(head)
            return tgt or full
        tgt = self.resolve(head, it.module)
        if tgt is None or tgt == full:
            return full
        return self.alias(tgt, _depth + 1)

    # ---- imports

    def import_seq(self, mod, _seen=None, _top=True):
        """Modules whose names are unqualified in `mod`, in effect order.

        Last entry wins.  `Require Import A` brings A's `Export`ed modules first, then
        A; a plain `Require` brings nothing unqualified but still loads A.
        """
        key = ("seq", mod)
        if key in self._resolved:
            return self._resolved[key]
        seen = set() if _seen is None else _seen
        out = []
        vf = self.files.get(mod)
        if vf is None:
            return out
        if vf is None:
            return out
        for kind, name in vf.requires:
            full = self._full_module(name, mod)
            if full is None:
                continue
            if kind == "require":
                continue
            if full in seen:
                out = [o for o in out if o != full]
            seen.add(full)
            out.extend(self.export_seq(full, set()))
            out.append(full)
        self._resolved[key] = out
        return out

    def export_seq(self, mod, seen):
        """Modules `mod` re-exports, in effect order."""
        if mod in seen:
            return []
        seen.add(mod)
        vf = self.files.get(mod)
        if vf is None:
            return []
        out = []
        for kind, name in vf.requires:
            if kind != "export":
                continue
            full = self._full_module(name, mod)
            if full is None:
                continue
            out.extend(self.export_seq(full, seen))
            out.append(full)
        return out

    def _full_module(self, name, here):
        if name in self.files:
            return name
        cands = self._modcands.get(name)
        if cands is None:
            cands = self._modcands[name] = [m for m in self.files if m == name or m.endswith("." + name)]
        if len(cands) == 1:
            return cands[0]
        if cands:
            # prefer the one in the same directory branch as `here`
            pre = here.rsplit(".", 1)[0]
            same = [c for c in cands if c.startswith(pre + ".")]
            if len(same) == 1:
                return same[0]
            return min(cands, key=len)
        return None

    # ---- resolution

    def scope(self, mod):
        """{short name -> full name} visible unqualified in `mod`, last import wins."""
        key = ("scope", mod)
        if key in self._resolved:
            return self._resolved[key]
        tbl = {}
        for m in self.import_seq(mod):
            tbl.update(self.module_names.get(m, {}))
        self._resolved[key] = tbl
        return tbl

    def mod_rank(self, mod):
        """{module: rank} for `mod`; a later import outranks an earlier one."""
        key = ("rank", mod)
        if key in self._resolved:
            return self._resolved[key]
        rank = {}
        for i, m in enumerate(self.import_seq(mod)):
            rank[m] = i + 1000
        vf = self.files.get(mod)
        for kind, name in (vf.requires if vf else []):
            f = self._full_module(name, mod)
            if f and f not in rank:
                rank[f] = 1
        rank[mod] = 10 ** 6
        self._resolved[key] = rank
        return rank

    def lookup_qualified(self, name, mod):
        """Resolve a partly qualified `A.b.c` as written in `mod`.

        Tried right to left: the longest module prefix that names a module of the
        tree wins, and among several modules with that suffix the one imported last.
        """
        parts = name.split(".")
        rank = self.mod_rank(mod)
        best = None
        best_score = None
        for i in range(len(parts) - 1, 0, -1):
            modpart = ".".join(parts[:i])
            short = ".".join(parts[i:])
            for cand in self.mod_by_suffix.get(modpart, ()):
                tbl = self.module_names.get(cand)
                if not tbl or short not in tbl:
                    continue
                score = (i, rank.get(cand, 0))
                if best_score is None or score > best_score:
                    best_score = score
                    best = tbl[short]
            if best is not None:
                return best
        return None

    def resolve(self, name, mod, local=None, follow=True):
        """Resolve `name` as written in module `mod`.  Returns a full name or None.

        `local` is a {name: full} of names bound in the file itself that take
        precedence over imports.  With `follow`, a `Notation` alias is followed to the
        declaration it abbreviates, including same-named local aliases).
        """
        got = self._resolve_raw(name, mod, local)
        if got is not None and follow:
            return self.alias(got)
        return got

    def _resolve_raw(self, name, mod, local=None):
        if local and name in local:
            return local[name]
        key = (mod, name)
        if key in self._rawcache:
            return self._rawcache[key]
        got = self._resolve_raw_un(name, mod)
        self._rawcache[key] = got
        return got

    def _resolve_raw_un(self, name, mod):
        own = self.file_names.get(mod, {})
        if name in own:
            return own[name]
        sc = self.scope(mod)
        if name in sc:
            return sc[name]
        if "." in name:
            got = self.lookup_qualified(name, mod)
            if got is not None:
                return got
            if name in self.by_full:
                return name
        return None


def references(text):
    """Every identifier occurrence of `text` (already blanked), with spans."""
    return [(m.group(1), m.start(1), m.end(1)) for m in REF_RE.finditer(text)]


BINDER_HINT_RE = re.compile(
    r"(?:\bintros?\b|\bforall\b|\bfun\b|\bintro\b|\bexists\b|\bdestruct\b.*?\bas\b|"
    r"\bas\b|\bset\b|\bpose\b|\bremember\b|\bassert\b)\s+([^.;|]*)")


def bound_names(text):
    """Over-approximate the names a proof script binds locally.

    Over-approximating is the safe side: a name taken for a binder is left alone by the
    generator, so a wrong guess shows up as a build error, never as a silent rename.
    """
    out = set()
    for m in BINDER_HINT_RE.finditer(text):
        for nm in IDENT_RE.findall(m.group(1)):
            out.add(nm)
    for m in re.finditer(r"[({\[]\s*(" + IDENT + r"(?:\s+" + IDENT + r")*)\s*:[^=]",
                         text):
        for nm in m.group(1).split():
            out.add(nm)
    return out


