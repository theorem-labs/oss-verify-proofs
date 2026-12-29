"""lint's rewritten rules against the base's (Dispatch issue OSSV-1032, its plan's section 4: T1, T2 and T4; and the
rule model-import).

The change of OSSV-1032 makes the per-file rules, check_paths and model-import faster and keeps every verdict: each
finding, in its order, and each output of `oft lint`.  These tests were written before it, at its first base, main
after pull request #4125; the copies below are the base's after pull request #4462, the merge base after main was
merged forward (only check_paths differs between the two: pull request #4138 removed its opam-name check), but
scan_shapes', which is the base's after pull request #4523, the merge base after main was merged forward again:
between the two, pull request #4241 changed scan_shapes and FORBIDDEN_IN_PROOFS, which the copies read from lint, and
no other definition that a copy holds.  The tests pass at that base, but ten: nine written or rewritten with the
change, which read a name or a signature the base's lint does not have, and so cannot pass there: ReferenceRules'
test_strip, test_sentence_starts, test_rule_word_matches and test_rule_word_scan (the strip, the sentence starts and
the word searches the rules share, W3), and its test_assumptions_outside_sections, test_file_commands and
test_lexer_doubts (whose functions take that strip), and PathsPool's test_four_processes_give_what_one_gives and
test_read_leaves_the_bytes_of_a_path_it_does_not_admit (check_paths' jobs and read, W1 and W2); and ReferenceRules'
test_scan_links, whose copy carries a later change (below) that reads lint.GHCR_OWN_NAMES and lint.GHCR_NAME_TAIL.
ReferenceRules holds a copy of the base's version of each function the change rewrites, and compares lint's function
with it on planted inputs and on a sample of this repository's files; its test_scan_licence, written with the change's
search below a proof file's head (scan_licence), passes at the base too.  test_rule_word_scan compares lint's word
scans with the alternations of whole words that the change built before it factored them (a copy of the pull
request's head before its word scan was factored, the one copy that is not the base's).
ReferenceRules' scan_proof takes OSSV-523's exception too: a Parameter of a sealed tie passes (lint._sealed_parameters).
Its copies read lint's patterns and lint._apart, which read a flag or a word joined to a Timeout's number, and its copy
of timeout_violations counts a Timeout only where lint._Strip(code).lead(at).timeouts holds it (OSSV-523).
The copy also calls lint._module_type_sentences: library and sealed module types in Include, Module Type sentences
holding `:=` and sentences holding `<+` are refused; Proofs pins that rule independently.
PathsPool compares check_paths with the base's copy on a tree that holds one of each of its findings, on one process
and on four, and holds read, which leaves the bytes of a path it does not admit unread.  PooledEqualsSerial runs `oft
lint` on one process and on four over a tree with a positive of each per-file rule and of each byte check, and
compares the two runs' outputs.  ModelImportRule, written after main was merged forward (main put five fuzz targets
at a model of their own, so that model-import reads every Rocq file of the tree), compares check_model_import with the
base's copy on the trees of test_lint.ModelImport and on more, on one process, on four and with a scope, and on this
repository's whole file list with a sample of its files judged; it passes at the base.

Each private-data shape here is built at run time, as test_lint.py builds them, so that this file holds none; so are
the NUL byte and the ELF header."""
import contextlib
import hashlib
import io
import itertools
import json
import os
import re
import stat
import tempfile
import unittest
import urllib.parse
from unittest import mock

from oft import facts, layout, lint, names, paths, proofrule, rocq, unitmodel, urls
from oft.tests import helpers, test_lint
from oft.tests.helpers import REPO, tree

# the bytes no source file may hold, built here
NUL = chr(0)
ELF = bytes([0x7F]) + b"ELF" + bytes([2, 1, 1])


# ------------------------------------------------------------------ the base's functions
#
# Each function below copies its namesake in tools/oft/lint.py at the base, but for the departures below and two
# changes that keep what it computes: each module-level name of lint it reads is read as lint.<name> (and lint's
# modules, facts, layout, names, paths, rocq, unitmodel and urls, and the contracts that check_model_import imports, as
# oft's own), and each line that the prefix makes longer, or whose call it moves, is wrapped or aligned again.  A copy
# calls the copies of the other rewritten functions, with these departures, some of which change what a copy computes:
# scan_shapes calls lint._shapes_in and lint._gh_aw_docker_host; scan_proof calls lint._sealed_parameters; scan_proof,
# _file_commands and _lexer_doubts search lint._apart's text; _assumptions_outside_sections, _file_commands and
# timeout_violations read lint's typed, bounded lead (lint._Lead), so the copy of _assumptions_outside_sections opens
# no Section or Module after an attribute, a bullet, a brace, a goal selector or Export, where the base opened one;
# scan_wall_clock gives lint._lexer_doubts.  These shared helpers make the comparisons compatibility checks, not
# independent evidence that the parser is safe.  The direct Proofs and budgetwit tests pin the required behavior,
# including selector data and structural openings.  Three copies also carry a later change, which each one's heading
# names: check_paths judges a symbolic link and a derived file as lint does since the lane exemption was removed,
# scan_links takes OSS Verify's test image as an image of ours, by its exact name, as lint does since it admits it, and
# scan_licence judges a file of the shared proof library, common/, as lint does since that library is there.
# The copies read lint's lead, _apart, _LTAC_PROFILE, WALL_CLOCK, TIMEOUT_COMMAND and _sealed_parameters, which take
# only Rocq's blanks between two words (test_scan_proof_on_blanks_between_words), and FORBIDDEN_IN_PROOFS and
# FILE_WORDS, which take re's `\s`; the copy of _lexer_doubts, as lint's, splits a notation's string at lint._BLANKS.

# tools/oft/lint.py on main after pull request #4523: scan_shapes, which pull request #4241 (OSSV-1041) changed
# after pull request #4462 (a symbol table's keys)
def scan_shapes(text, where, source=False, internal=False, email_text=None, internal_port_lines=frozenset(),
                host_paths=True, own_library=lint._no_library, internal_port_source=False):
    """private-data.  Upstream copies (source=True) keep their authors'
    addresses and their own example addresses, so there only paths, keys,
    tokens and private repository names count.  In a directory no release
    carries (internal=True, internal_only) only a credential counts -- a key,
    a token and a URL's user information: the shapes that name a place are
    what the rule keeps out of a release, and these files are cut before one.
    email_text, when given, is the
    text the e-mail check reads instead: a proof's .v file with its string
    literals blanked, because an encoded payload holds random runs of an
    address's shape.  Everything else is still searched inside those strings.
    host_paths=False leaves host paths out for a change ledger, which records
    where its inputs live and is removed by release-tree; every other shape
    still counts.  own_library: a function of a line's number, the repository
    names that line may name as its private project's own library's
    (_own_library).  internal_port_source: every line may name the port's
    internal copy as owner/name, as a private project's source copy may
    (_internal_port_source); else only the lines of internal_port_lines may,
    as a repository key's value."""
    out = []
    # a key and a token are literal credential material: they count wherever they are written
    rx = [("a private key", lint.PRIVATE_KEY), ("an access token", lint.TOKEN)]
    names = []
    if not internal:
        rx = ([("a host path", lint.HOST_PATH)] if host_paths else []) + rx
        names = [("a private repository's name", lint.REPOSITORY_PATH)]
        if not source:
            rx += [("a private address", lint.PRIVATE_IP)]
            names += [("a private host name", lint.PRIVATE_HOST_NAME)]
    markdown = urls.MARKDOWN.search(where) is not None
    # the patterns this text can match in; an unescaped variant of a line, which may hold a name the text does not,
    # is asked again below
    rx_here, names_here = lint._shapes_in(text, rx), lint._shapes_in(text, names)
    table_lines = lint._symbol_table_lines(text, where)
    for no, line in enumerate(text.split("\n"), 1):
        for what, r in rx_here:
            for m in r.finditer(line):
                out.append(lint.Finding("private-data", "%s:%d" % (where, no), what, key=lint._key(m.group())))
        seen, variants = set(), [line]
        if markdown:
            variants.append(urls.unescape_markdown(line))
        variants += [urllib.parse.unquote(urls.unescape(v)) for v in variants if "%" in v or "&" in v]
        for variant in dict.fromkeys(variants):
            for what, r in names_here if variant is line else lint._shapes_in(variant, names):
                for m in r.finditer(variant):
                    if r is lint.REPOSITORY_PATH:
                        if lint._github_org_page(variant, m):
                            continue
                        name = (m.group(1) or m.group(2)).lower().rstrip(".").removesuffix(".git")
                        bare = m.group(1) is not None and m.group()[:1].lower() == "t"
                        if name in lint.PUBLIC_REPOS or name in own_library(no) or (
                                bare and name == lint.INTERNAL_PORT_REPO and (internal_port_source or (
                                    no in internal_port_lines and lint._repository_value(variant, m)))):
                            continue
                    if r is lint.PRIVATE_HOST_NAME and (lint._ordinary_code_name(where, variant, m) or (
                            variant is line and (lint._gh_aw_docker_host(where, line, m)
                                                 or no in table_lines and lint._symbol_table_key(variant, m)))):
                        continue
                    if m.group().lower() not in seen:
                        seen.add(m.group().lower())
                        out.append(lint.Finding("private-data", "%s:%d" % (where, no), what,
                                                key=lint._key(m.group())))
    if not source:
        mail = text if email_text is None else email_text
        for no, line in enumerate(mail.split("\n") if "@" in mail else (), 1):
            for m in lint.EMAIL.finditer(line) if "@" in line else ():
                if lint.EMAIL_OK.search(m.group()):
                    continue
                # user:password@host or user@host after a scheme's //: a URL's user information, which can be
                # a credential, and which no exception for an address clears
                if lint.URL_USERINFO_BEFORE.search(line[:m.start()]):
                    what = "a URL's user information"
                elif internal:
                    # internal_only: a plain address names a place, and release_tree cuts the directory whole
                    # before a release, so the rule does not read one there.  A URL's user information names no
                    # place: it is a live credential wherever it is written, as a key and a token are.
                    continue
                else:
                    what = "an e-mail address"
                out.append(lint.Finding("private-data", "%s:%d" % (where, no), what, key=lint._key(m.group())))
    return out


# tools/oft/lint.py on main after pull request #4462: link_targets
def link_targets(text, where):
    """(link, target) of each link a reader can follow in text, the file at where (urls.links): an absolute URL alone,
    and a Markdown or HTML link against each page that shows the file (_bases), in that order.  target is what a
    browser opens for it (urls.parse): None for a link that opens nothing, and False for one that urls.parse cannot
    read for sure.  What scan_links judges, and what write_inputs asks of the facts' URLs for a project's files."""
    bases = None
    for link in urls.links(text, bool(urls.MARKDOWN.search(where))):
        if link.kind == "link":
            bases = bases or lint._bases(where)
        for base in (bases if link.kind == "link" else [None]):
            try:
                target = urls.parse(link.ref, base)
            except urls.Unreadable:
                target = False
            yield link, target


# tools/oft/lint.py on main after pull request #4462: scan_links.  Its call of link_targets, as the
# base wrote it, calls the copy above, not lint's, which the change rewrites.  Its one departure from the base: it
# takes a name of lint's GHCR_OWN_NAMES as an image of ours too where no `/`, `%` or `\` follows it, and names such a
# name's refusal with the rest of its name (lint.GHCR_NAME_TAIL), so that it and lint read a file that names OSS
# Verify's test image alike.
def scan_links(text, where, known, strict=True, own_library=lint._no_library):
    """links.  Every link a reader can follow (link_targets), judged by what a browser opens for it: an absolute URL
    alone, a Markdown or HTML link against each page that shows the file, and another reading of the same text
    (GitHub's extent of a bare URL, the text with character references decoded, a line of Markdown as GitHub shows
    its text) for privacy only.  A URL urls.parse cannot read for sure is refused wherever this rule reads; one that
    opens nothing, only in rendered text, docs and facts (strict), and only as an absolute URL.  One finding per line
    and target.  own_library: as scan_shapes takes it, of the link's line."""
    out, reported, judged = [], set(), set()
    for link, target in link_targets(text, where):
        key = (link.line, link.ref if target is None or target is False else str(target))
        if (key, link.kind == "reading") in judged:
            continue
        judged.add((key, link.kind == "reading"))
        if target is False:
            ok = False
        elif target is None:
            ok = link.kind != "url" or not strict
        else:
            ok = lint.judge(target, known, strict, full=link.kind != "reading", ref=link.ref,
                            own_library=own_library(link.line))
        if not ok and key not in reported:
            reported.add(key)
            out.append(lint.Finding("links", "%s:%d" % (where, link.line),
                                    "a link that is not on the allowlist: %s" % link.text))
    for no, line in enumerate(text.split("\n"), 1):
        for m in lint.GHCR.finditer(line):
            name = m.group(1)
            tail = lint.GHCR_NAME_TAIL.match(line, m.end()) if name in lint.GHCR_OWN_NAMES else None
            if not name.startswith("oss-fuzz-theorems-") and (name not in lint.GHCR_OWN_NAMES or tail):
                out.append(lint.Finding("links", "%s:%d" % (where, no), "an image that is not one of ours: %s"
                                        % (m.group() + (tail.group() if tail else ""))))
    return out


# tools/oft/lint.py on main after pull request #4462: _SENTENCE_END, which the change removes from
# lint (its rules search for lint._SENTENCE_DOT, which matches at the same places).  The copies of
# _assumptions_outside_sections and _lexer_doubts below read it here, by the name the base wrote,
# where the note above would have them read lint._SENTENCE_END, which lint no longer holds: that is their one
# departure from the note.  test_sentence_starts reads it here too.
_SENTENCE_END = re.compile(r"(?<!(?<!\.)\.)\.(?=[ \t\n\r])")


# tools/oft/lint.py on main after pull request #4462: _assumptions_outside_sections
def _assumptions_outside_sections(stripped, where):
    out, opened = [], []
    ends = [e.end() for e in _SENTENCE_END.finditer(stripped)]
    for start, stop in zip([0] + ends, ends + [len(stripped)]):
        lead = lint._Lead(stripped, start, stop)
        m = lint._SECTION_WORD.match(stripped, lead.end)
        if not m or m.start() >= stop:
            continue
        word = m.group(1)
        no = stripped.count("\n", 0, m.start()) + 1
        if word == "Reset":
            if not lint._LTAC_PROFILE.match(stripped, m.end()):
                out.append(lint.Finding("proofs", "%s:%d" % (where, no), "'Reset' goes back in the file, past an open "
                                        "Section too, which is not allowed in a proof"))
            continue
        if word == "Attributes":
            out.append(lint.Finding("proofs", "%s:%d" % (where, no), "'Attributes' sets attributes of the whole file "
                                    "(a deprecated or warn note prints wherever it is used), which is not allowed in "
                                    "a proof"))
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
            out.append(lint.Finding("proofs", "%s:%d" % (where, no),
                                    "%r outside a Section declares an axiom, which is not allowed in a proof" % word))
    return out


# tools/oft/lint.py on main after pull request #4462: _file_commands, which searches lint._apart's text (OSSV-523)
def _file_commands(stripped, where, rule, what):
    out, strip = [], lint._Strip(stripped)
    for m in lint.FILE_WORDS.finditer(lint._apart(stripped)):
        if m.group(1) and strip.lead(m.start()).end != m.start():
            continue
        no = stripped.count("\n", 0, m.start()) + 1
        word = " ".join(m.group().split())
        out.append(lint.Finding(rule, "%s:%d" % (where, no), "%r is not allowed in %s" % (word, what)))
    return out


# tools/oft/lint.py on main after pull request #4462: _lexer_doubts, which searches lint._apart's text (OSSV-523)
def _lexer_doubts(text, stripped, where):
    """The places where Rocq could lex text otherwise than rocq.strip does (see _TOKEN_DECLARATION)."""
    out = []
    for m in lint._COMMENT_AFTER.finditer(text) if ".(*" in text or "`(*" in text or ":(*" in text else ():
        if stripped[m.start()] == m.group() and stripped[m.end()] == " ":   # code, then a comment's `(*`
            out.append(lint.Finding("proofs", "%s:%d" % (where, text.count("\n", 0, m.end()) + 1),
                                    "a comment right after %r, which a token can take its '(' into, is not allowed "
                                    "in a proof" % m.group()))
    stop = 0
    for m in lint._TOKEN_DECLARATION.finditer(lint._apart(stripped)):
        before = m.string[m.start() - 1] if m.start() else " "
        if m.start() < stop or before.isalnum() or before == "_":
            continue
        end = _SENTENCE_END.search(stripped, m.end())   # the string literals of this sentence after the keyword
        stop, at = (end.start() if end else len(stripped)), m.end()
        for kind, piece, inside in rocq.tokens(text[at:stop]):
            if kind == "string" and not inside and lint._UNSAFE_TOKEN.search(piece, 1, len(piece) - 1):
                out.append(lint.Finding("proofs", "%s:%d" % (where, text.count("\n", 0, at) + 1),
                                        "a notation token with a '\"', or a '(' after anything but '.', '`' or ':', "
                                        "is not allowed in a proof", key=piece))
            if kind == "string" and not inside:
                for word in re.split(rf"[{lint._BLANKS}]+", piece[1:-1]):
                    token = word[1:-1] if len(word) > 2 and word[0] == word[-1] == "'" else word
                    if token.endswith(".") and token != "..":
                        out.append(lint.Finding("proofs", "%s:%d" % (where, text.count("\n", 0, at) + 1),
                                                "a notation token that ends in '.' is not allowed in a proof: these "
                                                "rules would end a sentence there", key=piece))
                        break
            at += len(piece)
    return out


# tools/oft/lint.py at the head of pull request #4214 before its word scan was factored: _rule_word_scan, the one
# copy here that is not the base's.  The change wrote it (the base, main after pull request #4462, searched each word
# pattern of its proof rules on its own: the base of
# test_rule_word_matches), and test_rule_word_scan compares lint's scans with the alternations of whole words it builds.
def _rule_word_scan(words):
    """A pattern that matches each of words where no word character precedes it, the longer words first."""
    return re.compile("|".join(r"%s(?<!\w%s)" % (word, word) for word in sorted(words, key=len, reverse=True)))


# tools/oft/lint.py on main after pull request #4883, the base of OSSV-523's pull request #4890: timeout_violations,
# but that a Timeout counts only where lint._Strip(code).lead(at).timeouts holds it, where the base's skipped one after
# `Default`. It reads lint's TIMEOUT_COMMAND and that lead, so it tells apart only a timeout_violations that reads them
# otherwise (one of pull request #4890's own commits did); test_lint's Proofs pin the lead itself
def timeout_violations(code, commented):
    lines = commented.split("\n")
    out = set()
    strip = lint._Strip(code)
    for regex in lint.WALL_CLOCK + (lint.TIMEOUT_COMMAND,):
        for m in regex.finditer(code):
            if regex is lint.TIMEOUT_COMMAND and m.start() not in strip.lead(m.start()).timeouts:
                continue
            no = code.count("\n", 0, m.start()) + 1
            if not lint.TIMEOUT_JUSTIFIED.search(lines[no - 1]):
                out.add((no, " ".join(m.group().split())))
    return sorted(out)


# tools/oft/lint.py on main after pull request #4462: scan_wall_clock, which calls the copy of timeout_violations above;
# and with OSSV-523's #4890 it gives lint's _lexer_doubts, the guard of its sentence ends, but where doubts is false
def scan_wall_clock(text, where, stripped=None, doubts=True):
    """The findings of the wall-clock check (timeout_violations, external_violations) on the Rocq file `text`."""
    out = lint._lexer_doubts(lint._Strip(text), where, "Rocq source") if doubts else []
    if "imeout" not in text and "external" not in text:
        return out
    stripped = rocq.strip(text) if stripped is None else stripped
    out += [lint.Finding("proofs", "%s:%d" % (where, no),
                        "'%s' is not allowed in Rocq source: a wall-clock limit can fail a check on a loaded machine "
                        "(keep one only on a line that ends with '(* timeout-ok: <why> *)')" % form)
           for no, form in timeout_violations(stripped, rocq.strip(text, comments=False))]
    out += [lint.Finding("proofs", "%s:%d" % (where, no),
                         "a Ltac2 @external may bind only a primitive of lint.EXTERNAL_ALLOWED (%s); this one binds %s"
                         % (", ".join('"%s" "%s"' % a for a in sorted(lint.EXTERNAL_ALLOWED)),
                            '"%s" "%s"' % prim if prim else "a primitive lint cannot read"))
            for no, prim in lint.external_violations(stripped, rocq.strip(text, strings=False))]
    return out


# tools/oft/lint.py on main after pull request #4462: scan_proof
# with OSSV-523's pull request #4854: the Parameter fields of a sealed tie pass, at the offsets lint._sealed_parameters
# finds in lint's _Strip of the text, which is rocq.strip's text, character for character (test_strip); and with
# OSSV-523's joined Timeout: it searches FORBIDDEN_IN_PROOFS in lint._apart's text (the note at the top)
def scan_proof(text, where):
    out = []
    stripped = rocq.strip(text)
    strip = lint._Strip(text)
    sealed = lint._sealed_parameters(strip)
    for m in lint.FORBIDDEN_IN_PROOFS.finditer(lint._apart(stripped)):
        if m.start() in sealed:
            continue
        no = stripped.count("\n", 0, m.start()) + 1
        word = " ".join(m.group().split())
        out.append(lint.Finding("proofs", "%s:%d" % (where, no), "%r is not allowed in a proof" % word))
    for m in lint.NOTE_ATTRIBUTE.finditer(stripped):
        no = stripped.count("\n", 0, m.start()) + 1
        out.append(lint.Finding("proofs", "%s:%d" % (where, no),
                                "the attribute %r is not allowed in a proof" % m.group(1)))
    out += (
        _assumptions_outside_sections(stripped, where)
        + _lexer_doubts(text, stripped, where)
        + _file_commands(stripped, where, "proofs", "a proof")
        + lint._module_type_sentences(strip, where)
    )
    return out + scan_wall_clock(text, where, stripped, doubts=False)


# tools/oft/lint.py on main after pull request #4462: check_paths, with pull request #3949's (OSSV-665) removal of the
# lane exemption: a symbolic link is a finding wherever it is, and so is a derived file
def check_paths(tree, files, unread=(), links=None):
    """paths, path by path: each file's name, and the bytes of each file on disk.  unread: the tracked files a sparse
    checkout leaves off disk (left_out).  Their names are judged as every other file's (pattern, project, harness,
    statement), so a stray path under a proof library still fails; their bytes are not read, and a symbolic link
    among them is a finding, since its target cannot be judged.  links: the paths of unread that git's index holds as
    symbolic links (index_links), or None to ask git here; a per-project run takes them from its input file.
    pr.yml's pull-request lint takes such a checkout (lint_files_left_out) only when it reads only the changed files,
    and the lint job then checks out each left-out file that changed: a file still left out did not change, and keeps
    the verdict its bytes had there.  The merge queue's lint reads the whole tree.  Each finding names its path, so a
    run gives it to the part of that path's project (project_of).  The rules over every name of the tree are
    check_tree_paths', and the size of each proof folder is check_proof_folders'."""
    out = []
    programs = lint.classifier_programs(tree)
    unread = {rel for rel in unread if not paths.ignored(rel)}
    links = lint.index_links(tree.path(""), unread) if links is None else links
    # the files the patch entries of each project name, in its patches folder (facts.Project.patch_path), as needed
    entry_files = {}
    for rel in sorted(set(files) | unread):
        if lint.QUOTED_NAME.search(rel):
            # git lists such a name quoted (even with core.quotePath=false), and the changed-path list CI reads
            # (pr.yml, check_changes, oft plan) holds it in that form: no path pattern can judge it
            out.append(lint.Finding("paths", rel, "a name with a '\"', a '\\' or a control character"))
            continue
        if os.path.basename(rel) == ".gitattributes" and rel != ".gitattributes":
            # It sets how git checks out the files under it, so their bytes on disk, which the text rules read, can
            # differ from their blobs (a working-tree-encoding hides a file's text).  The top one alone is allowed, and
            # its lines are judged below.
            out.append(lint.Finding("paths", rel, "a .gitattributes below the top of the tree, which changes how the "
                                    "files under it are checked out"))
        m = lint.classify_path(rel)
        if len(m) != 1:
            out.append(lint.Finding("paths", rel, "matches no path pattern" if not m else
                                    "matches %d path patterns: %s" % (len(m), [x[1] for x in m])))
            continue
        cls, pat, b = m[0]
        p = b.get("project")
        if p is not None and p not in tree.projects:
            out.append(lint.Finding("paths", rel, "no project %r" % p))
            continue
        h = b.get("harness")
        if h is not None:
            proj = tree.projects[p]
            if h not in proj.harnesses:
                out.append(lint.Finding("paths", rel, "no included harness %r in %s" % (h, p)))
                continue
            s = b.get("statement")
            if s is not None and s not in proj.harnesses[h].statements:
                out.append(lint.Finding("paths", rel, "no statement %r" % s))
            build = os.path.basename(rel)[:-len(".tsv")] if pat == lint.SYMBOL_FACT else None
            if build is not None and build not in dict(proj.harnesses[h].builds()):
                out.append(lint.Finding("paths", rel, "%r is no build %s/%s publishes" % (build, p, h)))
        if pat in lint.PATCH_PATTERNS:
            if p not in entry_files:
                entry_files[p] = {tree.projects[p].patch_path(e["file"])
                                  for e in tree.projects[p].data.get("patches", [])}
            if rel not in entry_files[p]:
                out.append(lint.Finding("paths", rel, "no patches entry of %s names it" % p))
        if pat == lint.PROJECT_NOTICE and tree.projects[p].data.get("release") != "private":
            out.append(lint.Finding("paths", rel, "a project's NOTICE is the licence of the proof files of a project "
                                                  "whose project.yaml says `release: private` (docs/adding-a-proof.md, "
                                                  "requirement 7): %s's does not, so a release would publish this "
                                                  "file" % p))
        if rel in unread:
            if rel in links:
                out.append(lint.Finding("paths", rel, "a symbolic link this sparse checkout leaves out: its target is "
                                        "not judged here"))
            continue
        full = tree.path(rel)
        st = os.lstat(full)
        if stat.S_ISLNK(st.st_mode):
            out.append(lint.Finding("paths", rel, "a symbolic link"))
            continue
        if not stat.S_ISREG(st.st_mode):
            out.append(lint.Finding("paths", rel, "not a regular file"))
            continue
        size, cap = st.st_size, facts.file_cap(rel)
        if size > cap:
            out.append(lint.Finding("paths", rel, "%d bytes, over the %d-byte cap" % (size, cap)))
        if rel.endswith(lint.DERIVED_SUFFIXES) or "__pycache__" in rel.split("/"):
            out.append(lint.Finding("paths", rel, "a derived file (.vo, .hex, .pyc, ...): these are never stored"))
        try:
            with os.fdopen(facts.open_bounded(full, max(size, cap)), "rb") as f:
                head = f.read(64)
                digest = hashlib.sha256(head) if rel in programs else None
                nul = b"\0" in head
                for chunk in iter(lambda: f.read(1 << 20), b""):
                    nul = nul or b"\0" in chunk
                    if digest is not None:
                        digest.update(chunk)
                    elif nul:
                        break
        except facts.BoundedFileError as e:
            out.append(lint.Finding("paths", rel, str(e)))
            continue
        if digest is not None:
            if digest.hexdigest() != programs[rel][0]:
                out.append(lint.Finding("paths", rel, "a classifier program whose SHA-256 is not the "
                                        "classifier.sha256 of %s/proof.yaml" % programs[rel][1]))
        elif head.startswith(b"\x7fELF") and rel not in lint.ELF_FIXTURES:
            out.append(lint.Finding("paths", rel, "an ELF file: binaries are release assets, not files in git"))
        elif nul and not any(paths.match(p, rel) is not None for p in lint.BINARY_OK):
            out.append(lint.Finding("paths", rel, lint.NUL_BYTE))
        if head.startswith(lint.LFS_POINTER):
            out.append(lint.Finding("paths", rel, "a Git LFS pointer"))
        if rel == ".gitattributes" and size <= cap:   # over its cap, it is a finding already and is not read
            attributes = facts.read(full)
            if "filter=lfs" in attributes:
                out.append(lint.Finding("paths", rel, "an LFS filter"))
            # a checkout in another encoding than the blob's hides a file's text from the text rules
            if "working-tree-encoding" in attributes:
                out.append(lint.Finding("paths", rel, "a working-tree-encoding"))
    return out


# tools/oft/lint.py on main after pull request #4462: rule_texts
def rule_texts(rel, text, own):
    """What two per-file rules read of rel, whose text is text: (blanked, the text with its string literals blanked
    for a proof file that may hold an address or a link, else None; the text the link rule reads (scan_links), None
    where it reads none; the text the read-from rule reads (scan_read_from), None where it reads none).  own:
    oss_verify_sources.  scan_file reads rel so, and write_inputs asks the same of a project's files."""
    src = lint.verbatim(rel, text)
    proof_v = lint.proof_rocq(rel)
    # In a proof, a string literal holds encoded data whose random byte runs can take the shape of an address or a
    # link: the e-mail and link checks read the file with string literals blanked (comments are still read).
    blanked = None
    if proof_v and (lint.EMAIL.search(text) or lint.URL.search(text) or lint.GHCR.search(text)):
        blanked = rocq.strip(text, comments=False)
    # the link rule judges a link by what a reader's browser would open; no reader opens this directory's text
    # (internal_only), and its lock file pins every package by its URL
    links = None
    if (not src or lint.oss_verify_source(own, rel)) and not lint.internal_only(rel):
        links = text if blanked is None else blanked
    # a build record's copy of someone else's text ships as it is and describes the donor's image, not this fuzz
    # target's: the recipe slice and the licence texts (`src`), and the port's own files (port_record)
    read_from = text if proof_v and not src and not lint.port_record(rel) else None
    return blanked, links, read_from


# tools/oft/lint.py on main after pull request #4462: check_model_import.  Its Require reader, lint._require_text and
# contracts._requires there, is read from proofrule.py, where OSSV-1031 moves it: proofrule.require_text and
# proofrule.requires are the same code under new names
def check_model_import(tree, files, scope=None, jobs=1):
    """model-import (R3 of OSSV-769: two models never meet in one proof): a Rocq file at one model requires no file
    that is checked at another.  What a file is at is its model together with the checker that checks it (a
    UnitModel's model() and checker), since a checker is built from one model: a project or a harness that names
    release.yaml's model commit with another checker is at another model (OSSV-766's window, when release.yaml's
    images.checker was built from a model other than its semantics.commit).  A fuzz target's files are at its own
    unit's model (unitmodel.py: its harness's own, else its project's own, else release.yaml's), so two harnesses of
    one project can be at two models (OSSV-775, D5); theories/ and tests/ are at release.yaml's, but the files of
    theories/ that compile at every model (unitmodel.CORE_AT_EVERY_MODEL), which each unit builds in its own view and
    checker, and which are all of theories/ that a unit at another model (unitmodel.at_another_model) builds, keys and
    views.  So a file at model M is refused when it requires (a) a file of another fuzz target, of its own project or
    of another, whose model is not M, or (b) a file of theories/ outside CORE_AT_EVERY_MODEL, or of tests/, while M is
    not release.yaml's model: theories/Premises.v differs at the first model a project names, curl's, and tests/
    requires it.  A unit at another model keeps its own copy, at that model, of what it needs in its proof library.
    The finding is on the requiring file, and names the required file and both models, each with the file that names
    it and its checker.

    Each Require is read as contracts.py reads one (_REQUIRE in the text with its comments and strings blanked, the
    `From X Require Y.` form and the qualified `Require X.Y.` alike) and resolved as contracts._libraries resolves it,
    as Rocq 9.2 finds a library, against the logical path of every Rocq file of files at once (_logical_path), every
    unit's, so that a build file that maps another unit's library hides nothing.  A name with no From prefix is taken
    whole only: Rocq takes a partly qualified name without a prefix only in a -R path, and oft check maps every
    library with -Q.

    Cheap on a whole tree: with no unit at a model of its own it reads no file.  With one, it lexes every Rocq file of
    such a unit, and of the other Rocq files, whose bytes it reads, only those that hold the identifier of the project
    or of the fuzz target of such a unit beside a dot (`.curl`, `curl.`, `fuzz_bufq.`), each only as far as its last
    Require (_require_text).  A Require reaches a file of such a fuzz target only by a name that holds one of them as
    a part, but a partial name under <namespace> or <namespace>.Proofs alone (`From OSSVerify Require lib.X.`), which
    Rocq looks up only in the libraries a compile maps, and for a fuzz target those are its own and the core's.  A
    file over its cap, or no regular file, is not read: check_paths reports it.  The files are read on up to jobs
    processes (forked_map), as the per-file rules read theirs, and the findings come back in the order of the files,
    so they do not depend on jobs.

    scope: the files whose bytes it reads, the per-file rules' scope of a --changed-only run (_run), or None for
    every file.  It resolves against the logical path of every file whatever the scope, but under --changed-only
    reads only the changed files, as the per-file rules do: a finding there can come only from a changed file, or
    from a change to the facts (a project.yaml, a harness.yaml, release.yaml) or to the running tools, and for either
    _run reads every file (read_by_every_verdict, running_tools)."""
    release, models = lint._unit_models(tree)
    own = {u for u, m in models.items() if m.own}
    if release is None or not own:
        return []
    from oft import contracts   # contracts imports lint at its top, so lint takes its Require reading here
    default = (release.model(), release.checker)   # what a file of no fuzz target is at
    logical = {rel: m for rel, m in ((rel, lint._logical_path(tree.namespace, rel)) for rel in files
                                     if rel.endswith(".v"))
               if m is not None}
    modules = {}   # contracts._libraries's form: {last name: [(logical path, file)]}
    for rel, m in logical.items():
        modules.setdefault(m.rsplit(".", 1)[-1], []).append((m, rel))
    idents = {names.ident(part) for u in own for part in u.split("/")}
    needles = [n.encode() for i in sorted(idents) for n in ("." + i, i + ".")]
    # (what the file is at, its model as model() with the checker that checks it, and its words, which name the file
    # that names the model) of a file of no fuzz target, and of each unit's
    home = (default, lint._model_words(release, release.where))
    placed = {u: ((m.model(), m.checker), lint._model_words(m, m.where)) for u, m in models.items()}

    def at(rel):
        """(what the file rel is at, its model as model() with its checker, and its words), or None when its unit's
        project.yaml or harness.yaml does not resolve, or the loader read no harness.yaml of its unit."""
        unit = layout.unit_of(rel)
        return home if unit is None else placed.get(unit)

    def judge(rel):
        """The findings of rel, a file whose unit resolves (at)."""
        unit = layout.unit_of(rel)
        mine = at(rel)
        try:
            data = facts.read_bounded(tree.path(rel), facts.file_cap(rel))
        except facts.BoundedFileError:
            return []
        if unit not in own and not any(n in data for n in needles):
            return []
        stripped = proofrule.require_text(data.decode("utf-8", "replace"))
        if stripped is None:
            return []
        out, named = [], set()
        for req, _words, libraries in proofrule.requires(stripped):
            prefix = req.group(1)
            for library in libraries:
                for d in contracts._libraries(modules, prefix, library):
                    if d == rel or d in named or (prefix is None and logical[d] != library):
                        continue
                    named.add(d)
                    to = layout.unit_of(d)
                    if to is not None:
                        theirs = at(d)
                        if to == unit or theirs is None or theirs[0] == mine[0]:
                            continue
                        why = ("a file of %s, which is at %s" % (to, theirs[1]),
                               "a fuzz target's files are compiled at its own model alone, so two models would meet "
                               "in one proof")
                    elif mine[0] != default and d.startswith(("theories/", "tests/")) \
                            and d not in unitmodel.CORE_AT_EVERY_MODEL:
                        why = ("which is checked at %s alone" % home[1],
                               "only %s compile at every model, so keep a copy of what it needs, at this model, in the "
                               "fuzz target's proof library" % ", ".join(unitmodel.CORE_AT_EVERY_MODEL))
                    else:
                        continue
                    out.append(lint.Finding("model-import", rel, "line %d requires %s (%s), %s, and this file%s is "
                                            "at %s: %s" % (stripped.count("\n", 0, req.start()) + 1, d, logical[d],
                                                           why[0], ", of %s," % unit if unit else "", mine[1],
                                                           why[1])))
        return out

    to_read = [rel for rel in sorted(logical) if (scope is None or rel in scope) and at(rel) is not None]
    return [f for found in lint.forked_map(judge, to_read, jobs) for f in found]


# tools/oft/lint.py on main after pull request #4462: scan_licence, with the later change of pull request #4532: a file
# of the shared proof library, common/, which is no fuzz target's
def scan_licence(text, where, targets, licence=None, private=None):
    """The findings of the licence rule on the proof file `text` at `where`.  targets: anthropic_targets, or None for a
    contributor's pull request, whose build records the maintainer writes before it merges
    (docs/adding-a-proof.md, requirement 7): then the licence lines are checked, and the record is not.  licence: the
    licence of THIRD_PARTY_LICENCES that the file's row of THIRD_PARTY puts it under (_row_licence decides it), which
    its licence line gives, or None for a file that no row puts under one: no such file is under a licence of
    THIRD_PARTY_LICENCES.  private: private_projects, or None for a tree with no project that is `release: private`."""
    lines = text.split("\n", lint.HEADER_LINES)
    head = "\n".join(lines[:lint.HEADER_LINES])
    rest = lines[lint.HEADER_LINES] if len(lines) > lint.HEADER_LINES else ""
    # a plain search first: most files have none (lower: a changed copyright line may spell the name in any case)
    low = rest.lower()
    if "SPDX-License-Identifier" in rest or "anthropic" in low or lint._PRIVATE_MARK in low:
        late = lint._LICENCE_LINE.search(text, len(head) + 1)
        if late:
            return [lint.Finding("licence", "%s:%d" % (where, text.count("\n", 0, late.start()) + 1),
                                 "a licence line opens the file, in its first %d lines (docs/adding-a-proof.md, "
                                 "requirement 7)" % lint.HEADER_LINES)]
    spdx_lines = list(lint._SPDX.finditer(head))
    anthropic = lint._ANTHROPIC_COPYRIGHT.search(head) is not None
    notices = list(lint._PRIVATE_COPYRIGHT.finditer(head))
    mentions = list(lint._PRIVATE_NAMED.finditer(head))   # notices' words, on those lines and on any other
    spdx = spdx_lines[0].group(1) if spdx_lines else None
    at = "%s:%d" % (where, head.count("\n", 0, spdx_lines[0].start()) + 1) if spdx_lines else where
    if lines[0].startswith(lint.PROGRAM_LINES) and (spdx_lines or anthropic or mentions):
        return [lint.Finding("licence", at,
                             "a file that restates a program's instruction words or holds data computed "
                             "from one has no other licence lines: its code keeps the program's licences "
                             "(docs/adding-a-proof.md, requirement 7)")]
    other = next((m for m in spdx_lines[1:] if lint._expression(m) != lint._expression(spdx_lines[0])), None)
    if other is not None:   # a second tag that names the same licence restates it (a doc comment, say)
        return [lint.Finding("licence", "%s:%d" % (where, head.count("\n", 0, other.start()) + 1),
                             "a proof file has one licence: this tag says %r, the first one %r"
                             % (other.group(1), spdx))]
    if licence is not None and spdx != licence:
        return [lint.Finding("licence", at,
                             "its row of %s gives the licence %s, so its licence line, in its first %d "
                             "lines, is SPDX-License-Identifier: %s (docs/adding-a-proof.md, requirement 7)"
                             % (lint.THIRD_PARTY, licence, lint.HEADER_LINES, licence))]
    unit = layout.unit_of(where)
    if unit is None:
        if lines[0].startswith(lint.PROGRAM_LINES):
            return [lint.Finding("licence", where,
                                 "a file of the shared proof library, common/, restates no program's "
                                 "instruction words and holds no data computed from one: such a file is "
                                 "its fuzz target's, in that fuzz target's proofs folder "
                                 "(docs/adding-a-proof.md, requirement 7)")]
        if spdx == lint.PRIVATE_LICENCE or mentions:
            return [lint.Finding("licence", at if spdx == lint.PRIVATE_LICENCE else
                                 "%s:%d" % (where, head.count("\n", 0, mentions[0].start()) + 1),
                                 "a file of the shared proof library, common/, is of no project, so no project's "
                                 "NOTICE covers it: it has the licence lines of case 2, 3 or 4 "
                                 "(docs/adding-a-proof.md, requirement 7)")]
    project = unit.split("/")[0] if unit else None
    # None: the file's project is not `release: private`; False: it is, and has no NOTICE; True: it is, with a NOTICE
    held = (private or {}).get(project)
    if spdx is not None and spdx not in lint.PROOF_LICENCES and spdx != lint.PRIVATE_LICENCE and licence is None:
        if spdx in lint.THIRD_PARTY_LICENCES:
            return [lint.Finding("licence", at,
                                 "%r is the licence of a third-party proof file, which a row of %s pins by "
                                 "its path and the SHA-256 of its bytes, and no row names this file "
                                 "(docs/adding-a-proof.md, requirement 7)" % (spdx, lint.THIRD_PARTY))]
        if held:
            return [lint.Finding("licence", at,
                                 "%r is neither licence a proof file of %s has: %s, with Anthropic's "
                                 "copyright, for one made from Anthropic's proofs, or %s for one under %s"
                                 % (spdx, project, lint.ANTHROPIC_LICENCE, lint.PRIVATE_LICENCE,
                                    lint.PROJECT_NOTICE.format(project=project)))]
        return [lint.Finding("licence", at,
                             "%r is neither licence a proof file has: %s, with Anthropic's copyright, for "
                             "one made from Anthropic's proofs, or MIT for one written here (NOTICE)"
                             % (spdx, lint.ANTHROPIC_LICENCE))]
    for copy in lint._PRIVATE_ANY_CASE.finditer(head):
        if lint._PRIVATE_NAMED.match(head, copy.start()) is None:
            return [lint.Finding("licence", "%s:%d" % (where, head.count("\n", 0, copy.start()) + 1),
                                 "the copyright line of a project's NOTICE is `%s`, unchanged (docs/adding-a-proof.md, "
                                 "requirement 7)" % lint.PRIVATE_LINES[0].format(project="<project>"))]
    if spdx == lint.PRIVATE_LICENCE and not held:
        return [lint.Finding("licence", at,
                             "%s is the licence of a proof file under its project's NOTICE, in a project "
                             "whose project.yaml says `release: private` and whose folder holds a NOTICE "
                             "file (docs/adding-a-proof.md, requirement 7); %s"
                             % (lint.PRIVATE_LICENCE, "there is no " + lint.PROJECT_NOTICE.format(project=project)
                                if held is False else
                                "the project.yaml of this file's project does not say `release: private`"))]
    if anthropic and spdx != lint.ANTHROPIC_LICENCE:
        return [lint.Finding("licence", at,
                             "a file with Anthropic's copyright line was made from Anthropic's proofs, so "
                             "its licence line is SPDX-License-Identifier: %s (NOTICE)" % lint.ANTHROPIC_LICENCE)]
    if spdx == lint.ANTHROPIC_LICENCE and not anthropic:
        return [lint.Finding("licence", at,
                             "%s is the licence of a file made from Anthropic's proofs, which keeps "
                             "Anthropic's copyright line, `(* Copyright <year> Anthropic PBC *)`, above "
                             "it (NOTICE)" % lint.ANTHROPIC_LICENCE)]
    for named in lint._ANTHROPIC_NAMED.finditer(head):
        if not (lint._ANTHROPIC_COPYRIGHT.match(head, head.rfind("\n", 0, named.start()) + 1)
                or (anthropic and lint._ANTHROPIC_RESTATED.match(head, named.start()))):
            return [lint.Finding("licence", "%s:%d" % (where, head.count("\n", 0, named.start()) + 1),
                                 "Anthropic's copyright line is `(* Copyright <year> Anthropic PBC *)`, unchanged "
                                 "(docs/adding-a-proof.md, requirement 7)")]
    if spdx == lint.PRIVATE_LICENCE and not any(m.group(1) == project and m.start() < spdx_lines[0].start()
                                                for m in notices):
        return [lint.Finding("licence", at,
                             "a file under %s has the line `%s` in its first %d lines, above its tag "
                             "(docs/adding-a-proof.md, requirement 7)"
                             % (lint.PRIVATE_LICENCE, lint.PRIVATE_LINES[0].format(project=project),
                                lint.HEADER_LINES))]
    foreign = next((m for m in mentions if m.group(1) != project), None)
    if foreign is not None:
        return [lint.Finding("licence", "%s:%d" % (where, head.count("\n", 0, foreign.start()) + 1),
                             "this line names %s: a proof file of %s names no NOTICE but its own project's, %s "
                             "(docs/adding-a-proof.md, requirement 7)"
                             % (lint.PROJECT_NOTICE.format(project=foreign.group(1)), project,
                                lint.PROJECT_NOTICE.format(project=project)))]
    if mentions and spdx != lint.PRIVATE_LICENCE:
        return [lint.Finding("licence", "%s:%d" % (where, head.count("\n", 0, mentions[0].start()) + 1),
                             "this line goes with the tag `%s` under it and with no other licence lines: a proof "
                             "file has one licence (docs/adding-a-proof.md, requirement 7)" % lint.PRIVATE_LINES[1])]
    if spdx is None and not lines[0].startswith(lint.PROGRAM_LINES):
        # no licence line is left in the head (a copyright of Anthropic's, or the words of the copyright line of a
        # project's NOTICE, with no tag was refused above), so the file reads as one written here, under MIT or, in a
        # project that is `release: private` with a NOTICE, under that NOTICE: a head that names another licence in
        # words must say it with its tag.  So such a head of a private project gets this finding, not the one below.
        worded = lint._licence_words(head)
        if worded:
            words = ", ".join(repr(w) for w in dict.fromkeys(re.sub(lint._WRAP, " ", m.group()) for m in worded))
            under = (" under MIT" if not held else
                     ", which in %s is under %s" % (project, lint.PROJECT_NOTICE.format(project=project)))
            return [lint.Finding("licence", "%s:%d" % (where, head.count("\n", 0, worded[0].start()) + 1),
                                 "its first %d lines name a licence in words (%s) and hold no licence line, so it "
                                 "reads as a file written here%s: give it the SPDX-License-Identifier line of the "
                                 "licence they name (docs/adding-a-proof.md, requirement 7)"
                                 % (lint.HEADER_LINES, words, under))]
    if held and (spdx == "MIT" or (spdx is None and not lines[0].startswith(lint.PROGRAM_LINES))):
        return [lint.Finding("licence", at,
                             "no proof file of %s, whose project.yaml says `release: private` and whose "
                             "folder holds %s, is under MIT: one made from Anthropic's proofs has "
                             "Anthropic's two lines, one of a program's instruction words or data opens with "
                             "the comment of its kind, and any other has the lines `%s` and `%s` "
                             "(docs/adding-a-proof.md, requirement 7)"
                             % (project, lint.PROJECT_NOTICE.format(project=project),
                                lint.PRIVATE_LINES[0].format(project=project), lint.PRIVATE_LINES[1]))]
    if spdx != lint.ANTHROPIC_LICENCE or targets is None:
        return []
    if unit is None:
        if lint.COMMON_TEXTS not in targets:
            return [lint.Finding("licence", at,
                                 "a file of the shared proof library, common/, under %s ships with the texts %s, and "
                                 "the tree does not hold each of them (NOTICE)"
                                 % (lint.ANTHROPIC_LICENCE, ", ".join(lint.ANTHROPIC_TEXTS)))]
        return []
    if unit not in targets:
        return [lint.Finding("licence", at,
                             "a file under %s needs a build record, %s, that lists %s under proofs.texts "
                             "(NOTICE)" % (lint.ANTHROPIC_LICENCE,
                                           layout.record_path(*unit.split("/"), layout.of_path(where)),
                                           ", ".join(lint.ANTHROPIC_TEXTS)))]
    return []


# ------------------------------------------------------------------ T1: ReferenceRules

def rows(findings):
    """findings as (rule, where, msg, key) tuples, which compare by value (a Finding has no __eq__)."""
    return [(f.rule, f.where, f.msg, f.key) for f in findings]


def rocq_only(cases):
    """The sample's cases of a Rocq function: cases(rel, text) for each Rocq file of the sample, none for another."""
    return lambda rel, text: cases(rel, text) if rel.endswith(".v") else ()


MAIL = "someone" + "@" + "example.com"
# a private repository of the organisation that odd_lines_library lets the odd lines name as their project's library
OWN = "own-lib"


def odd_lines_library(no):
    """A non-trivial own_library of scan_shapes: the odd lines may name OWN, the even ones nothing."""
    return frozenset({OWN}) if no % 2 else frozenset()


def shapes():
    """(what, shape) of each private-data shape scan_shapes reads, each built here at run time."""
    return [("a host path", "/" + "data/someone/x"),
            ("a Legion host path", "/" + "legion/scratch/tmp/run.log"),
            ("a private key", "-----BEGIN " + "RSA PRIVATE KEY-----"),
            ("an access token", "ghp" + "_" + "A" * 36),
            ("a private address", ".".join(("10", "1", "2", "3"))),
            ("a shared address", ".".join(("100", "88", "1", "2"))),
            ("a private host name", "build1." + "internal"),
            ("a private repository's name", "theorem-labs/" + "secret-repo"),
            ("an e-mail address", MAIL)]


# the forms encoded writes a character in: a %XX escape in upper and lower case, and a decimal and a hexadecimal
# character reference
FORMS = (("%XX", "%%%02X"), ("%xx", "%%%02x"), ("&#NN;", "&#%d;"), ("&#xNN;", "&#x%x;"))


def encoded(shape, form):
    """shape with its first `/`, `.`, `@`, `_` or `-` after its first character written in form (FORMS)."""
    i = next(i for i, c in enumerate(shape) if i and c in "/.@_-")
    return shape[:i] + form % ord(shape[i]) + shape[i + 1:]


# Where each Rocq function reads a planted text, and where scan_shapes and scan_links read one: a proof file, a Markdown
# page, a README (whose links resolve against its directory's page too) and a tool.  COMMON, a file of the shared proof
# library, is read by the licence rule's test alone.
PROOF = "projects/zlib/checksum_fuzzer/proofs/lib/T.v"
COMMON = "common/Lib/T.v"
PAGE = "notes/zlib.md"
README = "projects/zlib/README.md"
TOOL = "tools/oft/x.py"
# what rule_texts reads a planted text as: a proof file in each layout, a page, a source copy (which OWN_SOURCES holds),
# an internal-only file, a port record, a build record's recipe slice and a Rocq file outside the proofs folders
SOURCE = "projects/zlib/checksum_fuzzer/source/fuzz.c"
OWN_SOURCES = frozenset({"projects/zlib/checksum_fuzzer/source/"})
RULE_TEXT_RELS = ("proofs/zlib/checksum_fuzzer/lib/T.v", PROOF, PAGE, SOURCE, "dev/stream/x.md",
                  "projects/zlib/checksum_fuzzer/proofs/provenance/port/sources.yaml",
                  "projects/zlib/checksum_fuzzer/proofs/provenance/recipe/build.sh", "theories/X.v")

# the words that open, close or are refused as a sentence, and the places a sentence can put them
SENTENCES = (("Section", "Section S."), ("Module", "Module M."), ("Module with :=", "Module M := N."),
             ("End", "End S."), ("Variable", "Variable v : nat."), ("Hypotheses", "Hypotheses a b : False."),
             ("Context", "Context {A : Type}."), ("Reset", "Reset x."), ("Reset Ltac Profile", "Reset Ltac Profile."),
             ("Attributes", 'Attributes deprecated(note="x").'), ("Load", 'Load "x".'), ("Cd", 'Cd "d".'),
             ("Extra Dependency", 'From R Extra Dependency "f" as g.'))
PLACES = (("at a sentence start", "Definition a := 0.\n%s\n"), ("after a bullet", "Proof.\n- %s\n"),
          ("after #[...]", "#[local] %s\n"), ("after Fail", "Fail %s\n"), ("inside a sentence", "Check (f x) %s\n"))


def planted():
    """(name, text) of each planted input of ReferenceRules."""
    mail, at = MAIL, "@"
    address = ".".join(("10", "1", "2", "3"))
    secret = "https://github.com/" + "theorem-labs/" + "secret-repo"
    port = "theorem-labs/" + lint.INTERNAL_PORT_REPO
    own = "theorem-labs/" + OWN
    out = [
        ("an e-mail address", "mail %s today\n" % mail),
        ("git" + at + "github.com", "git clone git" + at + "github.com:" + "theorem-labs/" + "oss-verify.git\n"
                                    "noreply" + at + "github.com and x" + at + "users.noreply.github.com\n"),
        ("a URL with user information", "https://" + "user:secret" + at + "example.com/x\n"
                                        "ftp://" + "anon" + at + "files.example.org/y\n"),
        ("a ghcr.io reference of ours", "image ghcr.io/theorem-labs/" + "oss-fuzz-theorems-checker" + at + "sha256:"
                                        + "5" * 64 + "\n"),
        ("a ghcr.io reference that is not ours", "image ghcr.io/theorem-labs/" + "other-image:1\n"),
        ("OSS Verify's test image, and names it starts or nests", "".join(
            "image ghcr.io/theorem-labs/%s%ssha256:%s\n" % (name, at, "7" * 64)
            for name in ("oss-verify-tests", "oss-verify-tests-x", "oss-verify-tests.x", "oss-verify-tests/x",
                         "oss-verify-tests%2Fx", "oss-verify-tests\\x"))),
        ("a ghcr.io reference in a Rocq string", 'Definition image := "ghcr.io/theorem-labs/' + 'other-image".\n'),
        ("a private host name with a dotless i", "host build1." + "\u0131nternal\n"),
        ("a private repository's name with a long s", "see theorem-lab\u017f/" + "secret-repo\n"),
        ("a private repository's name split by a backslash escape", "see theorem-labs\\/" + "secret-repo\n"),
        ("a private repository's name split by an HTML comment", "see theorem<!-- -->-labs/" + "secret-repo\n"),
        ("a private repository's name decoded twice", "see theorem-labs&amp;#47;" + "secret-repo\n"),
        ("the port's internal copy and an own library",
         "repository: %s\nsee %s\nrepository: %s\nsee %s too\n" % (port, port, own, own)),
        ("GitHub's packages page", "https://github.com/orgs/" + "theorem-labs/" + "packages\n"),
        ("ordinary code names", "x = threading" + ".local()\nimport com.example" + ".internal;\n"
                                "Require Import Foo.Bar" + ".internal.\nenv" + ".local.x\n"),
        ("a Markdown link to a private repository", "[x](%s)\n" % secret),
        ("a reference definition", "[r]: %s\n  [s]: ../x.md\n" % secret),
        ("an angle link", "<%s> and <mailto:%s>\n" % (secret, mail)),
        ("a relative link", "[up](../../README.md) [here](#top) [img](img.png) [d](<a b.md>)\n"),
        ("a www. link", "see www.example.org/page, (www.example.com) and *www.example.net*\n"),
        ("an HTML <a href>", '<a href="%s">x</a> <A HREF=https://example.org/y>y</A>\n' % secret
                             + '<img src="http://' + address
                             + '/x.png" srcset="a.png 1x, https://example.org/b.png 2x">\n'),
        ("a link with character references", "https&#58;//github.com/" + "theorem-labs&#47;" + "secret-repo and "
                                             "https:&#47;&#47;example.org\n"),
        ("a link split by a backslash escape", "https\\://github.com/" + "theorem-labs/" + "secret-repo\n"),
        ("a link to a private host", "https://" + "build1." + "internal/x and http://" + address + ":8080/\n"),
        ("links that may stay", "https://example.org/known/page https://github.com/google/oss-fuzz\n"
                                "https://github.com/google/sanitizers/issues/189\\n\\x00\n"),
        ("a Rocq text with nested comments", "(* outer (* inner *) Axiom hidden : False. *)\nDefinition shown := 0.\n"
                                             "(* %s *)\n(* (* unclosed\nAxiom after : False.\n" % mail),
        ('strings with ""', 'Definition s := "a ""quoted"" Axiom x %s".\nDefinition t := "' % mail + "https://"
                            + "build1." + 'internal".\nAxiom real : False.\n'),
        ("\\r\\n line ends", "Section S.\r\nVariable x : nat.\r\nEnd S.\r\nHypothesis h : False.\r\n(* %s *)\r\n"
                             % mail),
        ("non-ASCII text", "Definition \u03bb_\u03b5 := 0. (* \u00e9 \u017f \u0131 \u27e8\u27e9 *)\n"
                           "Notation \"'\u2203..' x\" := x.\nLemma \u015d : True.\nVariable \u00fc : nat.\n"),
        ("a Section stack", "Module M.\nSection S.\nContext {A : Type}.\nEnd S.\nModule N := M.\nEnd M.\n"
                            "Variable v : nat.\n"),
        ("Succeed and Fail", "Succeed Section S.\nHypothesis h : False.\nFail End S.\n#[Fail] End S.\n"
                             "Time Succeed Module M.\nVariables a b : nat.\n"),
        ("a flag joined to a Timeout's number (OSSV-523)", "Timeout 5Succeed Section S.\nVariable c : False.\n"
                                                           "Lemma t : True.\nProof. Timeout 5_Fail Section T. exact I. "
                                                           "Qed.\nHypothesis h : False.\n"),
        ("a word joined to a Timeout's number (OSSV-523)", "Timeout 5Axiom a : False.\nSection S.\nTimeout 5End S.\n"
         "Variable c : nat.\nTimeout 5Load \"f\".\nTimeout 5_Notation \"a(b\" := 0.\nTimeout 0x5Parameter p : nat.\n"),
        ("a chain of Timeouts (OSSV-523)", "Timeout 5Timeout 6Axiom a : False.\nSection S.\nTimeout 0x5Timeout 6End S."
         "\nVariable c : nat.\nTimeout 5_Timeout 6Section T.\nVariable d : nat.\nEnd T.\nTimeout 5Timeout 6Load \"f\".\n"
         "Timeout 5Timeout 6Attributes deprecated.\nTimeout 5#[local] Definition e := 0.\nTimeout 5(idtac).\n"
         "Timeout 5{ idtac. }\nTimeout 5λt.\nCheck (Timeout 5, Timeout 6%nat).\nTimeout (* x *)\n5Timeout 1 idtac.\n"
         'Tactic Notation "-~x" := idtac.\nTimeout 5-~x.\nCheck (Timeout 5(0)).\nidtac; Timeout 5 idtac.\n'
         "Notation \"'+.'\" := 0.\nCheck +..\nTimeout 5 x.\n[g']:{ Timeout 5 x. }\n[x\u0323]:{ Timeout 6 x. }\n"),
        ("`..` and `...`", "Notation \"'\u03bb..' x .. y , P\" := (fun x => .. (fun y => P) ..).\n"
                           "Check (cons x .. Section (cons y nil) ..).\nVariable u : nat.\nCheck x... Section S.\n"
                           "Variable v : nat.\n"),
        ("@foo with no address", "Check @foo nat.\nArguments @bar {A}.\nDefinition b := @baz _ 1.\n"),
        ("@foo beside an address", "Check @foo nat. (* %s *)\nDefinition e := \"x" % mail + at + "y.zz\".\n"),
        ("long runs of identifier characters", "Definition " + "a1.b2%c3+d4-e5_" * 400 + " := 0.\n"
                                               + "x." * 300 + at + "\n" + "y" * 5000 + at + "example.com\n"
                                               + "%-+." * 2000 + "\n"),
        ("%Z scopes and &&", "Definition b := ((1 + 2)%Z =? 3)%Z && true || false.\n"
                             "Definition c := (5 mod 2)%nat && (x &&& y).\n"),
        ("entities and escapes that decode to nothing new", "a &amp; b &lt; c &notit; 50% %zz %G0 &#; &#x;\n"),
        ("a timeout and an @external",
         "Ltac t := timeout 5 auto.\n"
         "Ltac u := Control.timeoutf 3 (fun () => ()). (* timeout-ok: an expiry takes the next alternative *)\n"
         "Set Default Timeout 10.\nTimeout 3 Check x.\n"
         'Ltac2 @external f : int -> int := "rocq-runtime.plugins.ltac2" "timeout".\n'
         'Ltac2 @ external g : string -> int := "rocq-runtime.plugins.ltac2" "string_get".\n'
         'Ltac2 @external h : int := "a ""b" "c".\nLtac2 @external k : int.\n'
         '(* timeout 2 *) Definition timeout_free := "timeout".\n'),
        ("notations with unsafe tokens",
         'Notation "a ""b" := 1.\nInfix "x(y" := f (at level 50).\n'
         "Notation \"x '+.' 'Section' y\" := 0.\nCheck (1 +. Section 2).\nVariable v : nat.\n"
         "Definition c := x.(* comment *) y.\nDefinition d := `(* c *) e.\nDefinition e := f:(* c *) g.\n"
         'Reserved Notation "<<" where "x << y" := (f x y).\n'),
        ("a notation token's `.` after U+00A0, VT, FF, U+2003, nothing and a space", "".join(
            f"Notation \"x '+{c}.' 'Section' y\" := 0.\nCheck (1 +{c}. Section 2).\nVariable v : nat.\n"
            for c in ("\u00a0", "\x0b", "\x0c", "\u2003", "", " "))),
        ("a notation that opens a comment", 'Notation "<(*" := 0.\nDefinition a := <(*.\nHypothesis h : False.\n'),
        ("Load, Cd and Extra Dependency in other places",
         '1:{ Load x. }\n[g]:{ Cd "d". }\nTime Load y.\nFrom R Extra   Dependency "f" as g.\n'
         "Local Program Load z.\nDefinition Load := 0.\nCheck Load.\n\ufeffLoad w.\n"),
        # the edges of the rules' skips (OSSV-1032, W3): what decodes and what does not, where an address and a link
        # can be, comments and strings over lines and at the end, and the words that open sentences around their ends
        ("%2F, %2f and %G1", "see theorem-labs%2F" + "secret-repo and theorem-labs%2f" + "other-repo, not "
                             "theorem-labs%G1" + "x or 50%\n"),
        ("&#47;, &amp;, && and &x", "a &amp; b && c &x &#47; d &1 &\u00e9 &; &# &#x\nsee theorem-labs&#47;"
                                    + "secret-repo\n"),
        # the edges of W3b's skips: an `&` before a character no entity name starts with, a named reference that
        # does stand for another character, and a shape of the private-data rule on the first and on the last line,
        # with and without a line end after it
        ("&_, &1 and a name decoded after them", "a &_ b &_x c &1x d &amp;x\nsee theorem-labs&#47;"
                                                 + "secret-repo\n"),
        ("a private host name whose dot is a named character reference", "host build1&period;" + "internal/x\n"),
        ("a private address on the first and the last line", "%s first\nmiddle\nlast %s\n" % (address, address)),
        ("a private address on the last line with no line end", "first\nmiddle\nlast " + address),
        ("a host path alone, with no line end", "/" + "data/someone/x"),
        ("a private repository's name written in character references only",
         "Definition a := 0.\nsee theorem" + "&#45;labs&#47;" + "secret-repo\nDefinition b := 1.\n"),
        ("a private repository's name in capitals", "see THEOREM-LABS/" + "SECRET-REPO and TheOrem-LaBs/" + "x\n"),
        ("the organisation's name cut", "theorem-\nlabs and -labs and theorem- labs and theorem\u2010labs\n"),
        ("the organisation's name opening the text", "theorem-labs/" + "secret-repo is named first"),
        ("an address and an @name on one line", "Check @f x. (* %s *)\n" % mail + "Check @g. " + mail + "\n"),
        ("an e-mail address on the first and the last line", "%s first\nmiddle\nlast %s\n" % (mail, mail)),
        ("an e-mail address on the last line with no line end", "first\n@ middle\nlast " + mail),
        ("an e-mail address alone", mail),
        ("@ with no address", "x " + at + " y\n" + at + "\n" + at + at + "\nz" + at + "\n"),
        ("a URL in a comment of a proof", "(* see https://example.org/x *)\nDefinition a := 0.\n"),
        ("a URL in a string of a proof", 'Definition u := "https://example.org/x".\nDefinition v := 1.\n'),
        ("`://` that is no URL", "a :// b\nc ://\n://"),
        ("a ghcr.io reference in a Rocq comment", "(* image ghcr.io/theorem-labs/" + "other-image *)\n"),
        ("a ghcr.io prefix with no image", "see ghcr.io/theorem-labs/\n"),
        ("a comment and a string over \\r\\n lines", '(* a\r\nb *)\r\nDefinition s := "x\r\ny %s".\r\n'
                                                     "Axiom a : False.\r\n" % mail),
        ("an unclosed string at the end", 'Definition s := "abc\nAxiom a : False.\nSection S.\n'),
        ("an unclosed comment at the end", "Definition a := 0.\n(* abc https://example.org/x\nAxiom a : False."),
        ("Load and Cd inside words", "XLoad a.\nLoader b.\nCdX c.\nDefinition XCd := Loads.\nCheck x_Load.\n"),
        ("words that start as Load, Cd and Extra do", "Extra Load y.\nExtraDependency z.\nExtra\n  Dependency \"f\".\n"
                                                     "Cd.Load x.\nLoad.Extra Dependency\n"),
        ("`..` and `...` right before a word", "Check x.. Variable a : nat.\nCheck y... Variable b : nat.\n"
                                               "Check z.. Load w.\nCheck z... Load v.\n... Hypothesis h : False.\n"
                                               ".. Context {A : Type}.\n"),
        ("a Module whose := is in a later sentence", "Module M.\nDefinition a := 0.\nEnd M.\nVariable v : nat.\n"),
        ("a Notation with no sentence end after it", 'Definition a := 0.\nNotation "a(b" := 0'),
        ("each command and word the proofs rule refuses, and words around them",
         "Axioms a b : False.\nParameters p q : nat.\nConjecture c : False.\nAdmitted.\nadmit.\ngive_up.\n"
         'Declare ML Module "m".\nDeclare Instance i : C.\nDeclare Module D : T.\nAdmit Obligations.\n'
         'Redirect "f" Check x.\nAdd LoadPath "p".\nAdd Rec LoadPath "p".\nAdd ML Path "p".\n'
         "Separate Extraction f.\nRecursive Extraction g.\nExtraction h.\nUnset Universe Checking.\n"
         "Unset Guard Checking.\nbypass_check.\nReadFileBytes x.\nReadFileInt63 y.\nReadFileString z.\n"
         'Locate File "f".\nPrimitive int := #int63_type.\nPrimitive x : Set.\nRegister bool as core.bool.type.\n'
         "Register Inline f as g.\nRegister Inline Admitted as x.\nRegister Axiom as y.\n"
         "XAxiom Axiomatic MyParameter Registered AddLoadPath Primitive_x ReadFile Admit Declare Add Unset.\n"
         "Set Primitive Projections.\nSeparate Recursive Extraction k.\nSeparateExtraction l.\n"),
        ("note attributes", '#[deprecated(note="x")] Definition a := 0.\n#[warn(note="y")] Definition b := 0.\n'
                            '#[local, deprecated] Definition c := 0.\n#[warnings="-deprecated"] Definition d := 0.\n'
                            "# [deprecated] Definition e := 0.\n#[ warn ]\n#[x] #[deprecated\n] f.\n"),
        ("dots before blanks", ". a.. b... c....\td.\re.\r\nf. .. ... .\n.."),
        # the review of the change (OSSV-1032): a sentence with a long lead and many words of _SECTION_WORD after it,
        # whose lead _assumptions_outside_sections matches once (with 20,000 blanks and 2,000 words, a rewrite that
        # matched it again for each word took seconds)
        ("a long lead before many words of one sentence", "(*" + " " * 2000 + "*) " + "End " * 200),
        ("a long lead with a flag before many words of one sentence",
         "#[local] Fail" + " " * 2000 + "Section " * 200 + "S.\nVariable v : nat.\n"),
    ]
    for word in ("Section", "Module", "End", "Variable", "Reset", "Attributes", "Load", "Cd", "Extra Dependency"):
        out += [("%s right after a sentence end at the end of the text" % word, "Definition a := 0. " + word),
                ("%s on the last line" % word, "Definition a := 0.\n" + word)]
    out += [
        ("an empty text", ""),
        ("a text with no last line end", "Axiom a : False."),
    ]
    for what, shape in shapes():
        out.append((what, "see %s here\n" % shape))
        for form_name, form in FORMS:
            out.append(("%s, one character as %s" % (what, form_name), "see %s here\n" % encoded(shape, form)))
    for word, sentence in SENTENCES:
        for place, template in PLACES:
            out.append(("%s %s" % (word, place), template % sentence + "Hypothesis h : False.\nEnd S.\n"))
    out.append(("a sealed tie (OSSV-523)", test_lint.Proofs.SEAL))
    out += [("a sealed tie, refused: " + what, body) for what, (body, _) in test_lint.Proofs.refused_cases().items()]
    return out


# The heads the planted texts of ReferenceRules.test_scan_licence open with, as lines: none, and each that requirement
# 7 gives a proof file of PROOF's project (Anthropic's two lines, MIT's tag, the one-line comment of a program's data,
# the two lines of a project's NOTICE)
LICENCE_HEADS = (("no head", ()),
                 ("Anthropic's head", ("(* Copyright 2026 Anthropic PBC *)",
                                       "(* SPDX-License-Identifier: %s *)" % lint.ANTHROPIC_LICENCE)),
                 ("MIT's head", ("(* SPDX-License-Identifier: MIT *)",)),
                 ("the head of a program's data", (lint.PROGRAM_LINES[0] + " *)",)),
                 ("a private head", tuple(line.format(project="zlib") for line in lint.PRIVATE_LINES)))
# The characters that re.I matches with an ASCII letter, each with its letter, which str.lower() lowers to no ASCII
# character (a dotless i, a long s), to the letter (the Kelvin sign), or to the letter and a combining dot (a capital I
# with a dot)
FOLDED = (("a dotless i", "\u0131", "i"), ("a long s", "\u017f", "s"), ("the Kelvin sign", "\u212a", "k"),
          ("a capital I with a dot", "\u0130", "i"))
# How many of the files that the rows of lint.THIRD_PARTY name test_scan_licence reads beside the sample, each with the
# licence its row gives it
THIRD_PARTY_FILES = 5


def mixed_case(s):
    """s with its characters in turn in lower and in upper case."""
    return "".join(c.upper() if i % 2 else c.lower() for i, c in enumerate(s))


def shape_texts_alone():
    """(name, text) of each planted input of ReferenceRules.test_shapes_in beside the planted ones: the first character
    of each text of each pattern of lint._SHAPE_TEXTS, apart, which hold none of them; and each such text standing
    alone in a text, as it is, in lower, upper and mixed case, with each of its letters that a character of FOLDED
    stands for spelled so, a letter at a time, and cut by its last character.  Built here from lint's table, so that
    this file holds none of them."""
    texts = [t for ts in lint._SHAPE_TEXTS.values() for t in ts]
    out = [("the first characters of the texts, apart", " ".join(sorted({t[0] for t in texts})))]
    for t in texts:
        forms = [("as it is", t), ("in lower case", t.lower()), ("in upper case", t.upper()),
                 ("in mixed case", mixed_case(t)), ("cut by its last character", t[:-1])]
        forms += [("with %s for its character %d" % (what, i), t[:i] + c + t[i + 1:])
                  for what, c, letter in FOLDED for i, ch in enumerate(t) if ch.lower() == letter]
        out += [("%r %s" % (t, how), text) for how, text in forms]
    return out


def late_lines():
    """(name, line) of each licence line that scan_licence refuses below the head: the tag, which it reads in its own
    case alone, and Anthropic's copyright and the words of a project's NOTICE, each in lower, upper and mixed case."""
    out = [("the tag", "(* SPDX-License-Identifier: MIT *)")]
    for what, words in (("Anthropic's copyright", "Copyright 2025 Anthropic PBC"),
                        ("a NOTICE's copyright", lint.PRIVATE_LINES[0].format(project="zlib")[len("(* "):-len(" *)")])):
        for case, cased in (("lower", str.lower), ("upper", str.upper), ("mixed", mixed_case)):
            out.append(("%s in %s case" % (what, case), "(* %s *)" % cased(words)))
    return out


def licence_text(head, no, line):
    """A proof text of the lines head, filler lines, line as its line no (from 1), and a definition."""
    return "".join(x + "\n" for x in list(head) + ["(* a *)"] * (no - 1 - len(head)) + [line, "Definition x := 0."])


def licence_texts():
    """(name, text) of each planted input of ReferenceRules.test_scan_licence.  Under each of LICENCE_HEADS: each of
    late_lines on the head's last line, HEADER_LINES, and below it, and each below the head with one of its letters
    spelled as a character of FOLDED that re.I matches with it, a letter at a time; a late `anthropic` that is no
    licence line, and the word beside the Kelvin sign or a capital I with a dot; and texts of HEADER_LINES lines or
    fewer, which hold nothing below the head, with a line end after their last line and without.  Then the empty
    text, and a late copyright of Anthropic's with CRLF line ends."""
    out, below = [], lint.HEADER_LINES + 1
    for head_name, head in LICENCE_HEADS:
        for name, line in late_lines():
            for no in (lint.HEADER_LINES, below, below + 3):
                out.append(("%s at line %d, %s" % (name, no, head_name), licence_text(head, no, line)))
            for what, c, letter in FOLDED:
                for i in [i for i, ch in enumerate(line) if ch.lower() == letter]:
                    out.append(("%s with %s for its character %d, at line %d, %s" % (name, what, i, below, head_name),
                                licence_text(head, below, line[:i] + c + line[i + 1:])))
        for name, line in (("a late Anthropic that is no licence line", "(* see Anthropic's notes *)"),
                           ("a late anthropic in code", "Definition anthropic := 0."),
                           ("a late ANTHROPIC", "(* ANTHROPIC *)"),
                           ("the Kelvin sign before anthropic", "(* \u212aanthropic *)"),
                           ("the Kelvin sign after Copyright", "(* Copyright\u212a2025 Anthropic PBC *)"),
                           ("a capital I with a dot before anthropic", "(* \u0130anthropic *)"),
                           ("a capital I with a dot after anthropic", "(* anthropic\u0130 *)")):
            out.append(("%s, at line %d, %s" % (name, below, head_name), licence_text(head, below, line)))
        shorts = [("%d lines" % n, list(head) + ["(* a *)"] * (n - len(head)))
                  for n in sorted({max(len(head), 1), lint.HEADER_LINES - 1, lint.HEADER_LINES})]
        shorts += [("%d lines, the last %s" % (lint.HEADER_LINES, name),
                    list(head) + ["(* a *)"] * (lint.HEADER_LINES - 1 - len(head)) + [line])
                   for name, line in late_lines()]
        for name, lines in shorts:
            out += [("%s, %s" % (name, head_name), "".join(x + "\n" for x in lines)),
                    ("%s with no line end after the last, %s" % (name, head_name), "\n".join(lines))]
    return out + [("no text at all", ""),
                  ("Anthropic's copyright below the head, with CRLF line ends",
                   licence_text((), below, "(* Copyright 2025 Anthropic PBC *)").replace("\n", "\r\n"))]


# The sample's size.  The largest twentieth of the proof files holds half of their bytes, and the rules' time goes as
# the bytes, so a file over SAMPLE_BYTES is passed over for the next one: 1,200 files whole of at most SAMPLE_BYTES each
# keep the class within its 60 s on a 4-core runner (about 40 s in a gVisor pod of 4 CPUs).
SAMPLE_PROOFS, SAMPLE_OTHERS, SAMPLE_BYTES = 1000, 200, 64 << 10


def repository_sample():
    """(sample, why): sample, an evenly spaced sample of the text files of REPO that `git ls-files` lists, as (rel,
    text): SAMPLE_PROOFS Rocq files of fuzz targets' proofs folders (lint.proof_rocq), then SAMPLE_OTHERS other text
    files; or (None, why it has none)."""
    if not os.path.isdir(os.path.join(REPO, "projects")):
        return None, "no projects/ in %s: no proof files to sample" % REPO
    if not os.path.exists(os.path.join(REPO, ".git")):
        return None, "%s is no git checkout: no `git ls-files` to sample" % REPO
    proofs, others = [], []
    for rel in helpers.git(REPO, "ls-files", "-z").split(NUL):
        if rel:
            (proofs if lint.proof_rocq(rel) else others).append(rel)
    return spaced(proofs, SAMPLE_PROOFS) + spaced(others, SAMPLE_OTHERS), None


def spaced(rels, n):
    """(rel, text) of n of rels at even steps: at each step the first one from there on, past the one taken before it,
    that is a regular file on disk of at most SAMPLE_BYTES that lint reads as text (lint.read_text)."""
    out, at = [], 0
    for k in range(n):
        at = max(at, k * len(rels) // n)
        while at < len(rels):
            rel, at = rels[at], at + 1
            path = os.path.join(REPO, rel)
            try:
                st = os.lstat(path)
            except FileNotFoundError:   # a file a sparse checkout leaves out
                continue
            text = (lint.read_text(path, facts.file_cap(rel))
                    if stat.S_ISREG(st.st_mode) and st.st_size <= SAMPLE_BYTES else None)
            if text is not None:
                out.append((rel, text))
                break
    return out


class ReferenceRules(unittest.TestCase):
    """T1: each function the change rewrites gives what the base's gives (the copies above), on planted inputs, each
    named, and on a sample of this repository's files.  A test names the first cases that differ."""

    @classmethod
    def setUpClass(cls):
        cls.planted = planted()
        cls.sample, cls.no_sample = repository_sample()
        cls.stripped = {}   # rel -> rocq.strip of its text, as scan_proof gives it to the functions it calls

    def strip(self, rel, text):
        if rel not in self.stripped:
            self.stripped[rel] = rocq.strip(text)
        return self.stripped[rel]

    def assert_same(self, function, cases, normal=rows, pair=None):
        """lint's function gives what the base's copy gives on each of cases, (what, args, kw), compared through
        normal; else a failure naming the first cases that differ.  pair: (base, new), the two functions to compare in
        their place, for a function of lint that stands for another module's."""
        base, new = pair or (globals()[function], getattr(lint, function))
        differ, n = [], 0
        for what, args, kw in cases:
            n += 1
            want, got = normal(base(*args, **kw)), normal(new(*args, **kw))
            if want != got:
                differ.append("%s on %s%s: the base gives %.300r, lint gives %.300r"
                              % (function, what, " with %.200r" % kw if kw else "", want, got))
        self.assertTrue(n, "no case")
        if differ:
            self.fail("%d of %d case(s) differ; the first:\n%s" % (len(differ), n, "\n".join(differ[:3])))

    def each(self, function, planted_cases, sample_cases, normal=rows, pair=None):
        """assert_same on planted_cases(), then on sample_cases(rel, text) of each file of the sample, each as a
        subtest; the sample's is skipped where REPO has none."""
        with self.subTest("planted inputs"):
            self.assert_same(function, planted_cases(), normal, pair)
        with self.subTest("a sample of this repository's files"):
            if self.sample is None:
                self.skipTest(self.no_sample)
            self.assert_same(function, (case for rel, text in self.sample for case in sample_cases(rel, text)),
                             normal, pair)

    def test_rule_texts(self):
        """The sample's files are read with own empty, not this repository's oss_verify_sources: facts.load of the
        repository, which that needs, takes 15 s of the class's 60 in a pod, and own only decides whether the link rule
        reads a source copy, which the planted inputs read with OWN_SOURCES."""
        self.each("rule_texts",
                  lambda: (("%s at %s, own %s" % (name, rel, sorted(own)), (rel, text, own), {})
                           for name, text in self.planted for rel in RULE_TEXT_RELS
                           for own in (frozenset(), OWN_SOURCES)),
                  lambda rel, text: [(rel, (rel, text, frozenset()), {})], normal=tuple)

    def test_scan_shapes(self):
        """With each combination of the flags scan_file gives (source, internal, email_text given or not, host_paths,
        a non-trivial own_library and internal_port_lines, internal_port_source), in a page and in a proof file."""
        port = frozenset({1, 2})   # the lines that may name the port's internal copy as a repository value
        libraries = ({}, {"own_library": odd_lines_library, "internal_port_lines": port},
                     {"own_library": odd_lines_library, "internal_port_lines": port, "internal_port_source": True})

        def cases():
            for name, text in self.planted:
                blanked = rocq.strip(text, comments=False)   # the email_text scan_file gives a proof file
                for where, source, internal, email_text, host_paths, library in itertools.product(
                        (PAGE, PROOF), (False, True), (False, True), (None, blanked), (True, False), libraries):
                    kw = dict(library, source=source, internal=internal, email_text=email_text, host_paths=host_paths)
                    yield "%s at %s" % (name, where), (text, where), kw
        self.each("scan_shapes", cases, lambda rel, text: [(rel, (text, rel), {})])

    def test_shapes_in(self):
        """lint's _shapes_in, whose gates (_gate) lead a text that reads any case by a character that has none, and
        which asks faster tests than the gates for three patterns (_SHAPE_HELD), finds the patterns the base's gates
        find: each pattern's texts joined as they stand, searched in its case.  On the planted inputs, on each text of
        each pattern alone in each case and cut short, and on a text that holds none (shape_texts_alone), and on the
        sample."""
        gates = {r: re.compile("|".join(re.escape(t) for t in texts), r.flags & re.IGNORECASE)
                 for r, texts in lint._SHAPE_TEXTS.items()}   # the base's _SHAPE_GATES
        patterns = [(r.pattern[:40], r) for r in lint._SHAPE_TEXTS]

        def base(text):
            return [(what, r) for what, r in patterns if gates[r].search(text)]

        def new(text):
            return lint._shapes_in(text, patterns)
        alone = shape_texts_alone()
        self.assertEqual(base(alone[0][1]), [], alone[0])
        self.each("_shapes_in", lambda: ((name, (text,), {}) for name, text in self.planted + alone),
                  lambda rel, text: [(rel, (text,), {})], normal=list, pair=(base, new))

    def test_an_address_free_proof_gives_the_e_mail_check_nothing(self):
        """scan_file gives scan_shapes an empty email_text for a proof file in which rule_texts finds no address (it
        blanks none of it): the base's scan_shapes finds the same in such a file with it as with the text itself."""
        def base(text, rel):
            return scan_shapes(text, rel)

        def new(text, rel):
            free = lint.proof_rocq(rel) and lint.rule_texts(rel, text, frozenset())[0] is None
            return scan_shapes(text, rel, email_text="" if free else None)
        self.each("scan_shapes with no e-mail check",
                  lambda: ((name, (text, PROOF), {}) for name, text in self.planted),
                  lambda rel, text: [(rel, (text, rel), {})], pair=(base, new))

    def test_scan_links(self):
        known = frozenset({"https://example.org/known"})
        self.each("scan_links",
                  lambda: (("%s at %s" % (name, where), (text, where, known), {"strict": strict})
                           for name, text in self.planted for where in (PAGE, README, PROOF, TOOL)
                           for strict in (True, False)),
                  lambda rel, text: [(rel, (text, rel, frozenset()), {})])

    def test_link_targets(self):
        """lint's link_targets, which returns at once on a text that is not Markdown and holds no `://`, gives the
        base's links and targets, in their order: on the planted inputs in a page, a README, a proof file and a tool,
        and on each file of the sample where it is; among them are texts with `://` and without, in Markdown and not."""
        self.assertTrue(any("://" in text for _name, text in self.planted))
        self.assertTrue(any("://" not in text for _name, text in self.planted))
        self.each("link_targets",
                  lambda: (("%s at %s" % (name, where), (text, where), {})
                           for name, text in self.planted for where in (PAGE, README, PROOF, TOOL)),
                  lambda rel, text: [(rel, (text, rel), {})], normal=list)

    def test_scan_proof(self):
        self.each("scan_proof", lambda: ((name, (text, PROOF), {}) for name, text in self.planted),
                  rocq_only(lambda rel, text: [(rel, (text, rel), {})]))

    def test_scan_wall_clock(self):
        self.each("scan_wall_clock", lambda: ((name, (text, PROOF), {}) for name, text in self.planted),
                  rocq_only(lambda rel, text: [(rel, (text, rel), {})]))

    def test_scan_proof_on_blanks_between_words(self):
        """On test_lint.Proofs' blank cases and its probe of U+00A0 before Section, with a space for its control, the
        copies, which read lint's lead and patterns (the note above them), give lint's findings."""
        probe = test_lint.Proofs.NBSP_SECTION
        texts = [(what, body) for what, (body, _) in test_lint.Proofs.blank_cases().items()]
        texts += [("the probe", probe), ("the probe with a space", probe.replace("\u00a0", " "))]
        self.assert_same("scan_proof", ((what, (text, PROOF), {}) for what, text in texts))

    def test_scan_proof_on_module_types(self):
        self.assert_same("scan_proof", ((text, (text, PROOF), {}) for text in test_lint.Proofs.module_type_cases()))

    # The helpers of scan_proof below take the text's _Strip in lint, as scan_proof gives it, where the base's took
    # rocq.strip of the text: each case gives both, (text, stripped, ...).

    def test_assumptions_outside_sections(self):
        def base(text, stripped, where):
            return _assumptions_outside_sections(stripped, where)

        def new(text, stripped, where):
            return lint._assumptions_outside_sections(lint._Strip(text), where)
        self.each("_assumptions_outside_sections",
                  lambda: ((name, (text, rocq.strip(text), PROOF), {}) for name, text in self.planted),
                  rocq_only(lambda rel, text: [(rel, (text, self.strip(rel, text), rel), {})]), pair=(base, new))

    def test_file_commands(self):
        """As scan_proof and scan_project_rocq call it."""
        callers = (("proofs", "a proof"), ("proofs", "a file of projects/"))

        def base(text, stripped, where, rule, what):
            return _file_commands(stripped, where, rule, what)

        def new(text, stripped, where, rule, what):
            return lint._file_commands(lint._Strip(text), where, rule, what)
        self.each("_file_commands",
                  lambda: (("%s for %s" % (name, what), (text, rocq.strip(text), PROOF, rule, what), {})
                           for name, text in self.planted for rule, what in callers),
                  rocq_only(lambda rel, text: [(rel, (text, self.strip(rel, text), rel, "proofs", "a proof"), {})]),
                  pair=(base, new))

    def test_lexer_doubts(self):
        def new(text, stripped, where):
            return lint._lexer_doubts(lint._Strip(text), where)
        self.each("_lexer_doubts",
                  lambda: ((name, (text, rocq.strip(text), PROOF), {}) for name, text in self.planted),
                  rocq_only(lambda rel, text: [(rel, (text, self.strip(rel, text), rel), {})]),
                  pair=(_lexer_doubts, new))

    def test_strip(self):
        """lint's _Strip, the strip of a Rocq text that scan_file shares among the rules that read one (rocq.strip in
        each variant they ask for: with comments and strings blanked, with strings only, with comments only), gives
        what rocq.strip gives, whichever variant it is asked for first; one _Strip answers each case's asks in turn."""
        variants = ({}, {"comments": False}, {"strings": False})
        orders = (variants, variants[::-1]) + tuple((kw,) for kw in variants)

        def base(text, order):
            return [rocq.strip(text, **kw) for kw in order]

        def new(text, order):
            strip = lint._Strip(text)
            return [strip(**kw) for kw in order]
        self.each("_Strip",
                  lambda: (("%s, asked %s" % (name, order), (text, order), {}) for name, text in self.planted
                           for order in orders),
                  lambda rel, text: [(rel, (text, variants), {})], normal=list, pair=(base, new))

    def test_sentence_starts(self):
        """lint's _sentence_starts, which scan_proof shares among the rules that read sentences, gives where the base's
        rules start each sentence: the text's start, and the end of each _SENTENCE_END."""
        def base(stripped):
            return [0] + [e.end() for e in _SENTENCE_END.finditer(stripped)]
        self.each("_sentence_starts", lambda: ((name, (rocq.strip(text),), {}) for name, text in self.planted),
                  rocq_only(lambda rel, text: [(rel, (self.strip(rel, text),), {})]), normal=list,
                  pair=(base, lint._sentence_starts))

    # The pairs of words of lint._RULE_WORDS that belong to different patterns and of which one starts the other, each
    # with the reason the shorter one's pattern cannot match where the longer one stands: there the scan, which tries
    # the longer words first, gives the longer one, and never offers the shorter.
    WORD_PREFIXES = {("Extra", "Extraction"): "FILE_WORDS takes Extra only before white space, and Extraction has a "
                                              "letter after its Extra"}

    def test_rule_word_matches(self):
        """lint finds the matches of the four word patterns of the proof rules in one pass (_rule_word_matches).
        Each pattern's list is what its own finditer gives, but for a match a word character precedes, which the
        rules refuse (the rewrite's comments say why).  The words of the table (_RULE_WORDS) are distinct, and each
        holds word characters only, so that no candidate is hidden inside another; each of them starts a planted
        match of its pattern, and every planted match starts with one, since a word left out of the table would drop
        every finding of its alternatives; and no word starts another of a different pattern, but those of
        WORD_PREFIXES, whose shorter word's pattern matches at no planted place of the longer one."""
        def base(stripped):
            stripped = lint._apart(stripped)
            return [(r.pattern, [(m.span(), m.groups()) for m in r.finditer(stripped)
                                 if not m.start() or not (stripped[m.start() - 1].isalnum()
                                                          or stripped[m.start() - 1] == "_")])
                    for r in lint._RULE_WORDS]

        def new(stripped):
            return [(r.pattern, [(m.span(), m.groups()) for m in matches])
                    for r, matches in lint._rule_word_matches(stripped).items()]
        self.each("_rule_word_matches", lambda: ((name, (rocq.strip(text),), {}) for name, text in self.planted),
                  rocq_only(lambda rel, text: [(rel, (self.strip(rel, text),), {})]), normal=list, pair=(base, new))
        every = [word for words in lint._RULE_WORDS.values() for word in words]
        self.assertEqual(len(set(every)), len(every), every)
        self.assertEqual([w for w in every if not re.fullmatch(r"\w+", w)], [])
        stripped = [rocq.strip(text) for _name, text in self.planted]
        for r, words in lint._RULE_WORDS.items():
            longest = sorted(words, key=len, reverse=True)
            found = {next((w for w in longest if text.startswith(w, m.start())), m.group())
                     for text in stripped for m in r.finditer(text)}
            self.assertEqual(sorted(found), sorted(words), r.pattern)
        pattern_of = lint._RULE_PATTERN_OF_WORD
        prefixes = {(a, b) for a in every for b in every
                    if a != b and b.startswith(a) and pattern_of[a] is not pattern_of[b]}
        self.assertEqual(sorted(prefixes), sorted(self.WORD_PREFIXES))
        for short, long in self.WORD_PREFIXES:
            places = [(text, m.start()) for text in stripped for m in re.finditer(r"(?<!\w)" + long, text)]
            self.assertTrue(places, "no planted %s" % long)
            self.assertEqual([text[at:at + 40] for text, at in places if pattern_of[short].match(text, at)], [],
                             (short, long))

    def test_rule_word_scan(self):
        """lint's _RULE_WORD_SCAN and _RULE_WORD_SCAN_CAPITAL, the words of _RULE_WORDS factored by their common
        prefixes (_rule_word_scan), give the matches, as span and text, that the alternations of the whole words,
        longest first, give (the copy of _rule_word_scan above): on the planted inputs and on texts of the words alone,
        after a word character, after a character that is none, run together, cut short and run on, and of Extra and
        Extraction side by side, each as it is and stripped, and on the sample's proof files, stripped."""
        every = list(lint._RULE_PATTERN_OF_WORD)
        flat = (_rule_word_scan(every), _rule_word_scan([word for word in every if word[:1].isupper()]))
        factored = (lint._RULE_WORD_SCAN, lint._RULE_WORD_SCAN_CAPITAL)

        def matches(scans, text):
            return [[(m.span(), m.group()) for m in scan.finditer(text)] for scan in scans]
        words = sorted(every)
        texts = [("each word alone", "\n".join(words)),
                 ("each word after a word character", " ".join(c + w for w in words for c in ("x", "_", "1", "\xe9"))),
                 ("each word after a character that is none", " ".join(c + w for w in words for c in "(.-'\t")),
                 ("the words run together", "".join(words)),
                 ("each word cut short and run on", " ".join("%s %ss %s_" % (w[:-1], w, w) for w in words)),
                 ("Extra and Extraction side by side",
                  "Extra Extraction\nExtractions Extra.Extraction Extra_Extraction ExtraExtraction xExtraction "
                  "Extractio Extrac\nExtraction Extra")]
        self.assertEqual([w for w in ("Extra", "Extraction") if w not in every], [])
        self.each("_RULE_WORD_SCAN",
                  lambda: ((name + how, (text,), {}) for name, raw in self.planted + texts
                           for how, text in (("", raw), (", stripped", rocq.strip(raw)))),
                  rocq_only(lambda rel, text: [(rel, (self.strip(rel, text),), {})]), normal=list,
                  pair=(lambda text: matches(flat, text), lambda text: matches(factored, text)))

    def test_scan_licence(self):
        """lint's scan_licence, whose plain search below the head lowers an ASCII copy of a text that is not ASCII (the
        comment above it says why that search finds what rest.lower() finds), gives the base's findings, as text: on
        licence_texts at PROOF, with each targets, licence and private it may be given, and at COMMON, a file of the
        shared proof library, with each targets it may be given; and on the sample's proof files
        and on up to THIRD_PARTY_FILES of the files the rows of THIRD_PARTY name, each at its own path, with the targets
        (for a pull request of a maintainer's and of a contributor's), licence and private that scan_file gives it here.
        The planted texts hold late licence lines the base finds, and, for each character of FOLDED that stands for a
        letter of a licence line, one that _LICENCE_LINE matches below the head and that the base's search does not let
        it find, so that a search wider or narrower than the base's fails here.  And the premises of that comment hold
        in this Python's Unicode database."""
        def texts(found):
            return [str(f) for f in found]

        with self.subTest("the premises of the argument above lint's search"):
            self.assertEqual({c: c.lower() for c in map(chr, range(0x80, 0x110000))
                              if any(ch.isascii() for ch in c.lower())}, {"\u0130": "i\u0307", "\u212a": "k"})
            for word in ("anthropic", lint._PRIVATE_MARK):
                self.assertEqual((word.isascii(), word.lower(), "k" in word, "?" in word, word.endswith("i")),
                                 (True, word, False, False, False), word)
        planted_texts = licence_texts()
        with self.subTest("planted texts"):
            late, hidden = set(), set()
            for name, text in planted_texts:
                lines = text.split("\n", lint.HEADER_LINES)
                if any("opens the file" in f.msg for f in scan_licence(text, PROOF, None)):
                    late.add(name)
                elif len(lines) > lint.HEADER_LINES and lint._LICENCE_LINE.search(
                        text, len("\n".join(lines[:lint.HEADER_LINES])) + 1):
                    hidden.add(name)
            self.assertTrue(late)
            # no licence line holds a k, for the Kelvin sign to stand for
            self.assertEqual([what for what, _c, _letter in FOLDED if any(what in name for name in hidden)],
                             [what for what, _c, letter in FOLDED if letter != "k"])
            self.assert_same("scan_licence", (
                (name, (text, PROOF), {"targets": targets, "licence": licence, "private": private})
                for name, text in planted_texts for targets in (None, frozenset({layout.unit_of(PROOF)}))
                for licence in (None,) + lint.THIRD_PARTY_LICENCES
                for private in (None, {"zlib": False}, {"zlib": True})), normal=texts)
        with self.subTest("planted texts in the shared proof library"):
            self.assertIsNone(layout.unit_of(COMMON))
            self.assertTrue(lint.proof_rocq(COMMON))
            self.assert_same("scan_licence", (
                (name, (text, COMMON), {"targets": targets})
                for name, text in planted_texts
                for targets in (None, frozenset(), frozenset({lint.COMMON_TEXTS}))), normal=texts)
        with self.subTest("a sample of this repository's proof files"):
            if self.sample is None:
                self.skipTest(self.no_sample)
            targets, private = lint.anthropic_targets(REPO), lint.private_projects(helpers.load_whole())
            third_party = lint.load_third_party(REPO)[0]
            files = [(rel, text) for rel, text in self.sample if lint.proof_rocq(rel)]
            named = sorted(third_party)
            for rel in named[::max(1, len(named) // THIRD_PARTY_FILES)][:THIRD_PARTY_FILES]:
                text = lint.read_text(os.path.join(REPO, rel), facts.file_cap(rel))
                if text is not None:
                    files.append((rel, text))

            def cases():
                for rel, text in files:
                    licence = lint._row_licence(REPO, rel, os.path.join(REPO, rel), text, None,
                                                third_party.get(layout.canonical(rel)))[3]
                    if licence is not lint._REFUSED:   # scan_file reads no licence line of a file its row refuses
                        for given in (targets, None):
                            yield rel, (text, rel), {"targets": given, "licence": licence, "private": private}
            self.assert_same("scan_licence", cases(), normal=texts)


# ------------------------------------------------------------------ T2: PathsPool

@contextlib.contextmanager
def paths_fixture():
    """A fixture tree holding one of each finding of check_paths: (args, planted), args the arguments of check_paths
    over it (the loaded tree, its files, the unread files and the links among them), planted {where: a part of the
    message} of each finding it plants.  The cases are test_lint.Paths'."""
    with tree() as t:
        planted = {}

        def plant(rel, text, msg, mode="w"):
            t.write(rel, text, mode)
            planted[rel] = msg

        # a classifier program whose bytes are not the ones its proof.yaml pins, rendered as test_lint.Paths renders it
        proof = test_lint.put_classifier_proof(t, ELF + b" a classifier", "0" * 64)
        planted[os.path.dirname(proof) + "/classifier/c"] = "a classifier program whose SHA-256"
        # the name checks, then the byte checks, each on a file of its own
        plant("projects/zlib/checksum_fuzzer/source/" + 'a"b.c', "int x;\n", "a name with a '\"'")
        plant("tools/oft/.gitattributes", "# no attribute\n", "a .gitattributes below the top of the tree")
        plant("streaming/x.md", "a top level the table does not name\n", "matches no path pattern")
        plant("projects/nosuch/NOTICE", "Copyright Theorem Labs. All rights reserved.\n", "no project 'nosuch'")
        plant("proofs/zlib/nosuch_fuzzer/plain_halts/Proof.v", "Definition x := 0.\n",
              "no included harness 'nosuch_fuzzer' in zlib")
        plant("proofs/zlib/checksum_fuzzer/nosuch_halts/Proof.v", "Definition x := 0.\n",
              "no statement 'nosuch_halts'")
        plant("projects/zlib/checksum_fuzzer/symbols/fuzz.tsv", "x\n", "'fuzz' is no build zlib/checksum_fuzzer")
        plant("patches/zlib/stray.patch", "--- a/crc32.c\n", "no patches entry of zlib names it")
        plant("projects/zlib/NOTICE", "Copyright Theorem Labs. All rights reserved.\n", "a project's NOTICE")
        plant("tools/enroll/ci/C_x.glob", "derived bytes\n", "a derived file")
        plant("docs/big.md", "x" * (facts.file_cap("docs/big.md") + 1), "-byte cap")
        plant("docs/nul.md", "a NUL byte " + NUL + " here\n", lint.NUL_BYTE)
        plant("tools/publish/blob", ELF, "an ELF file", "wb")
        plant("docs/lfs.md", "version https://git-lfs.github.com/spec/v1\noid sha256:00\n", "a Git LFS pointer")
        plant(".gitattributes", "*.bin filter=lfs diff=lfs merge=lfs -text\n"
                                "notes/*.md working-tree-encoding=UTF-16LE\n", "an LFS filter")
        # a link, to a file beside it
        t.write("dev/stream/bin/ossv-agent", "#!/bin/sh\necho agent\n")
        os.symlink("ossv-agent", t.path("dev/stream/bin/ossv-cb"))
        planted["dev/stream/bin/ossv-cb"] = "a symbolic link"
        # a special file: a FIFO where the fixture's note was, made after the render, which would read it
        os.remove(t.path("notes/zlib.md"))
        os.mkfifo(t.path("notes/zlib.md"))
        planted["notes/zlib.md"] = "not a regular file"
        # the files a sparse checkout leaves out: one whose name is fine, one no pattern matches, a link, and a path
        # git ignores
        lib = "proofs/zlib/checksum_fuzzer/lib/"
        unread = {lib + "LeftOut.v", lib + "stray.bin", lib + "left-link.v", "_build/x.v"}
        planted[lib + "stray.bin"] = "matches no path pattern"
        planted[lib + "left-link.v"] = "a symbolic link this sparse checkout leaves out"
        yield (facts.load(t.root), lint.walk(t.root), unread, {lib + "left-link.v"}), planted


class PathsPool(unittest.TestCase):
    """T2: check_paths gives the base's findings (the copy above), in the base's order, on a tree with one of each, on
    one process and on four; and read leaves the bytes of a path it does not admit unread, but not its name checks."""

    def test_check_paths_gives_the_base_s_findings(self):
        with paths_fixture() as (args, planted):
            want = rows(check_paths(*args))
            self.assertEqual(rows(lint.check_paths(*args)), want)
        # each planted finding is there, and no other: a fixture that plants nothing fails here
        self.assertEqual(sorted({where for _, where, _, _ in want}), sorted(planted))
        for where, part in planted.items():
            self.assertTrue(any(w == where and part in msg for _, w, msg, _ in want), (where, part, want))
        self.assertIn((".gitattributes", "a working-tree-encoding"), [(w, msg) for _, w, msg, _ in want])

    def test_four_processes_give_what_one_gives(self):
        """jobs=1 and jobs=4 give the base's list, in its order.  The chunks are made small, so that the paths span
        many of them, and each path is judged in a worker process, never in this one."""
        calls, pids = [], []
        forked_map = lint.forked_map

        def spy(fn, items, jobs, chunksize=16):
            # forked_map, which also returns the process that judged each item
            calls.append((jobs, len(items), chunksize))
            judged = forked_map(lambda item: (os.getpid(), fn(item)), items, jobs, chunksize)
            pids.extend(pid for pid, _ in judged)
            return [found for _, found in judged]
        with paths_fixture() as (args, planted):
            want = rows(check_paths(*args))
            serial = rows(lint.check_paths(*args, jobs=1))
            with mock.patch.object(lint, "forked_map", spy), mock.patch.object(lint, "PATHS_CHUNK", 4):
                pooled = rows(lint.check_paths(*args, jobs=4))
        self.assertEqual(serial, want)
        self.assertEqual(pooled, want)
        self.assertGreaterEqual(len(want), len(planted))
        # forked_map forks for more than one process and two items or more: each path then runs in a worker
        self.assertEqual(len(calls), 1, calls)
        jobs, items, chunksize = calls[0]
        self.assertEqual((jobs, chunksize), (4, 4))
        self.assertGreater(items, 2 * chunksize)
        self.assertEqual(len(pids), items)
        self.assertNotIn(os.getpid(), pids)

    def test_read_leaves_the_bytes_of_a_path_it_does_not_admit(self):
        """A .gitattributes below the top that holds a NUL byte: with read None, its name finding and its byte finding,
        as the base gives them; with a read that does not admit it, its name finding alone, and every other path's
        findings as before."""
        rel = "tools/oft/.gitattributes"
        below = "a .gitattributes below the top of the tree, which changes how the files under it are checked out"
        with tree() as t:
            t.write(rel, "a NUL byte " + NUL + " here\n")
            args = (facts.load(t.root), lint.walk(t.root))
            want = rows(check_paths(*args))
            every = rows(lint.check_paths(*args, read=None))
            narrowed = rows(lint.check_paths(*args, read=lambda path: path != rel))
        self.assertEqual(every, want)
        self.assertEqual([msg for _, where, msg, _ in every if where == rel], [below, lint.NUL_BYTE])
        self.assertEqual([msg for _, where, msg, _ in narrowed if where == rel], [below])
        self.assertEqual([r for r in narrowed if r[1] != rel], [r for r in every if r[1] != rel])


# ------------------------------------------------------------------ T4: PooledEqualsSerial

# every per-file rule and the byte checks of paths, each of which plant_rules plants a positive of
PER_FILE_RULES = set(test_lint.PerFileScope.PER_FILE_RULES) | {"paths"}


def plant_rules(t):
    """One positive of each of PER_FILE_RULES in the fixture tree t, each in its own file, as the classes of
    test_lint.py plant them (PrivateData, Links, Proofs, Licence, ReadFrom, ContractLiterals, Paths)."""
    lib = "proofs/zlib/checksum_fuzzer/lib/"
    # private-data: a host path, a private address, an e-mail address, a private host name, a private repository's
    # name and a token; links: a link to a private repository
    t.write("notes/zlib.md", "".join(line + "\n" for line in (
        "see /" + "data/someone/x", "host " + ".".join(["10", "1", "2", "3"]), "mail " + MAIL,
        "machine build1." + "internal", "from theorem-labs/" + "secret-repo", "token ghp" + "_" + "A" * 36,
        "See https://github.com/theorem-labs/" + "some-private-repository.")), "a")
    # proofs: an axiom in a proof file
    t.write(lib + "Cheat.v", "Axiom cheat : False.\n")
    # licence: a wrong licence tag in a proof file
    t.write(lib + "Gpl.v", "(* SPDX-License-Identifier: GPL-2.0-only *)\nDefinition x := 0.\n")
    # read-from: a donor name no build of the fuzz target has
    pin = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")["builds"]["asan"]["sha256"]
    t.write(test_lint.READ_FROM_REL, test_lint.READ_FROM_HEAD
            + "(* Read from: cgif_file_fuzzer.asan (zlib/checksum_fuzzer asan) sha256 %s; unstripped twin sha256 %s *)"
            % (pin, test_lint.READ_FROM_TWIN) + "\nDefinition TFIB_MAIN : Z := 1.\n")
    # contract-literals: an address in a contract file of a unit with a symbol fact
    test_lint.put_contract_fact(t)
    t.write(test_lint.CONTRACT, test_lint.CONTRACT_HEAD + "Definition PCAP_SOURCE_NEXT : Z := 0x132a0.\n")
    assert t.generate() == 0, t.last_output
    # paths: a NUL byte and an ELF header, written after the render, as test_lint.Paths writes them
    t.write("docs/nul.md", "a NUL byte " + NUL + " here\n")
    t.write("tools/publish/blob", ELF, "wb")


class PooledEqualsSerial(unittest.TestCase):
    """T4: `oft lint` on four processes gives what it gives on one, over a tree with a positive of each per-file rule
    and each byte check: the same report, byte for byte, exit status, stdout and stderr; and the report holds each of
    those rules' findings, so a rule whose findings are dropped fails it."""

    def lint(self, root, jobs, report):
        """(exit status, stdout, stderr, the report's bytes) of `oft lint --jobs jobs --report report` over root."""
        from oft import __main__ as cli
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = cli.main(["--root", root, "lint", "--jobs", str(jobs), "--report", report])
        with open(report, "rb") as f:
            return status, out.getvalue(), err.getvalue(), f.read()

    def test_four_processes_give_what_one_gives(self):
        with tree() as t, tempfile.TemporaryDirectory() as d:
            plant_rules(t)
            serial = self.lint(t.root, 1, os.path.join(d, "serial.json"))
            pooled = self.lint(t.root, 4, os.path.join(d, "pooled.json"))
        self.assertEqual(pooled[3], serial[3])
        self.assertEqual(pooled[:3], serial[:3])
        report = json.loads(serial[3])
        self.assertEqual(report["format"], lint.REPORT_FORMAT)
        parts = list(report["projects"].values()) + ([report["cross"]] if report["cross"] is not None else [])
        found = {line.split(" ", 1)[0] for part in parts for name in lint.PART_LISTS for line in part[name]}
        self.assertEqual(found, PER_FILE_RULES, serial[1])
        self.assertEqual(serial[0], 1, serial[1])


# ------------------------------------------------------------------ ModelImportRule

# One Rocq file in this many of this repository's is judged by each run of ModelImportRule's repository test, which
# then takes about 24 s of the class's 60 in a gVisor pod of 2 CPUs, 7 s of it facts.load of the repository.
MODEL_IMPORT_STEP = 50


def release_at_json_model(t):
    """Make release.yaml name json's model in its own checker (ModelImport's OSSV-766 window)."""
    y = t.yaml("release.yaml")
    y["semantics"] = dict(test_lint.ModelField.SEMANTICS)
    t.put_yaml("release.yaml", y)


def harness_and_sibling(commit, checker):
    """What lays ModelImport's two harnesses of zlib over a tree t: zlib at model A, zlib/checksum_fuzzer at commit in
    checker, zlib/api-driver at its project's (helpers' shared fixture)."""
    def then(t):
        helpers.name_project_model(t)
        helpers.name_harness_model(t, commit=commit, checker=checker)
    return then


def model_import_cases():
    """(name, own, files, then, n) of each tree ModelImportRule compares the two rules on: ModelImport.plant's fixture
    planted with files ({path: text}), json at its own model when own, and then(t) laid over it unless then is None;
    n is how many findings the base gives there, so that a case that plants nothing fails.  First the trees of
    ModelImport's tests, in their order.  Then the needle test, on a file of a unit at release.yaml's model that
    requires one of a unit at another model: by a partial name, which holds no needle (`From <namespace> Require
    lib.X.`), beside the unit's identifier with a dot before it alone or after it alone, in a comment; by a name that
    holds one form alone, or both; and by the partial name beside the identifier with no dot, or alone, which the
    needle test leaves unread.  json's identifiers, then zlib's, with zlib/checksum_fuzzer at its harness's own model.
    Then the lookup: one library under two prefixes in one tree, in each order, which a lookup keyed on the library
    alone answers the second time with the first prefix's files; and a partial name that no tree before asks, of two
    files in one tree and of one in the next, which a lookup kept across runs answers there with the first tree's."""
    # ModelImport.plant puts json/fuzzer-parse_bjdata at json's own model and every other unit at release.yaml's: its
    # LIB is a file of json's fuzz target, its OTHER one of zlib/checksum_fuzzer.  (Read here, not bound at the top
    # level, where unittest would run ModelImport's tests as this module's.)
    ns, lib, other = test_lint.ModelImport.NS, test_lint.ModelImport.LIB, test_lint.ModelImport.OTHER
    uses, needle = other.replace("Other", "Uses"), other.replace("Other", "Needle")
    json_uses, json_needle = lib.replace("Witness", "Uses"), lib.replace("Witness", "Needle")
    zlib_witness, zlib_own = other.replace("Other", "Witness"), other.replace("Other", "Own")
    sib_witness, sib = (other.replace("checksum_fuzzer", "api-driver").replace("Other", name)
                        for name in ("Witness", "Sib"))
    zlib, json = "%s.Proofs.zlib.checksum_fuzzer.lib" % ns, "%s.Proofs.json.fuzzer_parse_bjdata.lib" % ns
    premises, witness = "From %s.Core Require Premises.\n" % ns, "Definition w := 0.\n"
    cases = [("premises at a project's own model", True, {lib: premises}, None, 1),
             ("premises at a harness's own model", False, {zlib_witness: premises, sib_witness: premises},
              helpers.name_harness_model, 1)]
    for text in ("Require %s.Core.Premises.\n" % ns, "Require Import %s.Core.Premises.\n" % ns,
                 "From %s Require Core.Premises.\n" % ns, "From %s Require Import Premises.\n" % ns,
                 "From %s.Core Require Import\n  (notations) Shapes Premises.\n" % ns,
                 "(* x *) From (* y *) %s.Core (* z *) Require Export Premises.\n" % ns):
        cases.append(("the form %r" % text, True, {lib: text}, None, 1))
    for text in ("(* From %s.Core Require Premises. *)\n" % ns,
                 'Definition s := "From %s.Core Require Premises.".\n' % ns, "Require Premises.\n"):
        cases.append(("no Require in %r" % text, True, {lib: text}, None, 0))
    cases += [("Shapes and Images", True, {lib: "From %s.Core Require Import Shapes Images.\n" % ns}, None, 0),
              ("premises from a unit at release.yaml's model", True,
               {uses: "From %s.Core Require Import Premises.\n" % ns}, None, 0),
              ("premises with no unit at a model of its own", False,
               {lib: "From %s.Core Require Import Premises.\n" % ns}, None, 0),
              ("another project's unit, each way", True,
               {lib: "Definition w := 0.\nFrom %s Require Other.\n" % zlib,
                uses: "From %s Require Import Proofs.json.fuzzer_parse_bjdata.lib.Witness.\n" % ns}, None, 2)]
    for commit, checker, n in ((helpers.B_COMMIT, helpers.B_CHECKER, 2), (helpers.A_COMMIT, helpers.A_CHECKER, 0)):
        cases.append(("a harness at %s's model beside its sibling at its project's" % commit[:8], False,
                      {zlib_own: "Definition o := 0.\nFrom %s.Proofs.zlib.api_driver.lib Require Sib.\n" % ns,
                       sib: "From %s Require Import Own.\n" % zlib}, harness_and_sibling(commit, checker), n))
    cases += [("its own statements and proof library", True,
               {lib: "From %s.json.fuzzer_parse_bjdata Require Import Statements.\n" % ns,
                json_uses: "From %s Require Witness.\n" % json}, None, 0),
              ("release.yaml's checker built from another model", True,
               {lib: premises + "From %s Require Other.\n" % zlib,
                uses: "From %s Require Import Proofs.json.fuzzer_parse_bjdata.lib.Witness.\n" % ns},
               release_at_json_model, 3),
              ("three files", True,
               {lib: "Definition w := 0.\nFrom %s Require Other.\n" % zlib, json_uses: premises,
                uses: "From %s Require Import Witness.\n" % json}, None, 3)]
    for ident, harness, target, then in (("json", "fuzzer_parse_bjdata", "Witness", None),
                                         ("zlib", "checksum_fuzzer", "Own", helpers.name_harness_model)):
        requiring = needle if then is None else json_needle   # a file of a unit at release.yaml's model
        partial = "From %s Require lib.%s.\n" % (ns, target)
        for what, text, n in (
                ("`.%s` alone, in a comment" % ident, "(* see .%s *)\n" % ident + partial, 1),
                ("`%s.` alone, in a comment" % ident, "(* %s. *)\n" % ident + partial, 1),
                ("`.%s` alone, in the Require" % ident, "From %s.Proofs.%s Require lib.%s.\n" % (ns, ident, target), 1),
                ("`%s.` with no `.%s`, in the Require" % (ident, ident),
                 "From %s.Proofs Require %s.%s.lib.%s.\n" % (ns, ident, harness, target), 1),
                ("both forms", "Require %s.Proofs.%s.%s.lib.%s.\n" % (ns, ident, harness, target), 1),
                ("%s beside no dot" % ident, "(* %s %s *)\n" % (ident, harness) + partial, 0),
                ("no identifier", partial, 0)):
            cases.append(("%s's identifier: %s" % (ident, what), then is None,
                          {(lib if then is None else zlib_own): witness, requiring: text}, then, n))
    a, b = lib.replace("Witness", "A"), lib.replace("Witness", "B")   # judged in this order
    for what, first, second in (("the refused one second", json, zlib), ("the refused one first", zlib, json)):
        cases.append(("Witness under two prefixes, " + what, True,
                      {lib: witness, zlib_witness: witness, a: "From %s Require Witness.\n" % first,
                       b: "From %s Require Witness.\n" % second}, None, 1))
    # a library no tree before these two asks for: a lookup kept across runs answers the second with the first's files
    json_shared, zlib_shared = lib.replace("Witness", "Shared"), other.replace("Other", "Shared")
    shared = "From %s Require lib.Shared.\n" % ns
    cases += [("a partial name of two files", True, {json_shared: witness, zlib_shared: witness, json_uses: shared},
               None, 1),
              ("the same partial name of one file, in the next tree", True, {json_shared: witness, json_uses: shared},
               None, 0)]
    return cases


class ModelImportRule(unittest.TestCase):
    """check_model_import, whose library lookup each process makes once a run and whose needle test searches for each
    identifier first, gives the base's findings (the copy above), as text and in the base's order: on each tree of
    model_import_cases, each a subtest, on one process, on four, and with a scope of one of its planted files; and on
    this repository's whole file list, forked_map judging the same files, one in MODEL_IMPORT_STEP, in both runs."""
    OWN, OTHER = test_lint.ModelImport.OWN, test_lint.ModelImport.OTHER   # what ModelImport.plant reads of its case

    def test_planted_trees(self):
        for name, own, files, then, n in model_import_cases():
            with self.subTest(case=name), tree() as t:
                test_lint.ModelImport.plant(self, t, files, own)
                if then is not None:
                    then(t)
                loaded, walked = facts.load(t.root), lint.walk(t.root)
                want = [str(f) for f in check_model_import(loaded, walked)]
                self.assertEqual(len(want), n, want)
                self.assertEqual([str(f) for f in lint.check_model_import(loaded, walked)], want)
                self.assertEqual([str(f) for f in lint.check_model_import(loaded, walked, jobs=4)], want)
                scope = {max(files)}
                self.assertEqual([str(f) for f in lint.check_model_import(loaded, walked, scope)],
                                 [str(f) for f in check_model_import(loaded, walked, scope)])

    def test_a_sample_of_this_repository(self):
        """The whole file list `git ls-files` gives, with forked_map patched in both runs to judge, serially, one in
        MODEL_IMPORT_STEP of the files it is given: the rest of each run is whole, and both judge the same files."""
        if not os.path.isdir(os.path.join(REPO, "projects")):
            self.skipTest("no projects/ in %s: no proof files to sample" % REPO)
        if not os.path.exists(os.path.join(REPO, ".git")):
            self.skipTest("%s is no git checkout: no `git ls-files` to list" % REPO)
        files = [rel for rel in helpers.git(REPO, "ls-files", "-z").split(NUL) if rel]
        loaded = helpers.load_whole()
        judged = []

        def sample(fn, items, jobs, chunksize=16):
            judged.append(items[::MODEL_IMPORT_STEP])
            return [fn(item) for item in judged[-1]]
        with mock.patch.object(lint, "forked_map", sample):
            want = [str(f) for f in check_model_import(loaded, files)]
            got = [str(f) for f in lint.check_model_import(loaded, files)]
        self.assertEqual(got, want)
        # each run judges the same files, or neither judges any: a tree with no unit at a model of its own
        self.assertIn(len(judged), (0, 2))
        self.assertEqual(judged[1:], judged[:1])


if __name__ == "__main__":
    unittest.main()
