#!/usr/bin/env python3
"""made_from.py: which proof files of a unit were made from a file that carries Anthropic's licence lines,
among the files with no licence lines, the files whose licence lines are Anthropic's tag without Anthropic's
copyright line, the files whose licence lines are only `Modified by` lines and the files with no copyright line or
tag that name a path of another fuzz target, and the licence lines each takes (docs/adding-a-proof.md, requirement
7).  This file is the one generator of every unit's made-from record; each unit's evidence/licence/made_from.py
holds only that unit's data and calls it.

Usage (from the top of a checkout of this repository; L is a unit's directory
projects/<p>/<h>/proofs/provenance/evidence/licence):
  python3 L/made_from.py [--history TSV] [--apply] [--record-first-added] OUT.tsv
  python3 L/made_from.py --record [--apply] [--history TSV] RECORD
  python3 L/made_from.py --check [--history TSV] [--top TOP] [RECORD]
  python3 dev/licence/made_from.py --unit-file L/made_from.py

The unit file.  A unit's L/made_from.py holds, in this order and nothing else: an optional `#!` line and comment
lines; a docstring of one sentence that states the rule and names dev/licence/made_from.py; `DONORS = (...)`, a
tuple of "<project>/<harness>" string literals (the fuzz targets whose proof files the unit's history copied or
relocated: a file's text came into the repository when the file first came at its path in the unit or in one of
them), `()` for none; `HISTORY = ...`, the name of a file in L, a string literal, or `None`: the --history that
--check reads by default (history-named.tsv, the record's own, where the record was made with one); comment lines
and blank lines may stand between these parts; then FIXED_BLOCK of this file, byte for byte, to the end of the file.
The fixed block finds dev/licence/made_from.py seven directories above the unit file, loads it under the name
licence_made_from, and calls main() with the unit file's path; when it cannot load this file (missing, unreadable,
or an error while it loads) it exits 4.  The unit is the <p>/<h> of the unit file's path; a unit file at any
other path is refused.  Before it reads any other file, main() reads the unit file from disk and checks it, with
ast and with its text: a def, an import, a computed value (a call, a name, an operator) given to a data name, a name
other than DONORS and HISTORY, a missing or longer docstring, a line of the fixed block changed, added or taken away,
a coding declaration (PEP 263) on line 1 or 2, utf-8 included, or a byte order mark at its start (Python could
read the file as another text than the check reads, and a unit file needs neither), or a wrong path, is refused
with exit 4, naming the part that is not allowed.  So a unit file holds data and no code, and no unit's generator
can drift from another's.  --unit-file PATH does that check alone: exit 0 the file holds only its data and the
fixed block, exit 4 it is refused.  A unit file whose fixed block no longer calls this file never reaches the
check, so the made-from job of .github/workflows/pr.yml runs --unit-file on each unit file before its --check.
The data are read from the unit file's text (its checked literals), never from the process that runs it.

The files: every .v file under projects/<p>/<h>/proofs/ outside provenance/ (unit_texts), each by its path under that
folder.  A file of another fuzz target that a run reads (Named origins in another fuzz target, below) is held apart
from them by its type (Far) and named by its path proofs/<p>/<h>/<rest>: a file of the unit under a folder
proofs/<p>/<h>/ of its own is the unit's file, never that one, and that one is never the unit's; a copy in another
unit and its source (Copies in other units, below) are held by their lines of code alone (Unit.copies), never as files
of the unit.  A file is Anthropic-licensed when its first 10 lines hold `Copyright <year> Anthropic PBC`.  The files
decided: those whose first 10 lines hold no copyright, SPDX or `Modified by` line and no comment of a program's
instruction words; those whose licence lines are Anthropic's tag, `(* SPDX-License-Identifier: Apache-2.0 OR MIT *)`
or the earlier bundle's `Apache-2.0`, perhaps with `Modified by` lines, without Anthropic's copyright line (the licence
rule of `oft lint` refuses them); those whose licence lines are only `Modified by` lines (lint reads them as MIT); and
those whose opening comments name a path in another fuzz target's proofs folder (Named origins, below), whether or not
a file is there, and whose first 10 lines hold no copyright line, no SPDX tag and no comment of a program's instruction
words, whatever comment comes first in them (a `Relocated from` comment above their `Modified by` lines, or a
`Modified by` comment over several lines at line 1, which the other three kinds leave undecided).  A decided file made
from a source keeps its own `Modified by` lines: its leading licence comments (after the tag of a tagged file) and
every other whole `Modified by` comment among the comments that open it, wherever it stands, below a note or below its
line 10.  They stay, in their order, after the licence lines it takes and above its other comments; one that is
exactly a comment of those its source gives is not written again.  With a record of removed words, neither is one that
stands in the place of such a comment, as the comment with the words the record names for the file taken out or
replaced, when the file carries the line that says so (Removed words, below).

Measure.  A file's lines of code are its lines with a character outside comments (which nest), after its licence
lines.  Each line is compared after four masks, in this order: module paths (OssFuzzTheorems. or OSSVerify., then
Proofs.<p>.<h>.lib... or <p>.<h>.images), module names (the stem of a .v file of the unit or of its images),
addresses (0x...), decimal numbers.  The decision reads the lines of code without From/Require/Import/Export lines
(every file of the unit has such lines, so they show nothing of where a file came from), each of them whatever its
length, as one list of tokens, in order and across line ends (tokens): a mask's character, an identifier, a run of
digits, or a run of other characters that are not blank.  Each run of K (5) tokens in a row is hashed (kgram_hash:
blake2b of the tokens joined by blanks, a digest of 8 bytes read big-endian, never Python's hash()), and of each
window of W (16) hashes in a row the smallest is kept, of equal smallest ones the rightmost (fingerprints:
winnowing, Schleimer, Wilkerson and Aiken 2003): two files that share a run of W + K - 1 tokens share a fingerprint,
whatever stands around it and in whatever order such runs come.  A text of fewer than W hashes keeps its smallest,
and one of fewer than K tokens has none.  A file's fingerprints are the hashes kept with their positions, one entry
for each position, in position order (Unit.prints), and a file holds the hashes of its fingerprints.  A hash is base
when more than CUTOFF (50) of the unit's .v files outside provenance/ hold it, whatever their licence lines
(Unit.base): text that many files share, as a common tactic or proof shape is, shows nothing of where a file came
from.  The base is counted once, before any file is decided, over files whose lines of code --apply does not change,
so a run on the output of --apply counts the same base.  Against a source: held is the number of the file's distinct
hashes that the source holds, base ones included; held_distinctive the number of its distinct hashes that are not
base and that the source holds; share = held_distinctive / the number of the file's distinct hashes that are not
base (0 when it has none).  The best source is the Anthropic-licensed file with the largest held_distinctive; on a
tie the largest held, then the file X.v beside a twin X_cf.v, X_cfw.v, X_cfwi.v or X_mf.v, then the file with the
same name, then path order.  No source is best when none holds MIN_F (8) of the file's hashes that are not base, so a
file that has no such hash has no best source.  A file is scored only against the sources that hold a hash of it
that is not base (an index of those hashes, to the licensed files that hold them).  A file whose named origin the
run licenses while the file is undecided, or whose named origin is a file of another fuzz target with Anthropic's
copyright line, takes it with no score, unless its history row decides it (Named origins, below).  A run of a unit of
POOL_FLOOR (200) .v files or more measures each of them (the number of its lines of code that the decision reads, and
its hashes) before it decides any file, in a pool of processes: one for each CPU nproc counts (cpus), or half as
many, at least one, in each of the two runs of --check, which run at once (Unit.measure_all, processes); a smaller
unit, or a run given one process (one CPU, or two or three under --check), measures each file when the run first reads
it.  The counts and the hashes are the same either way, from the same functions, kept in the run's memory for that run
alone, so the rows are the same; a worker that fails fails the run as the run fails on its own (measures).

Rule: a file was made from its best source when held_distinctive >= HELD_F (47: `made from (block)`, a block of
Anthropic's code is a copy whatever the file's size), or share >= SHARE (0.5) with held_distinctive >= MIN_F (`made
from (share)`, half of a small file), or an Anthropic-licensed file holds a run of RUN_F (9) or more of the file's
fingerprints that are not base (`made from (run of N)`: a copied tactic or proof body in a large file; a run is a series
of them in a row, in position order, whose hashes the source holds, the base ones left out of that sequence so that they
break no run, and N the number of distinct hashes in the run with the most: a hash repeated in a row counts once, and is
no run of its own, since a file that repeats one run of tokens is not a copy of a source that holds it; the file with
the largest N, then the first path, is its source, and the row is counted against it), or the history
TSV names it (path, source; history.py writes it: the commit that first added the file added it as a copy of a file
with Anthropic's lines).  A history row comes first while it waits: the named file waits while its source carries no
licence lines, and is made from it when the source carries them while the file waits, before the run or by it,
whatever its named origin (one of another fuzz target, which carries Anthropic's lines from the start, among them) or
the rule finds; when the run can license no other file and the source still carries none, the wait fails (the wait of
a file that left-bare.tsv declares never fails: it stands to the end of the run, where its history source, when that
is licensed, comes first).  After a failed wait the history row decides its file only when the run has licensed its
source by the time it decides the file: a file that names no origin is open to the rule meanwhile, and is made from
its history source when that is licensed while the file is undecided; a file that names one is decided by the two
together, once no other file is left to join the licensed files by a history row or a named origin, by its history
source when that is licensed then, or else by its named origin when that is (an origin of another fuzz target always
is), so that a history source that the run licenses only after the file (one whose named origin is the file, say)
does not decide it; and while neither is licensed, the file waits for its origin, or is open to the rule when it may
stop waiting for it (Named origins, below), and the two decide it in the same way when either is licensed while it is
undecided.
A file whose text came into the repository's history after the file's
(the first commit, on any ref, that added a file at its path in this unit or in a fuzz target of DONORS, as
evidence/licence/first-added.tsv records it; --record-first-added writes that file from the git history of a clone
that has the branches the unit was built on) is never its source by the rule; a named origin and a history row take
no such test.  The run licenses one file at a time, the strongest first (licensed_in_order).  The licensed files
start as those with Anthropic's copyright line.  Each file whose history row names a licensed file while the file
waits joins them; so does each file whose wait failed and that names no origin, when its history row names a
licensed file, and each file with no history row whose named origin is licensed (an origin of another fuzz target is,
from the start, and never joins them); and when none of those is left, each file whose wait failed and that names an
origin joins them by its history source when that is licensed, or else by its origin when that is, all of them read
against the same licensed files.  That repeats until none is left;
then, of the files the rule finds made from a licensed file, the one with the largest held_distinctive, then the largest
held, then the first path joins them, and the history rows and named origins are read again.  When the rule finds none,
every file it finds written here or borderline that takes the decision of a copy in another unit (Copies in other
units, below) is decided at once, against those same licensed files, and they all join them, made from their best
sources, and the history rows, the named origins and the rule are read again.  When neither finds one, each history
row that still waits fails; when none waits, each file that waits for an origin with Anthropic's tag alone, or for its
origin on a cycle of named origins of which no file is licensed or tagged, stops waiting (Named origins, below); the
run ends when neither is left, and each file the rule decides that is still undecided then is written here (or
borderline).  A file licensed in the run is a candidate source for each file still undecided when it joins, and a
file decided is not decided again, so no chain of sources returns to a file of the chain, and each ends at a file that
carried Anthropic's lines before the run.  An undecided file has at most one claim at any moment (its history row
while it waits, or else the one of its history row and its named origin that it has), except a file whose wait
failed and that names an origin, and such files are decided together against one set of licensed files, as the files
that copies decide at once are; every choice is made by numbers and paths, so the record is the same for any order of
the files.  A file made from its source
takes the source's licence lines (its copyright, its SPDX tag, its `Modified by` lines, as this run leaves them, or,
with --copy-sources, as carried gives them), then its own `Modified by` lines, then one line

  (* Modified by Theorem Labs, 2026-11: made from proofs/<source>, with its <kinds> changed; N of its M lines of
     code are new or changed and K lines of the source are left out. *)

(one line; the form of the reac-pw targets' lines), where every line of code, Require lines included, is aligned
with the source's after the four masks, N = this file's lines of code not matched, M = its lines of code, K = the
source's lines of code not matched, and a kind is named when a matched pair of lines differs with the other three
masks applied.  Paths are spelled proofs/<p>/<h>/<path>, as every such line in this repository spells them.  The
licence lines go at the top of the file, in place of its leading licence comments (the copyright and the tag within
its first 10 lines, counted in the file's lines as written, where lint reads them), and its own `Modified by` lines
that stood lower come up under them, so that the new line goes under the last of them (requirement 7) and no comment
is lost; its other comments, a note among them, and its lines of code stay as they are, below (own_and_rest; the
code is checked, for every file a run writes).  A source's licence lines, and a written file's own `Modified by`
lines, are copied as whole comments: a `Modified by` comment that goes on over several lines is copied with all its
lines (licence_comments, opening_comments).  A source's licence lines are every licence comment among the comments
that open it, with no bound of 10 lines, each whole, in order, to its first line of code (source_licence); the
10-line rule is for the copyright and the tag of the file as written, above, so the source's `Modified by` lines
below its line 10 are taken too.  A comment of another kind among them, such as a note of the branch the file was
carried from, is passed over and not copied, so the copyright and the tag below such a note are taken too; a source
whose lines taken hold no Anthropic copyright line is refused.  No file is written whose comments and string
literals do not close, read by oft lint's own Rocq lexer (tools/oft/rocq.py, which the checkout at --top must hold;
READS names it): the run stops and names it instead.  A tagged file that the rule finds written here takes the
repository's licence: its tag becomes `(* SPDX-License-Identifier: MIT *)`, its leading `Modified by` lines after
it as they are.  A file with no licence lines, or of the fourth kind above, that the rule finds written here is not
changed.  A file with Anthropic's copyright line whose tag is the earlier bundle's `Apache-2.0` takes the final
package's `Apache-2.0 OR MIT` (LICENSES/anthropic-proofs-NOTICE); the files decided above include those with the
tag `Apache-2.0` alone.

A file below the rule with a best source, and with share >= BORDER (0.25) or held_distinctive >= HELD_F // 2 against it,
is listed as borderline (decision: `borderline: written here`).  OUT gets one row per file decided, in the columns of
HEADER: path; held, held_distinctive and share, counted against the row's source as above; lines_of_code, the number of
the lines of code the decision reads; best_source, the row's source (its best source, the source of its run, of its
history row or of its named origin), or `-` for none, where held, held_distinctive and share are 0; decision; and line,
the `Modified by` line the file takes, or `-` for a file made from its named origin that takes none (Named origins), the
reason of a file left bare, or nothing.  A row of a decision --apply carried out before this measure, an applied or a
stamped row that a record keeps (Refreshing the record, below), keeps the numbers of the measure that made it, which
counted lines of code held in order (a longest common subsequence): no run gives such a row again, and --check compares
none of them.  The decided files come in path order, then the rows of the tag pass.  --apply writes the files.  Run on
its own output it changes nothing.  Every refusal of a run -- a write that would change a file's code, a copyright or
tag that would not fit in the first 10 lines, licence lines taken that hold no Anthropic copyright line, a file whose
comment would not close, and the three refusals of --record below -- is decided before the run writes OUT or any .v
file, so a refused run writes neither (--record-first-added writes first-added.tsv before them).

Removed words.  A release carries this file, and no release carries the record of the words removed from copies'
comments or the publication checks' matchers, so this file holds neither and names neither.  --copy-sources FILE, to a
run, to --record or to --check (which gives it to each of its runs), is
the record of each copy's source and of the words removed from its carried lines or replaced there: UTF-8,
tab-separated, comment lines starting with `#`, then the header COPY_SOURCES_HEADER, then rows `source` (pr, copy,
source_path, source_commit, source_sha256, kept, and `-` twice), `removed` (pr, copy, `-` four times, kind, word),
`replaced` (pr, copy, `-` three times, replacement, kind, word) and `ambiguous` (pr, copy, `-`, the 40 lower-case hex
digits of a commit or `-` (the squash commit's form), `-`, an account of its candidates, and `-` twice), a copy named
by its path from the top of the
repository, projects/<p>/<h>/proofs/<path>, kind one of WORD_KINDS (a `removed` row's also COMMENT_KIND for ordinary
comment text, or LISTING_KIND for a listing moved to its own code file), and a newline in a word or replacement written
`\\n` (copy_sources_of; a row of another form is refused with exit 4, naming its line).  A commit id is a word of its 40
lower-case hex digits, which stands in a line wherever the line prints 7 or more of its first digits with no letter,
digit or `_` right beside them (PRINTED_ID, word_spans).
A file made from a source keeps its own line in place of the source's line, which
then stands once as the file's, when the own line is the source's line with the words that the record names for that
copy taken out (a removed text is a word or a phrase, up to a whole sentence, matched alike): every place where one of
them stands, each with at most one blank, comma, semicolon or colon right before or right after it, or with one or two
of PREPOSITIONS and the white space around them before it, and words that stand together in parentheses (one space
between neighbours) with the parentheses and the blanks before them (span_forms), with every word that the record
replaces for it, if any, replaced by its replacement (swapped), or with none replaced (carried tries those two forms
only); and only when the file carries the line that names the kinds of its removed words, in WORD_KINDS's order, joined
as a sentence joins them: `(* Modified by Theorem Labs, 2026-11: <kinds> in comments removed. *)`, or, for commit ids
alone, with `replaced by public commits or removed` in place of `removed`, or, when the record replaces a word, the
second of those two (said_of).  Each own line takes one place at most, the source's lines in order, and one that is
exactly a line of the source takes that line's place before any other line takes it (carried).  A `source` row and an
`ambiguous` row change nothing.  A line that differs from the
source's by any word the record does not name for that copy, other than one or two of PREPOSITIONS before a recorded
word, is not equal, and the source's line is written as it is.  --check reads it as any input, needs no git, no
network and no matcher.  --publication-matcher FILE, to --apply alone,
is a publication-check module, imported into this process from that path whatever its name (load_matcher) and trusted
not to change this process, that defines refused(text): the words of text that a publication check refuses, a list of
(word, kind) pairs of strings.  Of the lines --apply would write, those a file takes from its source and its `made from`
line, one with a word that the matcher refuses refuses the run, naming the file, the line and the words (Refusals).  A
module that does not load (an error raised or an exit made while it loads, a syntax error among them) or defines no
callable refused exits 4 before the run; an error raised or an exit made by refused(), by a word it gives or by the
error's text, or an answer that is not a list of (word, kind) pairs of strings, exits 4, naming the matcher and the
line.  A matcher that changes this process -- rebinds a builtin or a module name, sets an error class's name to
something that is not a str, defines an error class whose type attributes run code, or ends the process itself, as
os._exit does -- is outside what this tool promises.  Without either option no word is taken out and none is refused, as
in a release's tree, which holds neither file.

Named origins.  A file names its origin in the comments that open it, before its first line of code, each whole and
every one, not only its licence comments, however far down they go (lib/AU/YFk0g.v of curl/fuzz_fnmatch at its line
90), and in each comment's own text, not in a comment inside it (named_origins).  Three forms name one: derive_y.py's
two notes, `derived from <path> of this library by derive_y.py` and `copied from proofs/<p>/<h>/<path>` with `by
derive_y.py` later in the same comment, their words split by any blanks; and a comment whose text, after `(*` and
blanks, starts with `Relocated from <path>` (a `Relocated from` later in a comment, and a `relocated from`, name
nothing).  The path ends at its first blank or at the `*)` that closes its comment, less each `.`, `,`,
`;`, `:` and `)` at its end; it is under the unit's proofs/, or it is a path from the top of the repository,
proofs/<p>/<h>/<path> of the layout before projects/ read as tools/oft/layout.py's canonical reads it (new_layout:
this file does not load layout.py, which READS would then name).  A path of the unit names no origin when ` at
<commit>` or ` (at <commit>)` (7 to 40 hex digits) follows it, when it is no .v file of the unit outside provenance/,
or when it is the file's own path; a path of another unit names no file of the unit, and names a file there by the
rules of the next paragraph.  A file whose comments name two different origins, of its unit or of another fuzz
target (a file of each are two, even when they are spelled alike: The files, above), names none, whatever their
licence lines, and the run says so on stderr.  An origin of the unit that carries no Anthropic copyright line before
the run and is no file the run decides (the MIT tag, a comment of a program's instruction words, a first comment over
several lines) names none either.
A file with a named origin waits until its origin is licensed, before the run or by it, and is then `made from (named
origin)`, with no score and no age test: the origin is its best source, held, held_distinctive, its lines of code and
share are counted against the origin (as for a history row, so a file whose origin holds fewer than MIN_F of its hashes
that are not base has its counts too), and, for an origin of its unit, its line is `-`.  --apply writes into it the
origin's licence lines as this run leaves them (source_licence), or, with --copy-sources, as carried gives them, then
each of its own `Modified by` lines that they do not hold, then the file without its leading licence comments and
those own lines (own_and_rest), and, for
an origin of its unit, no `made from` line (for an origin of another fuzz target, the one `made from` line that
far_sentence gives, if any: Named origins in another fuzz target, below); every refusal of a write holds for it.  An
origin that the run does not license gives the file the origin's own decision (written here, borderline, or a `left
bare` one, whose reason the file's row carries as its line), decided before the file, with the counts and best source
the rule gives the file; a tagged file's tag then becomes MIT, as above, and a `left bare` one is then plain `left
bare`, a row --check does not compare, since the file carries the MIT tag after --apply.  An origin with Anthropic's tag
alone that the run does not license is the exception: --apply gives it the MIT tag, after which it names no origin (a
file waits for it all the same, since --apply gives it Anthropic's lines when the run licenses it).  So when the run
would end, each file that still waits for such an origin stops waiting and is decided by the rule, as a run on the
output of --apply, where the origin carries the MIT tag, decides the file there when it is still a file a run decides (a
file the rule licenses carries Anthropic's lines after --apply, and no run decides it again); and the file still takes
the origin if the run licenses it while the file is undecided.  A cycle of named origins among the files the run decides
is the other exception: the first of its files that the run licenses cannot take its origin, so when the run would end,
each file of the cycle that still waits stops waiting in the same way, while the run licenses no file of the cycle and
no file of it is tagged, and the run says so on stderr, one line for each cycle.  When the run licenses a file of it,
the others wait again, and the file that names that one takes it, and so on round the cycle: on the output of --apply
that file carries Anthropic's lines and the cycle is gone, so a run there gives each file of the cycle that it still
decides the same row, and decides no file --apply licensed; a file of the cycle whose origin the run never licenses (a
file left bare is never licensed) takes that origin's decision, as above, and so does a file that leads into the cycle.
A history row that decides the file (Rule, above) wins over its named origin, and when the two name different files the
decision is `made from (history; it names <origin>)`.  At the end of the run, when a file left bare is decided, an
origin that is a tagged file the run does not license is not named there, since --apply gives it the MIT tag, after
which the file names no origin: the decision is `made from (history)`.  When the history row's wait failed, the two are
read together against the same licensed files: the file takes its history source when that is licensed, or else its
origin when that is.

Named origins in another fuzz target.  A path in the proofs folder of a fuzz target <p>/<h> other than the unit,
proofs/<p>/<h>/<rest> or projects/<p>/<h>/proofs/<rest>, whose rest is not under provenance/ (and has no empty, `.`
or `..` part), and at which a file can be (it holds no NUL, and no part of more than 255 bytes as UTF-8: NAME_MAX),
names a file there in two forms (far_named, far_path): a comment whose text starts with `Relocated from <path>`, as
above, and a comment that holds `copied from <path>` anywhere, with `by derive_y.py` after it or
without.  The path ends as above, and what follows it, ` at <commit>`, ` (at <commit>)` or ` at commit <commit>`, does
not stop it from naming the file, as it does a path of the unit.  A path of the unit keeps the forms and the rules
above.  Such a path names a file when it is a .v file that is there in the checkout at --top.  The file's origins are
the files it names that are there, of its unit and of other fuzz targets, counted before their licence lines are
read: two or more different ones name none, as above; one file of another fuzz target is its origin when that file's
first 10 lines hold Anthropic's copyright line, and when they do not the file names no origin and the rule decides it.
Such an origin carries Anthropic's lines before the run, so the file takes it at once, unless it has a history row:
the file then waits while that row waits, and its history source decides it when that is licensed while the file
waits; when the wait fails, that source is not licensed, and this origin decides the file at once (Rule, above);
when the two name different files the decision is `made from (history; it names proofs/<p>/<h>/<rest>)`.  The row
is `made from (named origin)` with no age test, its best_source the origin's path spelled proofs/<p>/<h>/<rest> (as
every path of a `Modified by` line is spelled), held,
held_distinctive, lines_of_code and share counted against the origin whatever their size (its lines of code masked
with the unit's module names, as the unit's files are; a file of another fuzz target adds nothing to the base), and
its line the one `made from` line it takes, or `-` when it takes none.  --apply writes into it the origin's licence
lines (source_licence; with --copy-sources, as carried gives them), then its own `Modified by` lines that they do not
hold, then that `made from` line, then the rest of the file.
It takes the line of a file the rule finds made from its source (sentence), which names the origin by
its path in its own fuzz target, proofs/<p>/<h>/<rest>, when two things hold (far_sentence): its lines of code differ
from the origin's as describe aligns them, for the counts of that line (a line of either that is not matched, or a
matched pair that differs in a kind, its module paths among them), so that a whole copy with no change takes none; and
none of its own `Modified by` lines written there names the origin after `copied from` or `Relocated from`: holds, in
its own text, `copied from <path>` or `Relocated from <path>` with a path that names that file as the paths above do, in
either layout, with a commit after it or not, which is then the file's one line, as derive_y.py's line is for a file of
the unit.  A path of the origin after other words (a bare `from <path>`, `made from <path>`) holds nothing back, nor
does a comment that starts with `Relocated from <path>`, which is no `Modified by` line.  An origin of the unit gives no
such line (Named origins, above).  The file then joins the licensed files and is a source for the unit's other files;
the file of another fuzz target never joins them, and is a source for no other file.  The files decided include a file
whose opening comments name a path in another fuzz target's proofs folder in one of the two forms that name it
(far_named, above), whether or not a file is there (The files, above): whether a file is decided does not hang on
another fuzz target.  So the files of other fuzz targets that a run reads for its named origins are each .v file that
is there at a path that a file it decides names in another fuzz target (far_paths, Unit.far; Copies in other units,
below, says what else it reads of them).  A path is not there only when the system says so (no such file, or a part
of it that is no folder), when what is there is no regular file (a folder named *.v), or when its whole path in the
checkout holds 4096 bytes or more (PATH_MAX, the most that a path given to the system holds, its closing NUL among
them) from the top of the checkout resolved once with os.path.realpath, as a run (on "." or on any --top) and --check
both resolve it (a path from the root of the file system, through no symbolic link, so that a run from the top through
a link and --check of the unit file through it read the path alike), so that no file there can be tested or read by
it; a path at which, or at a folder of which below the top of the checkout, there is a symbolic link
(it could lead out of that fuzz target's proofs folder), and a path that testing fails on otherwise, with an error of
the system (EACCES for a folder that cannot be searched, say), is a path that cannot be read (far_file).  A path with a
NUL or with a part of more than 255 bytes is none of these, and no run tests it: it is no path of that folder (above),
so it names no file there, whatever that fuzz target's folder holds, and a file is not decided for naming it
(names_another); far_path decides it from the path alone, before any test of the checkout, so that a file that comes to
that folder changes no exit.  A path too long for the system is read as not there from its length, before any test
(far_file), so that a file that comes to its folders changes no exit either; that length hangs on the checkout's top, so
far_path does not read it: whether a file that names such a path is decided does not hang on it.  These hold where the
file system encoding (sys.getfilesystemencoding()) is UTF-8, as under a UTF-8 locale and, by default, under the C locale
(PEP 538 and 540): under another encoding, a named path with a character that it cannot encode stops the run with an
uncaught exception (exit 5).  A run, and --check, tests each such path ending in .v, but one too long for the system,
that a file a run decides names, and reads each .v file there whole, as UTF-8, before it writes anything (read_inputs),
and refuses a path or a file that cannot be read with exit 4, naming it.  These files are held apart
from the unit's (Far): a path proofs/<p>/<h>/<rest> names the file of <p>/<h> there, and its row spells it so, even
when the unit's proofs/ holds a file of its own at proofs/<p>/<h>/<rest>, which is the unit's file and no file of
<p>/<h>.

Drift from another fuzz target.  A run reads files of other fuzz targets (below), so a unit's record can differ from a
run when those files change, are added, are removed or move; the made-from job of .github/workflows/pr.yml runs the
--check of every unit with a record in each run that starts it, whatever the change touches, and the next --check of the
unit reports it, with exit 1 or 3 in the four cases below, or 2 when a run refuses to write the decision that such a
change gives (below), or 4 when a path or a file there cannot be read (Named origins in another fuzz target).  For its
named origins, of another fuzz target a run reads only each
path ending in .v there that a file it decides names (far_paths): whether a .v file is at it, and the text of each one
that is, of which it uses only whether its first 10 lines hold Anthropic's copyright line, the hashes it holds, the
licence lines it gives, which --apply writes (with --copy-sources, as carried gives them) and no row shows, and its
lines of code, against which the `made from`
line of a file made from it is counted (far_sentence), which --apply writes and that file's `made from (named origin)`
row shows.  So a change there reaches a row through a named origin only through the origin of a file that names such
paths -- none, a file of its unit, or a file there, and at which path -- and through the hashes and the lines of code
that such an origin holds; what a run reads of other units for their copies, and which change there moves a row,
Copies in other units (below) says.  Each case starts from a tree on which --check passes, as after `--record
--apply`, so that a run there licenses no file: each row it gives is one a run gives again (given_again).

The first case: a file that left-bare.tsv does not declare and that has no origin comes to have one, a file there with
Anthropic's copyright line: the files it names that are there, of its unit and of other fuzz targets, come to be exactly
that file, by an add, an edit or a move-in of such a file, or by a delete or a move-out of another file there that it
names.  The run's row for it is then `made from (named origin)`, or `made from (history; it names
proofs/<p>/<h>/<rest>)` when its history row decides it by a file that the same change licenses while that row waits
(Rule, above); a history source that the change licenses only after the row's wait fails, as one whose named origin is
the file, leaves the file `made from (named origin)`.
Neither is a row a run gives again, so --check exits 1, not 3, naming it as a decision --apply
carries out; `--record --apply` carries it out.  The second case: a file that left-bare.tsv declares, whose origin is a
file F there with Anthropic's copyright line (the files it names that are there are exactly F), and that no history row
with a licensed source decides first.  --check compares its row, `left bare (overrules made from (named origin))`, its
best_source F's path and its counts taken against F, so the row moves, and --check exits 3 (drift), when a change alters
how many of the declared file's distinct hashes (held, held_distinctive) F holds; when F moves to another path that the
declared file names, which its best_source then names, its counts as they were; when the files there stop being exactly
F with that line (F loses the line, is deleted or moved out, or another file the declared file names comes there), after
which the file names no origin and the rule decides it; and when they come to be exactly one such file, again or for the
first time.  A change to F that leaves as they were both the declared file's distinct hashes that F holds and
Anthropic's copyright line in F's first 10 lines moves nothing: other licence lines of F, say, or code added to F that
gives it no new run of K tokens in common with the declared file and that stands more than W + K - 1 tokens from each
run of K tokens that the two share (code put among those runs changes F's windows of W hashes, and so which hashes F
holds).  The third case: a file that left-bare.tsv declares, whose origin is a file F there as in the second case, and
that a history row with a licensed source decides (by_history).  --check compares its row, `left bare (overrules made
from (history; it names proofs/<p>/<h>/<rest>))`, counted against the history source, a file of its unit, so that no
change to F's code moves it.  The row moves, and --check exits 3, when F moves to another path that the declared file
names, which the row then names; to `left bare (overrules made from (history))` when the files there stop being exactly
F, as in the second case; and to `left bare (overrules made from (history; it names proofs/<p>/<h>/<rest>))` when they
come to be exactly one such file, again or for the first time.  The fourth case: a file names one file of its unit, U,
and paths there.  While a .v file is at one of those paths, whatever its licence lines, it names two or more origins,
and so none; while none is, it names U alone, when U is an origin at all (U carries Anthropic's copyright line or is a
file a run decides: Named origins).  When the first .v file comes to those paths, or the last one goes, the file's row
moves between the row it takes with U as its origin (Named origins) and the row it takes with none, unless the two are
one row: as they are when a history row decides the file by U itself, licensed, whose decision then names no other
origin (by_history), so that both rows are `left bare (overrules made from (history))`, counted against U, for a
declared file, whatever the file there carries, the MIT tag or Anthropic's lines (an undeclared one carries
Anthropic's lines after --apply, and no run decides it); and when no history row with a licensed source decides the
file, U is not licensed, and either U's decision is the rule's decision for the file (`written here` for both, say) or
the file is declared and the rule finds it made from no source (both are plain `left bare`); and no row moves when U
is no origin.  The file's new row is one a
run does not give again, a `made from` row, so that --check exits 1, when the file, undeclared, is made from U,
licensed, as the file there goes, or is made from a source by the rule as the file comes, where it took the decision of
U, not licensed, though the rule finds it made from that source (the record's row gives that source and its counts, with
the decision of U).  Any other row it moves to is one a run gives again -- a declared file's, as when `left bare
(overrules made from (named origin))`, counted against U, licensed, gives way to the rule's row, or when `left bare
(overrules made from (history; it names <the path of U>))` gives way to `left bare (overrules made from (history))`
where a history row decides the file by a licensed source other than U, U licensed or not; and an undeclared file's,
when it takes the decision of U, not licensed, and that is not the rule's decision for it -- and the exit is 3, unless
a row that follows is a `made from` row (below).

Each such change moves too rows that follow from the file whose row or origin it changes (the file of the case), but of
those never the row of a file that was tagged (--apply gave it the MIT tag or Anthropic's lines, and no run decides it)
or whose history row's source is licensed before the change (its row names its named origin by that file's path alone).
While the change licenses no file, the files a run licenses are the same, and so is each count and best source that the
rule gives: a file whose named origin is the file of the case, or in turn one of those, and that takes its origin's
decision (Named origins) takes the new one, its counts and best source the rule's, as they were (given), so the change
moves no other row when it moves only the counts of the file of the case, and no file left bare that waits for its
origin before the change and after it, whose row is plain `left bare` whatever that origin's decision.  In the fourth
case the change can also make or break a cycle of named origins, and so change whether a file of the cycle waits for its
origin or is decided by the rule at a stall (Named origins): that file's decision moves, its counts and best source the
rule's, as they were, even where the row of the file of the case does not move, and the rule can find it made from a
source, and it then joins the licensed files.  When the change licenses a file (the file of the first case, or of the
fourth with exit 1, or such a file of a cycle), that file joins the licensed files: each file still undecided whose
history row names it, or that waits for it as its origin, is made from it, `made from (history ...)` or `made from
(named origin)` (the history row first: Rule, above; a file left bare takes `left bare (overrules ...)` of that
decision, counted against it), and in turn so are the files whose history row or origin names one of those, and a file
that holds its code can be made from it by the rule; the row of each file the change licenses is one a run does not give
again, and --check exits 1.  Where a run refuses to write a decision that such a change gives (the refusals above, as
when an origin's copyright line stands below a line of code in its first 10 lines, so that the lines it gives hold
none), the run exits 1, and --check cannot decide (2).  No other change there moves a row, but those that Copies in
other units (below) names: those reads, and the reads of that paragraph, are all that a run makes of another fuzz
target, whether a file is decided does not hang on another fuzz target (The files), the rule reads no file of another
fuzz target and the base counts none, the licence lines such an origin gives are written by --apply (with
--copy-sources, as carried gives them) and shown by no row, and a file that --apply made from such an origin carries
Anthropic's lines, so that no run decides it or reads the paths it names.

Copies in other units.  Equal code measured against sources of equal code gets one decision in each unit that has a
record.  When the rule finds no file made from a licensed file (Rule, above), a file it finds written here or
borderline takes the decision of a copy in another unit when three things hold: (a) its lines of code and the copy's
are equal, each as copy_key reads them (the lines of code after the licence lines, with their module paths masked and
no other mask: neither the unit's module names nor addresses nor numbers), and they hold more than one line that is no
From, Require, Import or Export line; (b) the copy's row in its unit's made-from.tsv, as that file stands in the
checkout, says `made from (block)`, `made from (share)` or `made from (run of N)`, whole (RULE): not a named origin, a
history row, a stamped row, a `left bare` row or a decision of this paragraph; and (c) the file's best source, which
its row names, is a licensed file, with Anthropic's copyright line in its first 10 lines before the run or licensed by
the run (its text as written holds that line there), and its lines of code, read as in (a), are those of the copy's
source, the file of the copy's unit that the copy's row names as its source.  The file is then made from its own best
source, as a file the rule finds made from it is: it joins the licensed files, --apply writes that source's licence
lines (with --copy-sources, as carried gives them), the file's own `Modified by` lines and the one `made from` line
that names that source (sentence), and its row
keeps the rule's counts and best source, with the decision `made from (copy in proofs/<p>/<h>/<path>)`, which names
the copy by its unit and its path there.  When several copies qualify, the row names the first in the order of the
string <project>/<harness> of its unit, then of its path; their own decisions do not change the file's.  Every file that
qualifies where the rule finds none is decided then, all against the same licensed files, each row read before any of
them joins, so that two files with one copy are each made from their own best source and never from each other, and
no order of the files changes a row; then the run reads the history rows, the named origins and the rule again, with
the files decided so among the candidate sources, and decides this again where the rule next finds none.  That
repeats until nothing changes, and ends, since the licensed files only grow; a file decided so keeps its decision, as
every file decided does.  A row of this decision is no copy for another file (it is no RULE decision), so no decision
passes along a chain of copies; and a file that left-bare.tsv declares is never decided so: it stays as declared.

The other units are those, other than the unit, whose projects/<p>/<h>/proofs/provenance/evidence/licence/made-from.tsv
is in the checkout at --top, found by listing projects/ and each projects/<p>/ in it: a name there that is no folder,
that is a symbolic link (it can lead to the unit's own folder, or out of the checkout), that a row cannot hold (not
UTF-8, or with a tab, a newline or a CR, which split a row or a line), or whose path, or whose path to its record, is
too long for the system (4096 bytes or more, PATH_MAX, from the top of the checkout resolved once with
os.path.realpath, as for a row's path below, so that a run from the top, through a symbolic link or not, and --check
read it alike) is no unit, and refuses nothing.  Of each a run reads that record, and of each of its rows decided by
score (RULE) whose path and source column can each name a file of that unit's proofs/ (below) the copy, the file there
at the row's path, and, when the copy's lines of code (copy_key) are those of a file of the unit with no Anthropic
copyright line in its first 10 lines (one a run can decide) and hold more than one line that is no From, Require,
Import or Export line, the copy's source; it reads each whole, as UTF-8, before it writes anything (read_inputs,
copies, Unit.copies), and refuses with exit 4, naming it, one that is there and cannot be read, and a folder of those
it lists, or of those on the way to a record, a copy or a source, that is there and cannot be listed or searched, or a
name in it that cannot be tested.  It tests each part of the path from projects/<p>/<h> down to the record, to a copy
and to a source with os.lstat, which follows no link, before it opens the file: when one is a symbolic link, which can
lead to the unit's own files or out of the checkout, that record is no record of another unit (the unit is passed
over) and that row is no copy, as a folder that is a link is no unit, and that refuses nothing.  A copy or a source
that is not there is no copy, and so is a row whose path or source column can name no file of that unit's proofs/,
read from its text before any system call: one with an empty, `.` or `..` part; one under provenance/, which a unit's
own files leave out (The files, above); one with a part that holds a NUL or more than 255 bytes (NAME_MAX); and one
of 4096 bytes or more (PATH_MAX) from the top of the checkout resolved once with os.path.realpath, as Named origins in
another fuzz target reads such a path.  The other unit's record is then stale, which refuses nothing of the unit.
These hold where the file system encoding (sys.getfilesystemencoding()) is UTF-8, as under a UTF-8 locale and, by
default, under the C locale (PEP 538 and 540): under another encoding, a folder name is read in that encoding, so which
folders are units, and how a row names them, can hang on the locale (under ASCII, as under the C locale with
PYTHONUTF8=0 and PYTHONCOERCECLOCALE=0, a name that is not ASCII decodes with surrogates and reads as not UTF-8, so
that a unit whose name is UTF-8 and not ASCII is no unit), and a row decided by score stops the run with an uncaught
exception (exit 5), as a named path does, when its path column, or its source column once the path column can name a
file, holds a character that it cannot encode and passes the other tests of its text (no empty, `.` or `..` part, not
under provenance/, no NUL and no part of more than 255 bytes).  So a
row moves when a row of such a record is added, taken out or changed (its path, its decision or its source column),
when the lines of code of such a copy or of its source change, and when a record is added to a unit or taken from one,
a folder's name or kind (a link, say) among the ways, and when a part of a path to a record, a copy or a source comes
to be a link or stops being one; none of these files is in READS, and the made-from job of .github/workflows/pr.yml runs
the --check of every unit with a record in each run that starts it, whatever the change touches, and the next --check of
the unit reports it.  On a tree on which --check passes, as after `--record --apply`, a run licenses no file, so each
file a copy decided carries Anthropic's lines and no run decides it again: a change there moves no row of such a file,
and moves a row only where a file that a run still decides, written here or borderline, comes to take a copy's decision.
The run's row for it is then `made from (copy in ...)`, no row a run gives again (given_again), so --check exits 1,
not 3, naming it as a decision --apply carries out; that file joins the licensed files, so the rows that follow from it
move too, as when a change licenses a file (Drift from another fuzz target, above), and `--record --apply` carries
them out.  Where a run refuses to write that decision (the refusals above), the run exits 1 and --check cannot decide
(2); and a record, a copy or a source of another unit, or a folder on the way to them, that is there and cannot be read
is refused (4), where a folder that is no unit, a record or a row reached through a symbolic link or too long for the
system, and a row that can name no file refuse nothing.

A better match is not a wrong line.  The score finds the file that shares the most with a file, not the file it came
from: a tie across many copies shows a family of copies, any of which holds the file's text, and a nearer copy that
scores higher than a true ancestor -- a later copy of that ancestor, or one that holds more of the file's other text
-- does not show that the ancestor is wrong.  So a named origin is kept over a copy that scores higher, and nothing
here fails a row because another file matches it better.

Refreshing the record.  A run gives a row only for the files it decides, so OUT alone is not the record: the record
also holds a row for each file this generator once decided and no run decides now -- what --apply wrote (the file
carries Anthropic's lines now, or the MIT tag), and what some other change gave licence lines since a refresh (a
copyright line or an SPDX tag in its first 10 lines: carries_licence_lines), whose row --record stamps: it keeps its
numbers and takes the decision `carries licence lines since (was: ...)`.  A file this generator once decided that no run
decides now and that carries no licence lines (one that took a comment of a program's instruction words, say, or a
`Modified by` comment below another comment in its first 10 lines, which leaves it neither headerless nor of
`Modified by` lines alone) gets no stamped row: a bare file has no licence lines to lose, so the record needs no such
row to see a loss later, and a later run that decides the file gives its row again.  So --record drops the row of a
decision a run gives again for such a file, instead of stamping it, and keeps an applied row of it, which records what
this repository did to the file.  A stamped row of such a file says what is not so, and --record refuses it, as --check
exits 1 for it: either the file lost the licence lines its stamped row records and was left in a shape no run decides,
and takes them back, or the stamp was never true (an earlier --record stamped a file that took none), and the row is
taken out of the record by hand.  The record holds no row for a file this generator has never decided, which is most of
a unit's files, except a row that a person writes by hand as `carries licence lines since (was: no row)` for a file they
gave Anthropic's lines: no run decides that file, so --record keeps the row and --check compares none of it.
`--record RECORD` writes the record: this run's rows, and those rows of the files this run gives no row for, all in path
order.  It is how to bring a record up to date after a change to the tree -- editing a row by hand instead is what
--check catches, among the rows it compares.  Without --apply it writes no .v file.  Keeping those rows is what lets
--record see a licence line that goes missing later: without them the record would forget that it ever decided the file.
So --record exits, naming the file, when a run decides a file the record accounts for that way and left-bare.tsv does
not declare (the file has lost the licence lines its row records, or that row was written for a bare file); when
left-bare.tsv declares a file whose row says --apply wrote it (undoing that decision is a person's to do, by hand, in
the record's diff); when a run gives a row of a decision --apply carries out (`made from ...`, the MIT tag, the tag
pass), either without --apply (a row no run gives again, which --check would report on every run) or for a file the
record keeps a row for (an applied row or a stamped row, this refresh's included), since a refresh never replaces a kept
row with the row of a decision --apply carries out; and when the record keeps a stamped row of a file of the unit that
carries no licence lines and that no run decides (the row says what is not so: either the file lost the licence lines it
records, and is given them back, or the stamp was never true, and the row is taken out by hand; --record does not drop
it, so that a loss of licence lines that leaves a file in such a shape is not forgotten).  A row of left-bare.tsv
retires a stamped row, not an applied one: the run's `left bare` row then takes the stamped row's place.  The comment
above the refusals in decide() says what to do for each.  `--record --apply` does both in one run: it writes the .v
files it decides (`made from`, the MIT tag and the tag pass) and the record, which keeps every row --record keeps and
takes this run's rows, those of the files it wrote included; with --apply the third refusal counts only a file the
record keeps a row for.

What neither can see.  --check compares the rows that regenerable() names (each row a run gives again, and each row of
fewer than 7 columns) and no others, so a row of another decision -- what --apply wrote, and the stamped rows -- can be
changed or taken out by hand and --check still passes, unless the change leaves a stamped row of a file of the unit that
no run decides and that carries no licence lines, which --check reads (exit 1: Refreshing the record).  Those rows are
also what --record's refusal reads, so that is its reach too.  And a file that already carried Anthropic's lines when
the record was written has no row at all, so nothing in the record says it ever had them: --check reports a strip of
such a file, since the run gives a row the record lacks.  When the run finds the file written here and the file keeps no
licence tag, that row is one a run gives again, so the exit is 3 ("Exit codes"), and a refresh after that takes the row.
When the run finds the file written here and the file keeps Anthropic's tag, the row's decision ends `(Apache-2.0 OR MIT
tag becomes MIT)`, and when the run finds the file made from a source, the decision is `made from ...`, with the tag or
without it: neither is a row a run gives again, so the exit is 1.  Closing either reach needs something this generator
does not have -- the record compared against the record of the commit before it, or a row for every .v file of the unit
and its licence state.  Both reaches are keyed on a path, so a file moved to a path the record holds no row for is
outside them as well: a file --apply stamped, renamed, stripped and declared is a strip this generator does not report,
and its old row stays in the record as the row of a file no longer in the unit.  Only a reader of the record's own diff
sees that pair.

Files left bare on purpose.  The rule reads what two files share today, and two files of ours can share a block
with one of Anthropic's without coming from it (#1818: 54 files whose made-from line named a reac-repacer file over
six lines in common each equal, line for line, a bare file of the same name in another unit).  A lane that has
established a file's content is ours writes the file in the unit's evidence/licence/left-bare.tsv, one row of
`path<TAB>reason` for each, and the file carries no licence lines: its decision is `left bare`, or `left bare
(overrules made from ...)` when the run, against the files it licenses, would find it made from a source (by its
history row, its named origin or the rule), its row carries the reason as its line, --apply writes nothing to it,
and it is no source for another file either (a file made from it is ours as well, so no licence lines pass through
it; a file that names it as its origin takes its decision and its reason).  Each such row is a decision a reader can
see and weigh -- which file, and why -- where a file that is simply missing its lines cannot be told from one someone
stripped by mistake.  A row that is not one path and one reason, names a file that is not a file of the unit, names
a file that carries licence lines, gives no reason, names a path another row of the file names, or holds a byte that
is not UTF-8, is a mistake and declares nothing -- and a path named twice declares nothing whichever of its rows is
the mistake, unless the mistake is a byte that is not UTF-8, which leaves no path to read.  The run says so on
stderr and goes on.  A run leaves out no file: a file left bare is a row of OUT like any other, and a run on a tree
whose declaration was deleted, absent or a mistake decides that file by the rule alone, so its row is not the
record's and --check reports the difference (exit 1, or 3 when that difference is drift: "Exit codes").
Nothing here exits the run, because a run that refuses is a check that cannot decide (2), which a workflow may pass
over: that file, deleted or mistaken, would otherwise be a way to turn the check off.

The limit of the record.  After a file loses Anthropic's copyright line, the record reports the change only when
the file is left with (a) nothing licence-like in its first 10 lines; (b) only `Modified by` comments from line 1,
each closing on its own line (a `Modified by` comment over more than one line leaves the file undecided, as it left
100 of 2,027 such files of libreac/fuzz_scene, measured in OSSV-348's comment 5d882363, and so unreported unless the
file is of (e), which a run decides, or of (f), whose stamped row --check reads); (c) Anthropic's tag without its
copyright line; (d) a header that oft lint refuses; (e) no copyright line, SPDX tag or comment of a program's
instruction words in its first 10 lines and a path of another fuzz target named in its opening comments (Named origins
in another fuzz target); or (f) no copyright line and no SPDX tag in its first 10 lines, whatever else is there, when
the record holds a stamped row of the file: either a run decides the file, and --check reports the row it gives, or no
run decides it, and --check reads that stamped row (Refreshing the record).  It reports no other change.  For example, a
file whose Anthropic lines are replaced by our MIT tag is not reported, and that is what --apply writes for a tagged
file that it decides written here (#2279: none of 2,027 such changes on libreac/fuzz_scene is reported).  The strip
check of the lint job of .github/workflows/pr.yml (its rules: the comment on that step there) fails, in a unit
with a licence record, a change that takes Anthropic's copyright line off a proof file it pairs with that file at the
base, and no left-bare.tsv row declares a file that carries our MIT tag (left_bare() takes only a file with no licence
lines).  So that change fails the merge checks when one change makes it; a file that one change deletes and a later
change adds back with our MIT tag, or a stripped file the check pairs with no base, is still seen only by a reader of
the diffs.  The record itself still reports only (a) to (f).

--check checks the record, evidence/licence/made-from.tsv (or RECORD), against this generator's output on the tree
as it is, writing no file of the tree (its two runs write their rows in a directory of their own, and it takes them
away).  It runs the unit file twice, each run in a process of its own, with --history TSV when given, or else the
unit's HISTORY file (the record's own; history.tsv is history.py's output, whose paths are under lib/ and not under
proofs/), or else no --history, and compares the record's rows that regenerable() names (each row a run on today's tree
gives again, and each row of fewer than 7 columns), in the record's order, with the rows the runs give, in their order,
and reads each stamped row of a file of the unit that carries no licence lines (Refreshing the record).  Without --top
it checks the checkout the unit file is in.  It takes no --apply, --record or --record-first-added.  Its two runs run
at once, each with MADE_FROM_CHECK_RUN=1 in its environment, so that each measures in half the CPUs (generate,
processes).  Before the runs it reads each of its inputs whole, with the reader a run reads it with, and loads oft
lint's lexer as a run loads it (read_inputs): an input that is missing or cannot be read, or a lexer that does not load
(an error or an exit while it loads, or no callable tokens), is refused with exit 4, naming the file, and so is a proofs
folder none of whose .v files carries Anthropic's copyright line (the checkout does not hold the unit's proofs, or every
file lost that line).  The refusal names the input as what to fix, where a run left to fail on it would stop on an
uncaught exception (a lexer that exits while it loads aside), which --check reports as a defect of this generator (5).
A run reads its own inputs first in the same way, and refuses in the same way.

Exit codes.  0: a run wrote OUT (and with --apply the files), or --check found the record matches, or --unit-file found
the file is data only.  1: a run refused (the refusals above, a failed git log); or --check found that the record names
a path twice, or that it holds a stamped row of a file of the unit that carries no licence lines and that a run gives no
row for (Refreshing the record), printing each such path, or that the record differs and the difference is not drift
(3), printing each row that differs (`-` the record has it there, `+` the generator gives it there; a row under both is
in the record at another place, as a row added by hand at the end is), or, before any run, that a file of the unit's
build record cannot be read (it names the file), and --check exits 1 for nothing else.  2: --check
cannot decide, for a cause outside this generator's code: a run cannot start or its OUT cannot be read (an OSError), a
run is killed by a signal (the memory guard's SIGKILL, say), or a run exits non-zero otherwise (a refusal of its own:
1 or 4); and every refusal of argparse.  3: --check, when the record names no path twice, holds no stamped row that
1 names, and differs only in drift: every row that differs is one a run gives again (given_again() says which: a row of
7 or more columns whose decision is `written here`, `borderline: written here`, `left bare` or `left bare (overrules
...)`), and no such row names a path that the record holds in a row a run does not give again.  It prints the rows that
differ as for 1, then a line that says `made_from.py --record` brings the record up to date.  No other path exits 3.
4: the unit file is refused, or the fixed block cannot load this file, or an input is missing or cannot be read, or the
lexer does not load, before any run or write: the record (the one --check checks, and the RECORD --record refreshes,
since a refresh without it would drop every row --apply wrote), first-added.tsv (unless --record-first-added writes it),
the history TSV (--history, and for --check the unit's HISTORY file when no --history is given), the images' dune file,
the proofs folder (it holds a .v file outside provenance, and each such file is UTF-8), each path ending in .v of
another fuzz target that a file a run decides names and each .v file there (far_paths: no symbolic link at the path or
at a folder of it, no error testing it but that it is not there, and the file UTF-8), each other unit's made-from.tsv
and each copy and copy's source of it that a run reads (copies: projects/ and each projects/<p>/ listed and each name in
them tested, each part of the path to a record, a copy or a source tested, and each of those files that is there UTF-8,
with no error but that a folder or a file is not there; a folder that is no unit, a record or a row reached through a
symbolic link or too long for the system, and a row that can name no file, are none of these: "Copies in other units"),
oft lint's lexer tools/oft/rocq.py (it must be there, be UTF-8 and load: no error or exit while it loads, and a callable
tokens), the record of --copy-sources, when a run or --check is given one (every row of the form copy_sources_of reads),
and the module of --publication-matcher, for --apply (it must load, with no error raised or exit made while it loads,
and define a callable refused): "Removed words"; or --apply's matcher raises an error or makes an exit in refused(), in
a word it gives or in the error's text, or answers with no list of (word, kind) pairs of strings; or --check finds no .v
file of the unit with Anthropic's copyright line.
5 (DEFECT): a defect of this generator's own code: a run or --check stops on a Fault (which no input should reach),
printing FAULT and the fault on stderr with no traceback, or on any other uncaught exception, printing its traceback;
or --check finds that a run exited 5 (printing the run's stderr, which holds the fault or the traceback), that a run
exited 0 and wrote no OUT, that a run's OUT is not UTF-8, or that its two runs on the one tree differ.  --check reads
its runs' exit codes and OUT files, never the text of their stderr, which text of the tree can shape.  The made-from
job of .github/workflows/pr.yml warns on 2, and on 3 for a unit that only a change to its proofs names, and its text
for 1 says the record differs, so a defect of this code is 5, none of those, which the job fails for every unit.
7 (STALE_COUNT): --check, before any run, when the unit's build record (provenance/PROVENANCE.yaml or PROVENANCE.md)
states a count of its Rocq files that the tree does not hold (build_record_counts), printing each with its file, its
line, the count it states and the tree's.  It fails every unit whose record it is, a unit that only a change to its
proofs names too: a change that adds or removes a .v file in such a unit edits the count in the same change.  No other
code is given.
"""
import argparse
import ast
import collections
import difflib
import hashlib
import importlib.machinery
import importlib.util
import multiprocessing
import os
import re
import stat
import subprocess
import sys
import tempfile
import traceback

LEXER = "tools/oft/rocq.py"   # oft lint's Rocq lexer: comments (nested) and string literals, as Rocq lexes them
# the fixed files of the repository outside a unit and outside dev/licence/ that a run reads; the made-from job of
# .github/workflows/pr.yml runs every unit's --check in each run that starts it, whatever the change touches.  A run
# reads too the files of other fuzz targets that a file it decides names (Unit.far), and each other unit's
# made-from.tsv with the copies and their sources that its rows decided by score name (Unit.copies), none of which is
# in READS (the module docstring, "Drift from another fuzz target" and "Copies in other units")
READS = (LEXER,)
# --copy-sources and --publication-matcher (the module docstring, "Removed words"): neither file is in READS, since the
# caller names each, and a release's tree holds neither.
COPY_SOURCES_HEADER = "row\tpr\tcopy\tsource_path\tsource_commit\tsource_sha256\tkept\tkind\tword"
WORD_KINDS = (("commit", "internal commit ids"), ("agent", "agent ids"), ("path", "internal paths"),
              ("branch", "branch names"), ("name", "internal names"))
COMMENT_KIND = "comment"
LISTING_KIND = "listing"
SEPARATORS = " \t,;:"
PREPOSITIONS = ("at", "by", "from", "in", "of", "on", "onto", "via", "commit")
PREPOSITION_TAILS = tuple(
    re.compile(r"[ \t\n]+(?:(?:%s)[ \t\n]+){%d}\Z" % ("|".join(PREPOSITIONS), n)) for n in (1, 2))
FULL_ID = re.compile(r"[0-9a-f]{40}")
PRINTED_ID = re.compile(r"(?<![A-Za-z0-9_])[0-9A-Fa-f]{7,40}(?![A-Za-z0-9_])")
SCRUB_LINE = ("(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or "
              "removed. *)")
MATCHER_REFUSED = "refused"
WHO, WHEN = "Theorem Labs", "2026-11"
SHARE, BORDER = 0.5, 0.25   # held_distinctive over the number of the file's own hashes that are not base (share)
K = 5                       # the tokens of each run of tokens in a row that is hashed (kgram_hash)
W = 16                      # the hashes in a row of each window, of which the smallest is kept (fingerprints)
CUTOFF = 50                 # a hash that more than this many of the unit's .v files hold is base (Unit.base)
# HELD_F, MIN_F and RUN_F are the 30, 5 and 6 long lines of the earlier rule (before OSSV-552) times 1.574: the distinct
# hashes of the files of curl/fuzz_bufq, curl/fuzz_fnmatch and libreac/fuzz_scene for each such line (OSSV-552's
# calibration, at CUTOFF 50, which no other cutoff of 10, 25, 100 or none bettered on the files whose origin is known)
HELD_F = 47                 # hashes of a file, not base, that a source holds: a block, whatever the file's size
MIN_F = 8                   # the fewest hashes of a file, not base, that its best source holds
RUN_F = 9                   # distinct hashes of a file's fingerprints, not base, held in a row by a source: a run
IMPORTS = ("From ", "Require ", "Import ", "Export ")
HEADER_LINES = 10
ANTHROPIC = re.compile(r"Copyright \d{4} Anthropic PBC")
LICENCE = re.compile(r"\(\* (?:Copyright \d{4} |SPDX-License-Identifier:|Modified by )")
PROGRAM = re.compile(r"^\(\* (?:Machine-generated data computed|This file states or restates instruction words)", re.M)
MODULE = re.compile(r"(?:OssFuzzTheorems|OSSVerify)\.(?:Proofs\.\w+\.\w+\.lib(?:\.\w+)*|\w+\.\w+\.images)")
IDENT = re.compile(r"(?<![\w'])[^\W\d][\w']*")
ADDRESS = re.compile(r"\b0x[0-9a-fA-F]+\b")
DECIMAL = re.compile(r"\b\d+\b")
TOKEN = re.compile(r"\(\*|\*\)|\"")
# the tokens of a masked line of code: a mask's character, an identifier, a run of digits, or a run of other
# characters that are not blank
CODE_TOKEN = re.compile(r"[\x01-\x04]|[^\W\d][\w']*|\d+|[^\w\s\x01-\x04]+")
IMAGE_TARGET = re.compile(r"\(targets ([^)]*)\)")
KIND_NAMES = ("module paths", "module names", "addresses", "numbers")
TWIN_SUFFIXES = ("_cf", "_cfw", "_cfwi", "_mf")


def header_of(text):
    """The first HEADER_LINES lines of a text, where oft lint reads the copyright and the tag."""
    return "\n".join(text.split("\n", HEADER_LINES)[:HEADER_LINES])


def licence_lines(text):
    """The leading comment lines of the file's first HEADER_LINES that are a copyright, an SPDX tag or a Modified by
    line, and the rest of the file."""
    # what this reading leaves the record unable to report: the module docstring, "The limit of the record"
    lines = text.split("\n", HEADER_LINES)   # the first HEADER_LINES lines, then the rest of the text as one item
    j = 0
    # a licence line is one whole comment on its line: a comment that goes on below its first line is the file's text
    while j < min(len(lines), HEADER_LINES) and LICENCE.match(lines[j]) and lines[j].rstrip().endswith("*)"):
        j += 1
    return lines[:j], "\n".join(lines[j:])


ROCQ = None   # oft lint's lexer, the module LEXER, once load_lexer has loaded it


def load_lexer(top):
    """Load oft lint's own lexer from the checkout at top as ROCQ, so that what this generator calls a closed comment
    is what lint calls one: a second rule of its own could pass a file that lint and Rocq refuse.  It raises what
    loading the module raises (a syntax error, or an error or an exit while it runs), and ImportError when the module
    has no callable tokens, which comment_end and unclosed call; ROCQ is set only when the load succeeds, so a failed
    load leaves the lexer loaded before it."""
    global ROCQ
    spec = importlib.util.spec_from_file_location("oft_rocq", os.path.join(top, LEXER))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    if not callable(getattr(module, "tokens", None)):
        raise ImportError("it has no callable tokens, which comment_end and unclosed call")
    ROCQ = module


def comment_end(text):
    """The offset just after the comment that opens at offset 0 of text closes, by lint's lexer; None if it never
    closes."""
    depth, at = 0, 0
    for kind, piece, _inside in ROCQ.tokens(text):
        at += len(piece)
        if kind == "open":
            depth += 1
        elif kind == "close":
            depth -= 1
            if depth == 0:
                return at
    return None


def whole_comment(rest):
    """The offset just after the comment that opens rest closes, with the whole comments that follow it on its last
    line; None when it never closes, or when code follows it on that line (then it is no licence comment)."""
    end = comment_end(rest)
    # more whole comments on the comment's last line, as `(* Copyright ... *) (* SPDX-... *)`, go with it
    while end is not None and rest[end:].lstrip(" \t").startswith("(*"):
        more = len(rest[end:]) - len(rest[end:].lstrip(" \t"))
        tail = comment_end(rest[end + more:])
        end = None if tail is None else end + more + tail
    if end is None:
        return None
    stop = rest.find("\n", end)
    return None if rest[end:len(rest) if stop < 0 else stop].strip() else end


def licence_comments(text):
    """A file's licence lines as they are copied: the leading comments of its first HEADER_LINES lines that are a
    copyright, an SPDX tag or a Modified by line, each WHOLE however many lines it goes on over (one item per comment,
    its lines joined by newlines), each closing at the end of a line; and the rest of the file.  licence_lines, which
    decides which files this generator reads, takes only comments of one line, and copying only those dropped a
    source's `Modified by` comment of several lines and every licence line after it."""
    lines, out, j = text.split("\n"), [], 0
    while j < min(len(lines), HEADER_LINES) and LICENCE.match(lines[j]):
        rest = "\n".join(lines[j:])
        end = whole_comment(rest)
        if end is None:
            break
        k = j + rest.count("\n", 0, end)
        out.append("\n".join(lines[j:k + 1]))
        j = k + 1
    return out, "\n".join(lines[j:])


def opening_comments(text):
    """(j, k, comment) for each comment among the comments that open text, each whole (whole_comment: with the whole
    comments that follow it on its last line), in order, with no bound of HEADER_LINES: j and k its first and last
    line, from 0, and comment its text.  They end at the file's first line of code, at a comment that never closes, or
    at a comment with code after it on its last line."""
    lines, j = text.split("\n"), 0
    while j < len(lines):
        if not lines[j].strip():
            j += 1
            continue
        if not lines[j].lstrip().startswith("(*"):
            break   # the file's code: its opening comments end here
        rest = "\n".join(lines[j:])
        end = whole_comment(rest)
        if end is None:
            break
        k = j + rest.count("\n", 0, end)
        yield j, k, rest[:end]
        j = k + 1


def source_licence(text):
    """The licence lines an Anthropic-licensed source gives a file made from it: every licence comment (a copyright, an
    SPDX tag or a Modified by line) among the comments that open it (opening_comments), each whole, in their order,
    with no bound of HEADER_LINES: they end at its first line of code, at a comment that never closes, or at a comment
    with code after it on its last line.  The 10-line rule is for the copyright and the tag of the file as written
    (decide), so the source's `Modified by` lines below its line 10, as this generator's own writes leave a file, are
    taken too.  A comment of another kind among them, such as a note of the branch the file was carried from, is not
    a licence line and is passed over, not copied; licence_comments, which stops at it, would leave the copy without
    the source's copyright and tag when they stand below such a note."""
    lines = text.split("\n")
    return ["\n".join(lines[j:k + 1]) for j, k, _comment in opening_comments(text) if LICENCE.match(lines[j])]


# The three forms of a line that names a file's origin in its unit (origins_named): the two notes derive_y.py writes
# into a copy, and the first words of a comment that a relocation wrote; and the two forms of a line that names a file
# of another fuzz target (far_named): that relocation comment, and `copied from <path>`.  Words may be split by any
# blanks, newlines included.  The first note may leave out the generator's name: `derived from <path> of this
# library: ...` names its origin as `... of this library by derive_y.py` does.
DERIVED = re.compile(r"\bderived\s+from\s+(\S+)\s+of\s+this\s+library(?:\s+by\s+derive_y\.py|(?=:))")
COPIED = re.compile(r"\bcopied\s+from\s+(proofs/\S+)")
COPIED_FAR = re.compile(r"\bcopied\s+from\s+((?:proofs|projects)/\S+)")
BY_DERIVE_Y = re.compile(r"\bby\s+derive_y\.py")
RELOCATED = re.compile(r"\(\*\s*Relocated\s+from\s+(\S+)")
# The two forms that hold back the `made from` line (far_sentence) of a file whose origin is in another fuzz target: a
# `Modified by` comment of the file's own that names that origin after `copied from` (COPIED_FAR), or after
# `Relocated from` anywhere in the comment (a comment that starts with it, RELOCATED's, is no `Modified by` comment)
RELOCATED_FAR = re.compile(r"\bRelocated\s+from\s+((?:proofs|projects)/\S+)")
# After a path of the unit: ` at <commit>` or ` (at <commit>)`, the path at a commit, not in this tree.
AT_COMMIT = re.compile(r"\s+(?:at\s+[0-9a-fA-F]{7,40}(?!\w)|\(at\s+[0-9a-fA-F]{7,40}\))")
NO_PLACE = ("lib", "lib-lean")   # proofs/lib/ and proofs/lib-lean/: no fuzz target's (tools/oft/layout.py NO_PLACE)
# A copyright line or an SPDX tag, of any holder or licence: a file carries licence lines when its first HEADER_LINES
# lines hold one (carries_licence_lines), and a file that names a path of another fuzz target is decided only when they
# hold neither (names_another)
COPYRIGHT_OR_TAG = re.compile(r"\(\* (?:Copyright \d{4} |SPDX-License-Identifier:)")
# The most bytes that a part of a path can hold (NAME_MAX) on the file systems a checkout is on: 255 on ext4, XFS,
# Btrfs, tmpfs and overlayfs.  A path of another fuzz target with a longer part names no file there, as one with a NUL
# names none (far_path), and so does such a path of a row of another unit's record (copies: unholdable).  A fixed
# number, not os.pathconf(top, "PC_NAME_MAX"): far_path reads a path without a checkout, and whether a file is decided
# hangs on what it gives (names_another), so a number read from the checkout's file system would let one file be decided
# on one checkout and not on another.  A file system that holds fewer bytes gives ENAMETOOLONG for a shorter part: an
# error of the system when far_file tests the path (exit 4)
NAME_MAX = 255
# The most bytes that a path given to the system can hold, its closing NUL among them: PATH_MAX of Linux, a limit of
# the kernel and not of a file system.  A path of another fuzz target whose whole path in the checkout, from the top
# resolved once with os.path.realpath (command_line), holds as many or more names no file there, since no file there can
# be tested or read by it (far_file), and so does such a path of a row of another unit's record, of that record, or of a
# folder on the way to it (copies: too_long, read_plain).  It is read in far_file, which has the checkout's top, and not
# in far_path, so that whether a file is decided does not hang on the checkout.  A fixed number, as NAME_MAX: a system
# that holds fewer bytes gives ENAMETOOLONG for a shorter path, an error of the system when far_file tests it (exit 4)
PATH_MAX = 4096


def unholdable(parts):
    """Whether no file can be at a path of these parts, whatever a folder holds, read from its text alone, before any
    system call: a part holds a NUL, which os.lstat and open refuse with a ValueError (exit 5, a defect), or more than
    NAME_MAX bytes as UTF-8, which the system refuses with ENAMETOOLONG only once the folder above it is there (exit 4,
    where a run exits 0 before).  far_path reads a path of another fuzz target so, and copies a path of a row of another
    unit's record."""
    return any("\0" in x or len(x.encode("utf-8")) > NAME_MAX for x in parts)


def too_long(top, path):
    """Whether path, from the top of the checkout at top, holds PATH_MAX bytes or more joined to top.  top is the top as
    command_line resolves it, once, with os.path.realpath, for a run (on "." or on any --top) and for --check alike (and
    each run of --check resolves it again to the same string): a path from the root of the file system with no symbolic
    link in it and no `.` or `..` part, so that this string is the one a run gives the system for path, and a run from
    the top through a symbolic link and --check of the unit file through that link measure path alike, from the folder
    the link leads to.  No file there can be tested or read by it, and os.lstat of it gives ENAMETOOLONG only once each
    of its folders is there, so this is read from its length, before any test: far_file reads a path of another fuzz
    target so, and copies a path of a row of another unit's record, the path to that record and each folder on the way
    to it (read_plain)."""
    return len(os.fsencode(os.path.join(top, path))) >= PATH_MAX


def new_layout(path):
    """A path from the top of the repository as tools/oft/layout.py canonical gives it, for a path under proofs/:
    proofs/<p>/<h>/<rest> of the layout before projects/ is projects/<p>/<h>/proofs/<rest>, and any other path is
    itself (proofs/lib/ and proofs/lib-lean/ among them, which the new layout gives no place).  This file does not
    load layout.py: READS would then have to name it."""
    parts = path.split("/")
    if parts[0] == "proofs" and len(parts) > 3 and parts[1] not in NO_PLACE:
        return "projects/%s/%s/proofs/%s" % (parts[1], parts[2], "/".join(parts[3:]))
    return path


def origin_path(path, unit):
    """The path under the proofs/ of unit (<p>, <h>) that a path of a provenance line names, each `.`, `,`, `;`, `:`
    and `)` at its end not part of it: a path under the unit's proofs/, or a path from the top of the repository in
    either layout (new_layout); None for a path of another unit (far_path reads those) or of no unit.  The path given
    ends at its first blank or at the `*)` that closes its comment, and a path with ` at <commit>` or ` (at <commit>)`
    after it names no origin (origins_named)."""
    path = new_layout(path.rstrip(".,;:)"))
    prefix = "projects/%s/%s/proofs/" % unit
    if path.startswith(prefix):
        return path[len(prefix):]
    return None if path.startswith(("projects/", "proofs/")) else path


class Far(str):
    """The key of a .v file of another fuzz target (far_path, Unit.far): its path proofs/<p>/<h>/<rest>, which is its
    text, so that a row's source column and every message print it as it is.  A unit whose proofs/ holds a folder
    proofs/<p>/<h>/ has a file of its own at that same path (Unit.files), and a str is equal to each str of its text,
    as a key of a dict or a set too, so the kind of a key is its type: a Far is the file of the other fuzz target, any
    other path a file of the unit.  Each table holds one kind (Unit.files and Unit.far, licensed_in_order's lic and
    far), and each place that can meet both kinds reads the type before it uses a table (Unit.slot and Unit.text,
    named_origins, licensed_in_order's far table, its waiters loop, licensed, join and by_history), so that no path of
    another fuzz target is read as a path of the unit, nor a path of the unit as one of another fuzz target."""
    __slots__ = ()


def far_path(path, unit):
    """The path proofs/<p>/<h>/<rest> that a path of a provenance line names in the proofs/ folder of a fuzz target
    <p>/<h> other than unit, in either layout (new_layout), each `.`, `,`, `;`, `:` and `)` at its end not part of it:
    the spelling of a row's source column, as of every path of a `Modified by` line (sentence), as a Far.  None for a
    path of the unit, of no fuzz target, under the other fuzz target's provenance/, or with an empty, `.` or `..` part,
    which could name a file outside that folder; and None for a path at which no file can be, whatever that folder
    holds (unholdable: a part with a NUL, or of more than NAME_MAX bytes as UTF-8), read from the path alone, before any
    test of the checkout, so that a file that came to that folder would change the exit of no run that reads no file
    there.  These paths are kept apart from the unit's own (origin_path) by their type, Far, so that no path of another
    fuzz target is read as a path of the unit."""
    parts = new_layout(path.rstrip(".,;:)")).split("/")
    if (len(parts) < 5 or parts[0] != "projects" or parts[3] != "proofs" or (parts[1], parts[2]) == tuple(unit)
            or parts[4] == "provenance" or any(x in ("", ".", "..") for x in parts) or unholdable(parts)):
        return None
    return Far("proofs/%s/%s/%s" % (parts[1], parts[2], "/".join(parts[4:])))


def own_comments(text):
    """The text of each top-level comment among the comments that open text (opening_comments, every one and not only
    licence comments, each of a line's whole comments on its own), less its close `*)`, so that the close ends a path
    as the end of the text does, and with each comment inside it read as one blank: a line inside another comment
    names nothing."""
    out = []
    for _j, _k, comment in opening_comments(text):
        depth, own = 0, []
        for kind, piece, _inside in ROCQ.tokens(comment):
            if kind == "open":
                depth += 1
                if depth == 1:
                    own = [piece]
                elif depth == 2:
                    own.append(" ")   # a comment inside it: one blank, so the words around it stay apart
            elif kind == "close":
                depth -= 1
                if not depth:
                    out.append("".join(own))
            elif depth == 1:
                own.append(piece)
    return out


def paths_named(text, unit):
    """(origins_named, far_named) of a file's text: the paths it names in its opening comments (own_comments, however
    far down they go), under the proofs/ of unit and in the proofs/ folder of another fuzz target, each list in the
    order of the comments.  Of the unit: `derived from <path> of this library by derive_y.py`, or with `:` right
    after `library` in place of ` by derive_y.py`; `copied from
    proofs/<p>/<h>/<path>` with `by derive_y.py` later in the same comment; and a comment whose text, after `(*` and
    blanks, starts with `Relocated from <path>` (a `Relocated from` later in a comment, and a `relocated from`, name
    nothing); a path with ` at <commit>` or ` (at <commit>)` after it (7 to 40 hex digits) is one at another commit
    and names nothing, nor does a path of another unit or of no unit (origin_path).  Of another fuzz target (far_path):
    that `Relocated from <path>` comment, and a comment that holds `copied from <path>` anywhere, with `by derive_y.py`
    or without, the path in either layout; what follows the path, ` at <commit>`, ` (at <commit>)` or ` at commit
    <commit>`, does not stop it from naming the file there.  The path ends at its first blank or at the `*)` that
    closes its comment (own_comments)."""
    own, far = [], []
    if "derive_y.py" not in text and "derived" not in text and "Relocated" not in text and "copied" not in text:
        return own, far   # none of the forms can stand in it
    for comment in own_comments(text):
        relocated = RELOCATED.match(comment)
        found = list(DERIVED.finditer(comment))
        found += [m for m in COPIED.finditer(comment) if BY_DERIVE_Y.search(comment, m.end())]
        if relocated:
            found.append(relocated)
        for m in found:
            path = None if AT_COMMIT.match(comment, m.end(1)) else origin_path(m.group(1), unit)
            if path is not None:
                own.append(path)
        for m in list(COPIED_FAR.finditer(comment)) + ([relocated] if relocated else []):
            path = far_path(m.group(1), unit)
            if path is not None:
                far.append(path)
    return own, far


def origins_named(text, unit):
    """The paths under the proofs/ of unit that a file's text names as its origin (paths_named)."""
    return paths_named(text, unit)[0]


def far_named(text, unit):
    """The paths proofs/<p>/<h>/<rest> of other fuzz targets that a file's text names (paths_named), each a Far,
    whether or not a file is there."""
    return paths_named(text, unit)[1]


def named_origins(u, files):
    """({file: its named origin}, {file on a cycle of named origins: the files of its cycle, in path order}) for the
    files a run decides (files, in any order; the result does not depend on it).  A file's origins are the paths
    origins_named gives that are .v files of the unit outside provenance/ (u.files) and not the file itself, and the
    paths far_named gives that are .v files of another fuzz target that are there (u.far, each a Far); a file that names
    two different such files names none, whatever their licence lines, and the run says so on stderr.  A path of the
    unit and a Far spelled alike are two files (Far), so a file that names both names none.  An origin of the unit that
    carries no Anthropic copyright line before the run (u.anthropic) and is no file the run decides names none either
    (the MIT tag, a comment of a program's instruction words, a first comment over several lines), and an origin of
    another fuzz target is one only when its first HEADER_LINES lines hold Anthropic's copyright line: else the rule
    decides the file.
    A cycle of named origins among the files the run decides keeps its origins: the first of its files that the run
    licenses cannot take its origin, so each file of it that still waits for its origin may stop waiting when the run
    stalls (licensed_in_order, step 4), and a file that leads into the cycle waits for its own as any other file does.
    An origin of another fuzz target ends a chain of named origins: it is no file the run decides.
    The run says so on stderr, one line for each cycle, its files in path order, the cycles in the order of their
    first paths."""
    decided, named = set(files), {}
    for p in files:
        mine, theirs = paths_named(u.files[p], u.unit)
        # the two kinds in one list and never in one set, where a path of the unit and a Far spelled alike would be one:
        # in path order, a path of the unit before a Far of the same spelling
        found = sorted([o for o in set(mine) if o in u.files and o != p] + [o for o in set(theirs) if o in u.far],
                       key=lambda o: (o, isinstance(o, Far)))
        if len(found) > 1:
            print("made_from.py: %s names %d origins, %s: it names none" % (p, len(found), words(found)),
                  file=sys.stderr)
        elif found and (ANTHROPIC.search(header_of(u.far[found[0]])) if isinstance(found[0], Far)
                        else found[0] in u.anthropic or found[0] in decided):
            named[p] = found[0]
    # a chain of named origins runs through files of the unit alone: an origin of another fuzz target ends it
    chain = {p: o for p, o in named.items() if not isinstance(o, Far)}
    cycles, seen = [], set()
    for p in files:
        trail, at, x = [], {}, p
        while x in chain and x not in seen and x not in at:
            at[x] = len(trail)
            trail.append(x)
            x = chain[x]
        if x in at:
            cycles.append(sorted(trail[at[x]:]))
        seen.update(trail)
    cycle = {}
    for c in sorted(cycles):
        print("made_from.py: a cycle of named origins, %s: each of them may stop waiting for its origin when the run "
              "stalls" % words(c), file=sys.stderr)
        cycle.update((p, tuple(c)) for p in c)
    return dict(sorted(named.items())), cycle


def unclosed(text):
    """What lint's lexer finds open at the end of text: "comment", "string literal", or None when all close."""
    depth = 0
    for kind, piece, _inside in ROCQ.tokens(text):
        if kind == "open":
            depth += 1
        elif kind == "close":
            depth -= 1
        elif kind == "string" and piece.count('"') % 2:   # "" inside a literal is a quote: a closed one has an even count
            return "string literal"
    return "comment" if depth else None


def lines_of(items):
    """The line each item of a list of licence comments starts on, from 0."""
    out, n = [], 0
    for x in items:
        out.append(n)
        n += x.count("\n") + 1
    return out


APACHE_TAG = "(* SPDX-License-Identifier: Apache-2.0 OR MIT *)"
BUNDLE_TAG = "(* SPDX-License-Identifier: Apache-2.0 *)"   # the earlier bundle's form of Anthropic's tag
MIT_TAG = "(* SPDX-License-Identifier: MIT *)"


def headerless(text):
    head = header_of(text)
    return not ANTHROPIC.search(head) and not LICENCE.search(head) and not PROGRAM.search(head)


def tagged(text):
    """A file whose licence lines are Anthropic's licence tag (either form), and perhaps `Modified by` lines, without
    Anthropic's copyright line: the licence rule of `oft lint` refuses it, and this generator decides it as it decides
    a headerless file.  Its own `Modified by` lines stay, after the licence lines it takes."""
    lic = licence_lines(text)[0]
    return (bool(lic) and lic[0] in (APACHE_TAG, BUNDLE_TAG) and all(x.startswith("(* Modified by ") for x in lic[1:])
            and not ANTHROPIC.search(header_of(text)))


def modified_only(text):
    """A file whose licence lines are only `Modified by` lines (no copyright, no tag): lint reads it as MIT, written
    here, and this generator decides it as it decides a headerless file; its `Modified by` lines stay."""
    lic = licence_lines(text)[0]
    return bool(lic) and all(x.startswith("(* Modified by ") for x in lic) and not ANTHROPIC.search(header_of(text))


def names_another(text, unit):
    """A file of unit of the fourth kind a run decides: its opening comments name a path in another fuzz target's
    proofs/ folder (far_named), whether or not a file is there, and its first HEADER_LINES lines hold no copyright line,
    no SPDX tag (carries_licence_lines, Anthropic's copyright line among them) and no comment of a program's instruction
    words (PROGRAM), whatever comment comes first in it: a `Relocated from` comment above its `Modified by` lines, or a
    `Modified by` comment over several lines at line 1, which the other three kinds leave undecided.  Whether a file is
    of it does not hang on another fuzz target."""
    head = header_of(text)
    return (not ANTHROPIC.search(head) and not carries_licence_lines(text) and not PROGRAM.search(head)
            and bool(far_named(text, unit)))


def decides(text, unit):
    """Whether a run decides a file of unit with this text: no licence lines (headerless), Anthropic's tag alone
    (tagged), `Modified by` lines alone (modified_only), or a path named in another fuzz target (names_another)."""
    return headerless(text) or tagged(text) or modified_only(text) or names_another(text, unit)


def own_and_rest(text):
    """What a decided file made from a source keeps (licensed_in_order's join): (its own `Modified by` lines, the rest
    of the file).  Its own lines are its whole leading licence comments (licence_comments), after the tag of a tagged
    file, which the lines it takes replace; then every other whole `Modified by` comment among the comments that open
    it (opening_comments), wherever it stands: below a note, such as a `Relocated from` comment, or below its line 10.
    The rest is the file without its leading licence comments and without those other comments.  So the file as
    written opens with the lines it takes and its own `Modified by` lines, a new `Modified by` line goes under the last
    of them (docs/adding-a-proof.md, requirement 7), and no comment is lost; its other comments, a note among them,
    stay as they are, below."""
    lead, body = licence_comments(text)
    own, lines, below = (lead[1:] if tagged(text) else lead), body.split("\n"), set()
    for j, k, _comment in opening_comments(body):
        if lines[j].startswith("(* Modified by "):
            own.append("\n".join(lines[j:k + 1]))
            below.update(range(j, k + 1))
    return own, "\n".join(x for i, x in enumerate(lines) if i not in below)


def code_lines(body):
    """The lines with a character outside comments (which nest) and not blank."""
    out, depth, in_string = [], 0, False
    for line in body.split("\n"):
        if not depth and not in_string and "(*" not in line and '"' not in line:
            if line.strip():
                out.append(line)
            continue
        code, pos = False, 0
        for m in TOKEN.finditer(line):
            t = m.group()
            if in_string:
                code = True
                in_string = t != '"'
            else:
                if not depth and line[pos:m.start()].strip():
                    code = True
                if t == "(*":
                    depth += 1
                elif t == "*)":
                    depth, code = (depth - 1, code) if depth else (0, True)
                elif not depth:
                    in_string = code = True
            pos = m.end()
        if in_string or (not depth and line[pos:].strip()):
            code = True
        if code:
            out.append(line)
    return out


def masked(line, stems, keep=None):
    if keep != 0:
        line = MODULE.sub("\x01", line)
    if keep != 1:
        line = IDENT.sub(lambda m: "\x02" if m.group() in stems else m.group(), line)
    if keep != 2:
        line = ADDRESS.sub("\x03", line)
    if keep != 3:
        line = DECIMAL.sub("\x04", line)
    return line


def tokens(lines):
    """The tokens of a masked line of code, of each of lines (masked lines of code), in order and across line ends:
    each match of CODE_TOKEN, a mask's character, an identifier, a run of digits, or a run of other characters that
    are not blank."""
    return [t for line in lines for t in CODE_TOKEN.findall(line)]


def kgram_hash(run):
    """The hash of a run of K tokens: blake2b, with a digest of 8 bytes read big-endian, of the tokens joined by
    blanks.  Not Python's hash(), which the hash seed of a process changes."""
    return int.from_bytes(hashlib.blake2b(" ".join(run).encode("utf-8"), digest_size=8).digest(), "big")


def fingerprints(toks):
    """The winnowed fingerprints of the tokens toks (winnowing, Schleimer, Wilkerson and Aiken 2003): of the
    hashes of each run of K tokens in a row (kgram_hash), the smallest of each window of W hashes in a row, of equal
    smallest ones the rightmost; [(position, hash)], one entry for each position kept, in position order.  A text with
    fewer than W hashes keeps its smallest, and one with fewer than K tokens has none.  So two texts that share a run of
    W + K - 1 tokens share a fingerprint, whatever stands around it."""
    hs = [kgram_hash(toks[i:i + K]) for i in range(len(toks) - K + 1)]
    out, window, first = [], collections.deque(), min(W, len(hs)) - 1
    for i, h in enumerate(hs):
        # the window's positions whose hashes are smaller than every hash after them in it, the smallest first: an
        # equal hash later in the window takes the place of an earlier one, so of equal smallest the rightmost is kept
        while window and hs[window[-1]] >= h:
            window.pop()
        window.append(i)
        if window[0] <= i - W:
            window.popleft()
        # the position kept moves only to the right, so a position kept again by the next window is one entry
        if i >= first and (not out or out[-1][0] != window[0]):
            out.append((window[0], hs[window[0]]))
    return out


def measured(text, stems):
    """(lines of code, masked) of a file's text: every line with code after its licence lines (code_lines,
    licence_lines), as it is and with the masks of the unit's module names stems (masked).  Unit.code_all keeps them for
    each file it reads, and measure reads them too, so a file is measured alike in a run and in a worker."""
    raw = code_lines(licence_lines(text)[1])
    return raw, [masked(line, stems) for line in raw]


def decision_code(raw, lines):
    """The masked lines of code that the decision reads, of a file's lines of code raw and their masked lines lines
    (measured): without From/Require/Import/Export lines."""
    return [x for r, x in zip(raw, lines) if not r.strip().startswith(IMPORTS)]


def measure(text, stems):
    """(the number of the masked lines of code that the decision reads, the hash of each of their fingerprints in
    position order) of a file's text, with the unit's module names stems: of decision_code of measured, its length and
    the hashes of its tokens (fingerprints, tokens), what Unit.lines_of_code and Unit._hash_sequence keep for each file.
    A worker of measures computes them from these two values alone, with the functions that Unit.code_all, Unit.code
    and Unit.prints call, so neither depends on the process that computes it."""
    code = decision_code(*measured(text, stems))
    return len(code), tuple(h for _, h in fingerprints(tokens(code)))


# A unit of fewer .v files than this is measured in the run's own process, each file when the run first reads it:
# starting processes costs more than they save on a unit that small (Unit.measure_all)
POOL_FLOOR = 200
# The variable of a run's environment that says the run is one of the two that --check starts at once (generate), which
# share the CPUs: set to 1, it halves the processes the run measures in (processes)
CHECK_RUN = "MADE_FROM_CHECK_RUN"


def cpus():
    """The CPUs a run's pool may take: what `nproc` answers, at most the CPUs this process may run on.  A runner of the
    self-hosted pool gives its pod a CPU quota on a node of many more CPUs: there the affinity set and os.cpu_count()
    count the node's, and the runner image's nproc answers the quota (Dispatch issue OSSV-1029); elsewhere nproc answers
    the affinity set.  Where no nproc runs, or it answers no count, the CPUs this process may run on, or the machine's
    count where the system cannot say."""
    here = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1
    try:
        said = subprocess.run(["nproc"], capture_output=True, timeout=10)
    except (OSError, subprocess.SubprocessError):
        return here
    count = re.fullmatch(rb"([1-9][0-9]*)\n?", said.stdout) if said.returncode == 0 else None
    return min(int(count.group(1)), here) if count else here


def processes():
    """The processes a run measures the unit's files in (Unit.measure_all): one for each CPU nproc counts (cpus), or
    half as many, at least one, in a run whose environment sets CHECK_RUN to 1, as --check sets it for each of the two
    runs it starts at once (generate).  So on a runner of 4 CPUs a run alone measures in 4 processes, and each run of
    a --check in 2."""
    n = cpus()
    return max(1, n // 2) if os.environ.get(CHECK_RUN) == "1" else n


def _measure_share(texts, stems, conn):
    """A worker of measures: send on conn (True, [measure(text, stems) for each of texts]), or, when that raises an
    Exception, (False, (whether it is a Fault, the Fault's message or else the traceback)), and end."""
    try:
        answer = True, [measure(t, stems) for t in texts]
    except Exception as e:   # the run fails on it as it fails on an exception of its own (measures)
        answer = False, (isinstance(e, Fault), str(e) if isinstance(e, Fault) else traceback.format_exc().rstrip("\n"))
    conn.send(answer)
    conn.close()


def measures(texts, stems, workers):
    """[measure(text, stems) for each of texts], in their order, computed in `workers` processes forked from this one:
    worker i measures texts i, i + workers, i + 2 * workers and so on, which it holds from this process at the fork (no
    text is sent to it), and sends back their counts and hashes alone.  The run fails as it fails when it measures a
    file itself: a worker's Fault is raised here as a Fault with its message (exit DEFECT, the message alone: main); any
    other exception of a worker as a RuntimeError whose text ends with the worker's traceback (exit DEFECT, the last
    line of the traceback main prints the exception's own); a worker killed by a signal (the memory guard's SIGKILL,
    say) kills the other workers and then this process with that signal (a run killed by a signal: --check exits 2);
    and a worker that ends with no answer otherwise is a RuntimeError.  So no run decides on the measures of some of
    the files alone."""
    ctx = multiprocessing.get_context("fork")
    # what this process has written and not yet flushed would be written again by each worker as it ends
    sys.stdout.flush()
    sys.stderr.flush()
    out, started, answered = [None] * len(texts), [], False
    try:
        for i in range(workers):
            reader, writer = ctx.Pipe(duplex=False)
            p = ctx.Process(target=_measure_share, args=(texts[i::workers], stems, writer))
            p.start()
            writer.close()   # the worker holds the pipe's one writing end, so its end is the end of the pipe
            started.append((p, reader))
        for i, (p, reader) in enumerate(started):
            try:
                ok, said = reader.recv()
            except EOFError:
                p.join()
                if p.exitcode < 0:
                    for q, _reader in started:
                        q.kill()
                    os.kill(os.getpid(), -p.exitcode)
                raise RuntimeError("worker %d of %d, measuring the unit's files, ended with exit code %d and no answer"
                                   % (i + 1, workers, p.exitcode))
            if not ok:
                fault, text = said
                if fault:
                    raise Fault(text)
                raise RuntimeError("worker %d of %d, measuring the unit's files, raised:\n%s" % (i + 1, workers, text))
            out[i::workers] = said
        answered = True
    finally:
        for p, reader in started:
            if not answered:
                p.kill()
            p.join()
            reader.close()
    return out


def _trim(a, b):
    n, m, lo = len(a), len(b), 0
    while lo < n and lo < m and a[lo] == b[lo]:
        lo += 1
    hi = 0
    while hi < n - lo and hi < m - lo and a[n - 1 - hi] == b[m - 1 - hi]:
        hi += 1
    return lo, hi


def _lcs_bits(a, b):
    """The length of a longest common subsequence of a and b, by the bit-parallel recurrence of Allison and Dix
    (Hyyro's form): bit i of v is 1 while row i of the LCS table has not grown in this column, and each element of b
    updates every row at once through Python's arbitrary-length integers.  The bits go along the longer sequence, so
    the Python loop runs over the shorter one.  Exact: the same number as the edit-distance search it replaced, in
    O(len(a) * len(b) / 64) machine-word operations instead of O((len(a) + len(b)) * D) Python steps.  The cost: a
    line's mask reaches its last place, so the masks of n mostly distinct lines hold about n * n / 128 words, and two
    long files that differ in few lines, which the old search measured in O(n + D * D) steps, take the full
    n * n / 64.  On this repository's largest unit, curl/fuzz_bufq (proof files up to 17,855 lines), a run peaks at
    734 MB against the old 723 MB and ends in 27 s against 213 s."""
    if len(a) < len(b):
        a, b = b, a
    masks = {}
    for i, x in enumerate(a):
        masks[x] = masks.get(x, 0) | (1 << i)
    full = (1 << len(a)) - 1
    v = full
    for y in b:
        m = masks.get(y)
        if m is not None:
            u = v & m
            v = ((v + u) | (v - u)) & full
    return len(a) - v.bit_count()


def lcs_len(a, b):
    lo, hi = _trim(a, b)
    ma, mb = a[lo:len(a) - hi], b[lo:len(b) - hi]
    if not ma or not mb:
        return lo + hi
    return lo + hi + _lcs_bits(ma, mb)


def align(a, b, weight):
    """Index pairs of a longest common subsequence of a and b; among the longest, the one with the largest sum of
    weight(i, j)."""
    n, m = len(a), len(b)
    lcs = lcs_len(a, b)
    lo, hi = -(n - lcs), m - lcs
    big = 5 * (n + 1)
    rows, prev, p0, p1 = [], None, 0, -1
    for i in range(n + 1):
        j0, j1 = max(0, i + lo), min(m, i + hi)
        row = [0] * (j1 - j0 + 1)
        for j in range(j0, j1 + 1):
            if not i and not j:
                continue
            best = prev[j - p0] if i and p0 <= j <= p1 else -1
            if j > j0 and row[j - 1 - j0] > best:
                best = row[j - 1 - j0]
            if i and j and p0 <= j - 1 <= p1 and a[i - 1] == b[j - 1]:
                s = prev[j - 1 - p0] + big + weight(i - 1, j - 1)
                if s > best:
                    best = s
            row[j - j0] = best
        rows.append((j0, row))
        prev, p0, p1 = row, j0, j1
    score = lambda i, j: rows[i][1][j - rows[i][0]] if 0 <= j - rows[i][0] < len(rows[i][1]) else None
    i, j, pairs = n, m, []
    while i or j:
        s = score(i, j)
        d = score(i - 1, j - 1) if i and j and a[i - 1] == b[j - 1] else None
        if d is not None and d + big + weight(i - 1, j - 1) == s:
            pairs.append((i - 1, j - 1))
            i, j = i - 1, j - 1
        elif i and score(i - 1, j) == s:
            i -= 1
        else:
            j -= 1
    pairs.reverse()
    return pairs


def twin_of(p, universe):
    d, stem = p.rsplit("/", 1)[0] if "/" in p else "", p.rsplit("/", 1)[-1][:-2]
    for suffix in TWIN_SUFFIXES:
        f = ("%s/%s.v" % (d, stem[:-len(suffix)])).lstrip("/")
        if stem.endswith(suffix) and len(stem) > len(suffix) and f in universe:
            return f
    return None


def words(xs):
    return xs[0] if len(xs) == 1 else "%s and %s" % (", ".join(xs[:-1]), xs[-1])


def sentence(src, kinds, n, m, k):
    clause = ", with its %s changed" % words(kinds) if kinds else ""
    if not n and not k:
        s = "copied from %s%s" % (src, clause or ", with only its comments or blank lines changed")
    else:
        parts = []
        if n:
            parts.append("its one line of code is new or changed" if m == 1 else
                         "%d of its %d lines of code %s new or changed" % (n, m, "is" if n == 1 else "are"))
        if k:
            parts.append("%d %s of the source %s left out" % (k, "line" if k == 1 else "lines", "is" if k == 1 else "are"))
        s = "made from %s%s; %s" % (src, clause, " and ".join(parts))
    return "(* Modified by %s, %s: %s. *)" % (WHO, WHEN, s)


def far_sentence(u, p, o, own):
    """The one `made from` line that p, a file of the unit u made from its named origin o, a file of another fuzz target
    (a Far: named_origins), takes under o's licence lines (with --copy-sources, as carried gives them) and its own
    `Modified by` lines own (those own_and_rest gives that o's lines do not hold: licensed_in_order's join), or None
    when it takes none.  The line is the one that a file
    the rule finds made from its source takes (sentence, of describe), naming o by its path in its own fuzz target,
    proofs/<p>/<h>/<rest>, which is o's text, and not by a path of the unit.  p takes it when both hold: (a) its lines
    of code differ from o's as describe aligns them, a line of either that is not matched (n or k) or a matched pair
    that differs in a kind (kinds, its module paths among them), so that a whole copy with no change takes none; and
    (b) no `Modified by` comment of own names o after `copied from` or `Relocated from`: the own text of none of them
    (own_comments: not a comment inside it, and a path ended by the `*)` that closes it) holds `copied from <path>`
    (COPIED_FAR, the form paths_named reads) or `Relocated from <path>` (RELOCATED_FAR) where far_path reads the path as
    o, in either layout, with a commit after it or not.  Such a line stands as the file's one line, as derive_y.py's
    line does in a file of the unit.  A path of o after other words (a bare `from <path>`, `made from <path>`, the path
    in words of its own) holds nothing back, and neither does a comment that starts with `Relocated from <path>`, which
    is no `Modified by` comment, and is how p names o, even where it stands on the last line of a `Modified by` comment,
    which own_and_rest then takes with it.  (b) is read first, so that describe aligns no lines for a file that it
    gives no line.  own_comments reads with oft lint's lexer, which a run loads (load_lexer) and a script that calls
    this loads first."""
    if any(far_path(hit.group(1), u.unit) == o for line in own for c in own_comments(line)
           if c.startswith("(* Modified by ") for form in (COPIED_FAR, RELOCATED_FAR) for hit in form.finditer(c)):
        return None
    n, m, k, kinds = u.describe(p, o)
    return sentence(o, kinds, n, m, k) if n or k or kinds else None


class Layout:
    """Where a unit's files are, from the path of its unit file (projects/<p>/<h>/proofs/provenance/evidence/licence/
    made_from.py), and the data the unit file holds.  Every path but top and unit_file is relative to a checkout's
    top."""

    def __init__(self, unit_file, donors, history):
        self.unit_file = os.path.abspath(unit_file)
        parts = self.unit_file.split(os.sep)
        self.unit = (parts[-7], parts[-6])
        # the top of the checkout the unit file is in: it lives seven directories below it
        self.top = os.sep.join(parts[:-8]) or os.sep
        self.root_dir = "projects/%s/%s/proofs" % self.unit
        self.logical = "proofs/%s/%s" % self.unit
        self.images_dune = "projects/%s/%s/images/dune" % self.unit
        licence = self.root_dir + "/provenance/evidence/licence"
        self.record = licence + "/made-from.tsv"
        self.first_added = licence + "/first-added.tsv"
        self.left_bare_tsv = licence + "/left-bare.tsv"
        # the --history the record was made with, which --check reads by default
        self.history = licence + "/" + history if history is not None else None
        self.donors = donors


def unit_paths(top, layout):
    """The path under the unit's proofs of each .v file of the unit outside provenance/, in path order."""
    base = os.path.join(top, layout.root_dir)
    for d, dirs, names in os.walk(base):
        dirs.sort()
        if os.path.relpath(d, base).split(os.sep)[0] == "provenance":
            continue
        for n in sorted(names):
            if n.endswith(".v"):
                yield os.path.relpath(os.path.join(d, n), base)


def unit_texts(top, layout):
    """(path under the unit's proofs, text) of each .v file of the unit outside provenance/ (unit_paths), read whole as
    UTF-8, in path order."""
    base = os.path.join(top, layout.root_dir)
    for p in unit_paths(top, layout):
        yield p, text_of(os.path.join(base, p))


def far_file(top, k):
    """Whether the path k of another fuzz target (a Far: far_path) is a .v file there in the checkout at top: True when
    a regular file is at it; False when it is not there, which is only when the system says so (ENOENT, or ENOTDIR for
    a part of it that is no folder), when what is at it is no regular file (a folder named *.v, say), or when it is too
    long for the system (too_long: PATH_MAX bytes or more, joined to top, the top that command_line resolves once with
    os.path.realpath), read from its length before any test, so that a file that came to its folders would change the
    exit of no run that reads no file there, and a run on "." and --check read it alike.  Unreadable,
    naming new_layout(k), the path projects/<p>/<h>/proofs/<rest> from the top of the checkout, when there is a
    symbolic link at it or at one of its folders below top, or when testing a part of it fails otherwise (EACCES for a
    folder that cannot be searched, say): os.path.isfile answers False for that error and True through a link, and a
    run that read such a path as absent would decide the file by the measure, where --apply then writes another
    source's lines.  A symbolic link is refused because it can lead out of the other fuzz target's proofs folder (into
    its provenance/, another unit, or out of the checkout), which far_path keeps out by refusing a `..` part: the file
    read would not be the file that the path names.  k holds no NUL and no part longer than NAME_MAX bytes (far_path
    refuses such a path, at which no file can be), and its whole path holds fewer than PATH_MAX, so each test of a part
    is one the system answers, and an error is one of its OSErrors, where the file system encoding is UTF-8 (the module
    docstring, "Named origins in another fuzz target"): under another, os.fsencode and os.lstat raise UnicodeEncodeError
    for a character that it cannot encode, which stops the run (exit 5)."""
    path = new_layout(k)
    full, at = os.path.join(top, path), top
    # full is the string a run gives the system for k: the walk below tests each folder of it, and read_inputs and Unit
    # read it (too_long measures it; top is the resolved top, so it is the path from the root of the file system)
    if too_long(top, path):
        return False
    for part in path.split("/"):
        at = os.path.join(at, part)
        try:
            mode = os.lstat(at).st_mode
        except (FileNotFoundError, NotADirectoryError):
            return False
        except OSError as e:
            raise Unreadable(unreadable(top, full, e))
        if stat.S_ISLNK(mode):
            link = "it is" if at == full else "%s, a folder of it, is" % os.path.relpath(at, top)
            raise Unreadable(unreadable(top, full, "%s a symbolic link, which a run does not follow" % link))
    return stat.S_ISREG(mode)


def far_paths(top, texts, unit):
    """The files of other fuzz targets that a run of unit reads: of the paths that the files it decides (decides, of
    texts: those of the unit's files, or of those of them whose first HEADER_LINES lines hold no Anthropic copyright
    line, the only ones decides takes) name in another fuzz target (far_named), each ending in .v that is a file there
    in the checkout at top (far_file), as a Far, proofs/<p>/<h>/<rest>, in path order.  Unreadable when a path ending
    in .v cannot be read (far_file: a symbolic link, or an error other than that it is not there), naming each such
    path, in path order: read_inputs refuses the run with it, before any write."""
    named = set()
    for t in texts:
        if decides(t, unit):
            named.update(far_named(t, unit))
    out, problems = [], []
    for k in sorted(named):
        try:
            if k.endswith(".v") and far_file(top, k):
                out.append(k)
        except Unreadable as e:
            problems.append(str(e))
    if problems:
        raise Unreadable("; ".join(problems))
    return out


def copy_key(text):
    """A file's lines of code as a copy in another unit is compared with it (the module docstring, "Copies in other
    units"), a tuple: code_lines of the file after its licence lines, each with its module paths masked (MODULE) and no
    other mask of masked(), neither the unit's module names nor addresses nor numbers.  A module path names its unit
    (Proofs.<p>.<h>.lib...), so a copy in another unit spells it otherwise."""
    return tuple(MODULE.sub("\x01", line) for line in code_lines(licence_lines(text)[1]))


# The decisions of R1's measure (licensed_in_order's rule), each matched whole: a row of another unit's record with one
# of them is a copy for a file of the unit (copies), and a row of any other decision, `made from (copy in ...)` among
# them, is none, so that no decision passes along a chain of copies
RULE = re.compile(r"made from \((?:block|share|run of \d+)\)")


def copies(top, unit, keys):
    """The copies in other units that a run of unit reads (the module docstring, "Copies in other units"): {code key:
    [(<p>/<h>, path, the code key of its source)]}, each list in the order of the string <p>/<h>, then of path.  The
    other units are those, other than unit, whose projects/<p>/<h>/proofs/provenance/evidence/licence/made-from.tsv is
    in the checkout at top, found by listing projects/ and each projects/<p>/ in it (unit_folders), and read in the
    order of the string <p>/<h>.  A name there that is no folder, that is a symbolic link (it can lead to this unit's
    own folder, or out of the checkout), that a row cannot hold (it is not UTF-8, or holds a tab, a newline or a CR,
    which split a row or a line), or whose path is too long for the system (too_long), is no unit, and so is one whose
    path to its record is too long (read_plain): top is resolved once (command_line), so a run from the top, through a
    symbolic link or not, and --check read it alike.  Of each such record it reads every row (rows_of), and of each row
    decided by score (RULE, whole) whose path and source column can each name a file of that unit (holds) the copy, the
    file of that unit at the row's path; when the copy's code key (copy_key) is one of keys, those of the unit's files
    that a run can decide, and holds more than one line that is no From, Require, Import or Export line, it reads the
    copy's source too, the file of that unit that the row's source column names, and the copy goes in the index.  A
    folder, a record, a copy or a source that is not there, and a row's path or source column that can name no file of
    that unit, read from its text before any system call (holds: an empty, `.` or `..` part, a path under provenance/,
    which the generator's own files leave out too (unit_texts), a part at which no file can be (unholdable), or a path
    too long for the system (too_long)), is no copy: the other unit's record is stale, or there is none, which refuses
    nothing of this run.  Each part of the path from projects/<p>/<h> down to the record, the copy or the source is
    tested with os.lstat, which follows no link, before the file is opened (read_plain): when one is a symbolic link,
    which can lead to this unit's own files or out of the checkout, the record is no record of another unit and the row
    is no copy, as a folder that is a link is no unit, and that refuses nothing either.  Unreadable when a folder it
    lists cannot be listed, or a name in it or a part of such a path cannot be tested, or a record, a copy or a source
    is there and cannot be read (an error of the system, EACCES say, for the file or for a folder on the way to it, or a
    byte that is not UTF-8), naming each, in the order it reads them: read_inputs refuses the run with it, before any
    write.  glob would pass over a folder that it cannot list or search, and the record in it.  These hold where the
    file system encoding is UTF-8 (the module docstring, "Copies in other units"): under another, a folder name is read
    in that encoding (under ASCII, one that is not ASCII reads as not UTF-8), and a row decided by score whose path
    column, or whose source column once the path column can name a file, holds a character that it cannot encode and
    passes the other tests of holds stops the run (too_long's os.fsencode: exit 5)."""
    found, problems = [], []

    def read_plain(base, rel, reader=None):
        """reader(the file at rel below base, a folder from the top of the checkout), or, with no reader, its os.lstat,
        when that file is there and reached through no symbolic link: each part of rel is tested with os.lstat, which
        follows no link, before reader opens the file, so that a run opens no file that is not there, as it opens no
        other file outside its unit but those it reads, and reads no file of this unit or of any other place, through a
        link, as a file of the other unit.  None when its path is too long for the system (too_long), measured before
        any system call (each step of the walk is a part of that path, so none of them is too long when it is not), from
        the resolved top, so that a run and --check read it alike; None when a part is not there, is no folder, or
        is a link, or when the file is a folder; and None, with an error that names the file, when testing a part or
        reading the file fails otherwise (EACCES of a folder that cannot be searched, or a byte that is not UTF-8)."""
        if too_long(top, os.path.join(base, rel)):
            return None
        full, at, st = os.path.join(top, base, rel), os.path.join(top, base), None
        for part in rel.split("/"):
            at = os.path.join(at, part)
            try:
                st = os.lstat(at)
            except (FileNotFoundError, NotADirectoryError):
                return None   # not there: no unit, no record or no copy
            except OSError as e:
                problems.append(unreadable(top, full, e))
                return None
            if stat.S_ISLNK(st.st_mode):
                return None
        if reader is None:
            return st
        try:
            return reader(full)
        except (FileNotFoundError, NotADirectoryError, IsADirectoryError):
            return None
        except (OSError, ValueError) as e:   # UnicodeDecodeError is a ValueError
            problems.append(unreadable(top, full, e))
            return None

    def holds(p, h, rel):
        """Whether rel, a path of a row of the record of <p>/<h>, can name a file of that unit's proofs/ outside
        provenance/, read from its text alone, before any system call: no empty, `.` or `..` part, which could name a
        file outside that folder, no first part provenance, no part at which no file can be (unholdable), and a path
        from the top of the checkout that is not too long for the system (too_long)."""
        parts = rel.split("/")
        return (parts[0] != "provenance" and not any(x in ("", ".", "..") for x in parts) and not unholdable(parts)
                and not too_long(top, "/".join(("projects", p, h, "proofs", rel))))

    def unit_folders(base):
        """The names in the folder base, from the top of the checkout, that can be a unit's folder, sorted: each a
        folder and no symbolic link, by os.lstat, which follows no link, and whose path is not too long for the system
        (read_plain), and a name that a row can hold: UTF-8, with no tab, newline or CR.  No name when that folder is
        not there or is no folder."""
        path = os.path.join(top, base)
        try:
            names = os.listdir(path)
        except (FileNotFoundError, NotADirectoryError):
            return []
        except OSError as e:
            problems.append(unreadable(top, path, e))
            return []
        out = []
        for name in sorted(names):
            try:
                name.encode("utf-8")
            except UnicodeEncodeError:
                continue
            if any(c in name for c in "\t\n\r"):
                continue
            st = read_plain(base, name)
            if st is not None and stat.S_ISDIR(st.st_mode):
                out.append(name)
        return out

    # each part below projects/<p>/<h> is tested before the record is opened (read_plain): a run opens no record that is
    # not there, and reads none through a symbolic link or at a path too long for the system; an error of the system on
    # the way to it (EACCES of a folder that cannot be searched) is refused as it is when the record is opened
    record = "proofs/provenance/evidence/licence/made-from.tsv"
    for other, p, h in sorted(("%s/%s" % (p, h), p, h) for p in unit_folders("projects")
                              for h in unit_folders(os.path.join("projects", p)) if (p, h) != tuple(unit)):
        base = os.path.join("projects", p, h)
        for row in (read_plain(base, record, rows_of) or [])[1:]:   # the header first
            cols = row.split("\t")
            if len(cols) < 7 or not RULE.fullmatch(cols[6]) or not (holds(p, h, cols[0]) and holds(p, h, cols[5])):
                continue
            text = read_plain(base, "proofs/" + cols[0], text_of)
            key = None if text is None else copy_key(text)
            if key not in keys or sum(1 for x in key if not x.strip().startswith(IMPORTS)) < 2:
                continue
            source = read_plain(base, "proofs/" + cols[5], text_of)
            if source is not None:
                found.append((other, cols[0], key, copy_key(source)))
    if problems:
        raise Unreadable("; ".join(problems))
    index = {}
    for other, path, key, source in sorted(found, key=lambda x: x[:2]):
        index.setdefault(key, []).append((other, path, source))
    return index


class Unit:
    def __init__(self, top, layout):
        self.top = top
        self.unit = layout.unit
        self.files = dict(unit_texts(top, layout))
        self.stems = {p.rsplit("/", 1)[-1][:-2] for p in self.files}
        dune = os.path.join(top, layout.images_dune)
        if os.path.isfile(dune):
            for t in IMAGE_TARGET.findall(text_of(dune)):
                self.stems.update(x[:-2] for x in t.split() if x.endswith(".v"))
        self.anthropic = {p for p, t in self.files.items() if ANTHROPIC.search(header_of(t))}
        # the .v files of other fuzz targets that the files a run decides name (far_paths), held apart from self.files:
        # each keyed by its Far, proofs/<p>/<h>/<rest>, which a path of the unit can equal, so a method that takes a
        # path reads its kind from its type (text, slot), and no path of another fuzz target is read as a path of the
        # unit.  Their lines of code are measured as the unit's are, with the unit's module names; their hashes are in
        # no base
        self.far = {k: text_of(os.path.join(top, new_layout(k)))
                    for k in far_paths(top, self.files.values(), self.unit)}
        # each cache keyed by slot(p): a file of the unit and one of another fuzz target spelled alike are two entries
        self._all, self._code, self._hashes, self._nonbase, self._sequence = {}, {}, {}, {}, {}
        self._hash_sequences = {}   # the hashes of each file's fingerprints, in position order (_hash_sequence)
        self._lines = {}   # the number of each file's masked lines of code that the decision reads (lines_of_code)
        self._base = None   # the base, counted at its first reading (base)
        # the copies in other units (copies), read once: an index from the code key of a file of the unit that a run can
        # decide (code_key) to the copies with that key, each with its unit, its path there and its source's code key
        self._keys = {}   # each file's code key (code_key), a file of the unit's alone
        self.copies = copies(top, self.unit, {self.code_key(p) for p in self.files if p not in self.anthropic})

    @staticmethod
    def slot(p):
        """p's key in the caches: (whether p is a file of another fuzz target, p).  A Far and a path of the unit spelled
        alike are equal strings, so a cache keyed by the path alone would give the one the other's lines (Far)."""
        return isinstance(p, Far), p

    def text(self, p):
        """p's text: of the file of another fuzz target (self.far) when p is a Far, else of the file of the unit
        (self.files), never the one for the other."""
        return self.far[p] if isinstance(p, Far) else self.files[p]

    def code_key(self, p):
        """p's lines of code as a copy in another unit is compared with them: copy_key of its text (self.files[p], p a
        file of the unit and never a Far), the one reading that read_inputs keys copies() with too, so that a run reads
        no copy or source of another unit that read_inputs did not check.  A run compares a file it decides, and its
        best source, a file of A, with copies (licensed_in_order's by_copy).  Kept for each file: a file's lines of code
        do not change once the run reads them (_hash_sequence)."""
        if p not in self._keys:
            self._keys[p] = copy_key(self.files[p])
        return self._keys[p]

    def code_all(self, p):
        """(lines of code, masked): every line with code, the measure of the Modified by line's counts; p a file of the
        unit or of another fuzz target (text)."""
        k = self.slot(p)
        if k not in self._all:
            self._all[k] = measured(self.text(p), self.stems)
        return self._all[k]

    def code(self, p):
        """The masked lines of code that the decision reads (decision_code): without From/Require/Import/Export
        lines."""
        k = self.slot(p)
        if k not in self._code:
            self._code[k] = decision_code(*self.code_all(p))
        return self._code[k]

    def lines_of_code(self, p):
        """The number of p's masked lines of code that the decision reads (code), its row's lines_of_code: all a run
        reads of them for a file it does not describe (licensed_in_order's rule and against).  Kept for each file, as
        _hash_sequence is; for a file of a unit of POOL_FLOOR files or more, the count that measure_all puts in before
        the run decides any file, so that the run does not mask the file's lines again in its own process."""
        k = self.slot(p)
        if k not in self._lines:
            self._lines[k] = len(self.code(p))
        return self._lines[k]

    def prints(self, p):
        """p's fingerprints, [(position, hash)] in position order: those of the tokens of the masked lines of code that
        the decision reads (fingerprints, tokens, code), counted at each call: the run reads only their hashes
        (_hash_sequence)."""
        return fingerprints(tokens(self.code(p)))

    def _hash_sequence(self, p):
        """The hash of each of p's fingerprints (prints), in position order, a tuple: what hashes and sequence read.
        Kept for each file, since a run decides a file again each time a file joins the licensed files, and only the
        hashes, which is all the run reads of the fingerprints.  Keeping them is right because a file's lines of code
        do not change once the run measures it, as the caches of code_all and code assume too: self.files is
        rewritten only in the tag pass (to_decide), which changes a licence line and no line of code, and a file the
        run licenses is written as a text of its own (licensed_in_order's written), never back into self.files.  For a
        unit of POOL_FLOOR files or more, measure_all puts in the hashes of each of its files before the run decides
        any, computed in a pool from the same functions (measure)."""
        k = self.slot(p)
        if k not in self._hash_sequences:
            self._hash_sequences[k] = tuple(h for _, h in self.prints(p))
        return self._hash_sequences[k]

    def measure_all(self, workers):
        """Measure every file of the unit (self.files) in `workers` processes (measures), and keep each one's number of
        lines of code and hashes where lines_of_code and _hash_sequence read them, when there are two or more, the unit
        has POOL_FLOOR files or more and this system can fork a process; else do nothing, and each file is measured
        when the run first reads it.  The files of other fuzz targets (self.far), a few, are measured as they are read.
        decide calls it once, when the run decides a file (and so reads the hashes of every file: base), after the tag
        pass (to_decide), which changes no line of code anyway, and before licensed_in_order: the counts and the hashes
        are those the run would compute itself, and the run reads them in the same order, so its rows are the same with
        a pool as without one.  A file the run describes (made from a source, or the source: describe) has its masked
        lines computed again in this process, which a count does not give.  They are kept in this process's memory
        alone, for this run alone."""
        if workers < 2 or len(self.files) < POOL_FLOOR or "fork" not in multiprocessing.get_all_start_methods():
            return
        paths = sorted(self.files)
        for p, (n, hs) in zip(paths, measures([self.files[p] for p in paths], self.stems, workers)):
            k = self.slot(p)
            self._lines[k], self._hash_sequences[k] = n, hs

    def hashes(self, p):
        """The hashes p holds: those of its fingerprints, a frozenset."""
        k = self.slot(p)
        if k not in self._hashes:
            self._hashes[k] = frozenset(self._hash_sequence(p))
        return self._hashes[k]

    @property
    def base(self):
        """The base: the hashes that more than CUTOFF of the unit's .v files outside provenance/ hold (self.files,
        whatever their licence lines), a frozenset.  It is counted once, at its first reading, before any file is
        decided (licensed_in_order reads it first), over every file, so no order of the files changes it; and --apply
        changes no line of code, so a run on its output counts the same base, where a base counted over the files with
        Anthropic's lines would grow by each file --apply licenses."""
        if self._base is None:
            held = collections.Counter(h for p in self.files for h in self.hashes(p))
            self._base = frozenset(h for h, n in held.items() if n > CUTOFF)
        return self._base

    def nonbase(self, p):
        """p's distinct hashes that are not base, in the order of their first position, a tuple: their number is the
        m of p's share, and those a source holds are its held_distinctive."""
        k = self.slot(p)
        if k not in self._nonbase:
            self._nonbase[k] = tuple(dict.fromkeys(self.sequence(p)))
        return self._nonbase[k]

    def sequence(self, p):
        """The hash of each of p's fingerprints that is not base, one for each position, in position order, a tuple: the
        sequence the rule's run reads, from which the base ones are left out, so that they break no run."""
        k = self.slot(p)
        if k not in self._sequence:
            base = self.base
            self._sequence[k] = tuple(h for h in self._hash_sequence(p) if h not in base)
        return self._sequence[k]

    def describe(self, p, q):
        variants = {}

        def kinds_of(x, y):
            if x == y:
                return ()
            for line in (x, y):
                if line not in variants:
                    variants[line] = [masked(line, self.stems, kind) for kind in range(4)]
            return [kind for kind in range(4) if variants[x][kind] != variants[y][kind]]

        raw, a = self.code_all(p)
        sraw, b = self.code_all(q)
        pairs = align(a, b, lambda i, j: 4 - len(kinds_of(raw[i], sraw[j])))
        kinds = set()
        for i, j in pairs:
            kinds.update(kinds_of(raw[i], sraw[j]))
        return len(a) - len(pairs), len(a), len(b) - len(pairs), [KIND_NAMES[x] for x in sorted(kinds)]


def first_added_git(top, layout):
    """{path under the unit's proofs: the commit time of the earliest commit, on any ref, that added a file at that
    path in this unit or in one of its DONORS (each in the per-project layout, or proofs/<p>/<h>/<path> before it)},
    read from the git history of the checkout at top.  The order lives in the branches the unit was built on: main
    holds the unit's files from one squashed commit, so a clone of main alone gives no order, and first-added.tsv
    records it."""
    roots = []
    for unit in (layout.unit,) + tuple(tuple(d.split("/")) for d in layout.donors):
        roots += ["projects/%s/%s/proofs/" % unit, "proofs/%s/%s/" % unit]
    boundary = os.path.realpath(top)
    while not any(os.path.lexists(os.path.join(boundary, marker)) for marker in (".git", ".jj")):
        parent = os.path.dirname(boundary)
        if parent == boundary:
            break
        boundary = parent
    command, commits = ["git", "-C", top], None
    if os.path.lexists(os.path.join(boundary, ".jj")) and not os.path.lexists(os.path.join(boundary, ".git")):
        # This generator ships alone in public trees; read jj directly instead of importing internal tools.
        jj = ["jj", "--ignore-working-copy", "--at-op", "@", "-R", boundary]
        def read(*args):
            result = subprocess.run([*jj, *args], capture_output=True, text=True)
            if result.returncode:
                sys.exit("made_from.py: jj read failed: %s" % result.stderr.strip())
            return result.stdout.strip()
        store = read("git", "root")
        commits = read("log", "--no-graph", "-r", "all() ~ root()", "-T", 'self.commit_id() ++ "\\n"') + "\n"
        command = ["git", "--git-dir=" + store]
    r = subprocess.run([*command, "log", "--all", *(["--stdin"] if commits is not None else []),
                        "--diff-filter=A", "--name-only", "--format=C %ct", "--",
                        *[x.rstrip("/") for x in roots]], input=commits, capture_output=True, text=True)
    if r.returncode:
        sys.exit("made_from.py: git log failed: %s" % r.stderr.strip())
    born, t = {}, None
    for line in r.stdout.split("\n"):
        if line.startswith("C "):
            t = int(line[2:])
            continue
        root = next((x for x in roots if line.startswith(x)), None)
        if root and t is not None:
            rel = line[len(root):]
            born[rel] = min(born.get(rel, t), t)
    return born


def pairs_of(path, what, second=str):
    """The first two columns of each row of a TSV at path, its blank lines, comment lines and header passed over, as
    (path, second(column 2)) pairs, read as each copy of this generator read them; ValueError naming the first line
    that has fewer than two columns or whose second column second() refuses (what says what a row holds)."""
    out = []
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            if line.strip() and not line.startswith(("#", "path\t")):
                cols = line.rstrip("\n").split("\t")
                try:
                    if len(cols) < 2:
                        raise ValueError("one column")
                    out.append((cols[0], second(cols[1])))
                except ValueError:
                    raise ValueError("line %d is not %s: %r" % (n, what, line.rstrip("\n"))) from None
    return out


def first_added_of(path):
    """first-added.tsv at path as {path under the unit's proofs: commit time}; ValueError for a line that is not a
    path, a tab and a commit time."""
    return dict(pairs_of(path, "a path, a tab and a commit time", int))


def history_of(path):
    """A --history TSV at path as {path under the unit's proofs: the source the history names}; ValueError for a row
    that is not a path, a tab and a source."""
    return dict(pairs_of(path, "a path, a tab and a source"))


def first_added(top, layout):
    """first-added.tsv as {path under the unit's proofs: commit time}: the times the rule's history order reads."""
    born = first_added_of(os.path.join(top, layout.first_added))
    print("history: when each of %d paths first came (%s)" % (len(born), layout.first_added), file=sys.stderr)
    return born


HEADER = "path\theld\theld_distinctive\tlines_of_code\tshare\tbest_source\tdecision\tline"
LEFT_BARE = "left bare"   # the decision of a file that its unit declares carries no licence lines on purpose
# a row of a record for a file that this generator decided when the record was written, does not decide now, and that
# carries licence lines (carries_licence_lines): no run gives its row again, and the record keeps the fact instead of
# the row, so that a later run that decides the file again, which has then lost those lines, is refused (decide: back).
# A file this generator decided then, does not decide now and that carries no licence lines -- it took a comment of a
# program's instruction words, say, or a `Modified by` comment below another comment -- gets no stamped row: a bare file
# has no licence lines to lose, so the record needs no such row to see a loss later, and a later run that decides the
# file gives its row again.  --record drops the row of a decision a run gives again for such a file, and does not stamp
# it; an applied row of the file stays, since it records what this repository did to it.  A stamped row of such a file
# says what is not so (unfounded_stamp), and --record refuses it (decide: unfounded), as --check exits 1 for it (check):
# the file lost the licence lines the row records and was left in a shape no run decides, and takes them back, or the
# stamp was never true, and the row is taken out of the record by hand
STAMPED = "carries licence lines since"


def carries_licence_lines(text):
    """Whether a file carries licence lines, as a stamped row (STAMPED) says its file does: a copyright line or an SPDX
    tag, of any holder or licence (COPYRIGHT_OR_TAG), in its first HEADER_LINES lines, where oft lint reads them
    (header_of).  `Modified by` comments alone are none: lint reads such a file as written here."""
    return bool(COPYRIGHT_OR_TAG.search(header_of(text)))


def unfounded_stamp(row, files, decided):
    """Whether row is a stamped row (STAMPED) that says what is not so, which --record refuses and for which --check
    exits 1: its file is a file of the unit (a path of files, {path: text}) that no run decides (it is not in decided)
    and that carries no licence lines (carries_licence_lines)."""
    cols = row.split("\t")
    return (len(cols) > 6 and cols[6].startswith(STAMPED) and cols[0] in files and cols[0] not in decided
            and not carries_licence_lines(files[cols[0]]))


def left_bare(top, files, layout):
    """{path: reason} from the unit's left-bare.tsv (path, reason): the files of this unit that carry no licence lines
    on purpose, each with the reason its row gives.  A row is a lane's written decision that the file's content is
    not the Anthropic-licensed file the rule names -- the rule's sources are what two files share today, and two files
    of ours can share a block with one of Anthropic's -- so the file takes no licence lines and is no source for
    another file either.  A row that is not one path and one reason, names a file that is not a file of this unit,
    names a file that carries licence lines, gives no reason, or names a path another row of the file names is a
    mistake and declares nothing -- a path named twice declares nothing whichever of its rows is the mistake, unless
    that mistake is a byte that is not UTF-8, which leaves no path to read: the run says so on stderr and goes on, so
    the file is decided by the rule alone, its row is not the record's, and --check reports the difference (exit 1,
    or 3 when that difference is drift: the module docstring, "Exit codes").  The file not being there at all is
    read the same way.  Both fail safe, and neither exits: a run that refuses is a check that cannot decide (2),
    which a workflow may pass over, so a mistake in this file would have been a way to turn the check off."""
    path = os.path.join(top, layout.left_bare_tsv)
    out, bad, seen = {}, [], set()
    if os.path.isfile(path):
        # bytes, decoded a line at a time: a byte that is not UTF-8 makes that row a mistake and no more.  Reading
        # the file as text would raise, and --check reports a run that stops on an exception as a defect of this
        # generator (exit 5, DEFECT), where the mistake is the tree's.
        try:
            with open(path, "rb") as f:
                raw = f.read().split(b"\n")
        except OSError as e:
            # a path that is there and cannot be read -- a symlink to a file of someone else's, a mode of 000 --
            # declares nothing, for the reason a byte that is not UTF-8 does: a run that stopped on it would be
            # reported as a defect of this generator
            raw, bad = [], ["cannot be read: %s" % e]
        for n, line8 in enumerate(raw, 1):
            try:
                line = line8.decode("utf-8")
            except UnicodeDecodeError:
                bad.append("line %d: not UTF-8" % n)
                continue
            if not line.strip() or line.startswith(("#", "path\t")):
                continue
            cols = line.rstrip("\r").split("\t")
            p, reason = cols[0], (cols[1].strip() if len(cols) == 2 else "")
            # every row whose bytes decode names a path, mistake or not, so a second row for a path is a second
            # row whatever the first one was: the first stops declaring, and the path is kept so no later row puts
            # it back.  A row that is not UTF-8 has no path to read, so it is a mistake of its own and no duplicate
            if p in seen:
                out.pop(p, None)
                bad.append("line %d: %s is named twice" % (n, p))
                continue
            seen.add(p)
            if len(cols) != 2:
                bad.append("line %d: %d column(s), not one path and one reason" % (n, len(cols)))
            elif p not in files:
                bad.append("line %d: %s is no .v file of this unit" % (n, p))
            elif not headerless(files[p]):
                bad.append("line %d: %s carries licence lines -- Anthropic's, the MIT tag, a Modified by line, or "
                           "a comment of a program's instruction words.  A file left bare carries none: take "
                           "them off, or take out this row" % (n, p))
            elif not reason:
                bad.append("line %d: %s gives no reason" % (n, p))
            else:
                out[p] = reason
    if bad:
        # a row that is a mistake declares nothing: the run says so and goes on, so the file is decided by the rule
        # alone and its row is not the record's, which --check reports as a difference (exit 1, or 3 when that
        # difference is drift: the module docstring, "Exit codes").  Exiting here instead would be a run that refuses,
        # which a workflow may pass over as a check that cannot decide (2).
        print("made_from.py: %s: %s" % (layout.left_bare_tsv, "; ".join(bad)), file=sys.stderr)
    print("left bare on purpose: %d files (%s)" % (len(out), layout.left_bare_tsv), file=sys.stderr)
    return out


# The rows of a record that a run on today's tree gives again (given_again) are those whose decision is one of
# REGENERABLE or is a LEFT_BARE decision.  Such a decision leaves its file as it was (--apply writes nothing to it), so
# the file is still one this generator decides, and a run gives its row again, byte for byte.  Every other decision is
# of a file no run decides: `made from ...` is one --apply carried out, which gave the file Anthropic's licence lines,
# `... (Apache-2.0 OR MIT tag becomes MIT)` gave it the MIT tag, and `Anthropic-licensed: tag Apache-2.0 becomes
# Apache-2.0 OR MIT` rewrote its tag, so the file is no longer one this generator decides and its row records the run
# on the tree before --apply; `carries licence lines since (was: ...)` is a row --record kept of a file this generator
# decided when the record was written and that carries licence lines now (carries_licence_lines), or one a person
# wrote by hand as `(was: no row)` for a file this generator never decided, which a run cannot give again either.  A
# row a run gives again of a file still in the unit that no run decides now and that carries no licence lines is not
# stamped: --record drops it (the comment above STAMPED says why).
# --check compares the rows a run gives again and each row of fewer than 7 columns (regenerable), and no row of another
# decision: comparing any of those would fail a correct record.
REGENERABLE = ("written here", "borderline: written here")


def given_again(row):
    """Whether this row is one a run on today's tree gives again: it has a decision column (7 or more columns), and
    its decision is one of REGENERABLE or the decision of a file left bare on purpose, which --apply leaves as it is
    as well.  `left bare` is matched whole and `left bare (overrules ...)` by that prefix, so the decisions a record
    can carry that this reads as given again are only a run's own.  The header is no such row.  check() reads a
    difference made only of such rows, none for a path that the record holds in a row of another kind, in a record that
    names no path twice, as drift."""
    cols = row.split("\t")
    return len(cols) >= 7 and (cols[6] in REGENERABLE or cols[6] == LEFT_BARE
                               or cols[6].startswith(LEFT_BARE + " (overrules "))


def regenerable(row):
    """Whether --check compares this row of the record: a run gives it again (given_again), or it has no decision
    column.  A row with no decision column is not one this generator writes, so it is compared too, and differs, and
    that difference is never drift."""
    return len(row.split("\t")) < 7 or given_again(row)


def generate(layout, top, history, out, copy_sources=None):
    """Start one run of the unit file on the tree at top (with --history history, unless None, and --copy-sources
    copy_sources, unless None), in a process of its
    own (so its own hash seed), that writes its rows to out and no other file.  The unit file, not this file, is
    what runs: it holds the unit's data.  The run is isolated (-I): Python would put the unit file's directory first
    on sys.path, and a module there with the name of one this file imports would run in place of it and could write
    any rows (the made-from job of .github/workflows/pr.yml runs --check itself as `python3 -I`, for the same
    reason).  -I also leaves out every PYTHON* variable, PYTHONHASHSEED among them, and the user's site-packages.
    Its environment is this process's with CHECK_RUN (MADE_FROM_CHECK_RUN) set to 1: check starts its two runs at
    once, so each measures the unit's files in half the CPUs nproc counts (cpus), at least one (processes), and
    not in all of them, as a run alone does.  The variable changes no row."""
    return subprocess.Popen([sys.executable, "-I", layout.unit_file, "--top", top, out]
                            + (["--history", history] if history else [])
                            + (["--copy-sources", copy_sources] if copy_sources else []),
                            env=dict(os.environ, **{CHECK_RUN: "1"}),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def rows_of(path):
    """The lines of a TSV file, without their newlines."""
    with open(path, encoding="utf-8", newline="") as f:
        text = f.read()
    return text[:-1].split("\n") if text.endswith("\n") else text.split("\n")


def differing(have, want):
    """[(sign, row)]: where the sequences of rows have and want differ, in order: `-` a row of have that want lacks
    there, `+` a row of want that have lacks there.  Order is compared: a correct row at another place than the
    generator puts it, as a row added by hand at the end of a record is, shows under both."""
    out = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, have, want, autojunk=False).get_opcodes():
        if tag != "equal":
            out += [("-", r) for r in have[i1:i2]] + [("+", r) for r in want[j1:j2]]
    return out


class Unreadable(Exception):
    """An input of a run or of --check that is missing or cannot be read, refused with exit REFUSED before any run or
    write."""


class Fault(Exception):
    """A fault of this generator's own code, which no input should reach: a run left in a state its steps should never
    leave it in (the end of licensed_in_order: a chain of named origins that returns to a file of it).  The message
    says what the state is.  A run stops on it with exit DEFECT, 5, writing FAULT and the message on stderr with no
    traceback (main), and --check exits DEFECT when a run exits so (check): the made-from job of
    .github/workflows/pr.yml only warns on 2 (cannot decide), and on 3 (drift) for a unit that only a change to its
    proofs names, either of which would let a fault of this code pass, and its text for 1 says the record differs."""


# the exit code of a defect of this generator's own code: a run or --check that stops on a Fault or another uncaught
# exception (main), and --check when a run exits so, a run exits 0 and writes no OUT or an OUT that is not UTF-8, or
# the two runs differ (check).  Not 3, which is drift (DRIFT), nor 4, a refusal (REFUSED)
DEFECT = 5
# what begins the line a run writes on stderr when it stops on a Fault (main)
FAULT = "made_from.py: a fault of this generator: "


def unreadable(top, path, e):
    """What a refusal says of the input at path, which reading or testing raised e for, or for which e says why: it is
    missing, or why it cannot be read."""
    shown = os.path.relpath(path, top)
    return "%s is missing" % shown if isinstance(e, FileNotFoundError) else "%s cannot be read: %s" % (shown, e)


def text_of(path):
    """A file's text, read whole as UTF-8, its newlines as they are."""
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


def copy_sources_row_ok(cols):
    """Whether cols, the columns of a line of the record of --copy-sources, are one of its four rows, each with a copy
    under projects/<p>/<h>/proofs/: nine columns, and `source` (its last two `-`), `removed` (four `-` after its copy,
    a kind of WORD_KINDS, COMMENT_KIND or LISTING_KIND, and a word), `replaced` (three `-`, a replacement, a kind of
    WORD_KINDS and a word) or `ambiguous` (a `-`, a commit of 40 lower-case hex digits or `-`, a `-`, an account of its
    candidates, and `-` twice; `-` in place of a commit is the form of a squash commit)."""
    def filled(x):
        return x not in ("", "-")

    kinds = {k for k, _said in WORD_KINDS}
    if not (len(cols) == 9 and re.fullmatch(r"projects/[^/]+/[^/]+/proofs/.+", cols[2])):
        return False
    if cols[0] == "source":
        return cols[7:] == ["-", "-"]
    if cols[0] == "removed":
        return cols[3:7] == ["-"] * 4 and cols[7] in kinds | {COMMENT_KIND, LISTING_KIND} and filled(cols[8])
    if cols[0] == "replaced":
        return cols[3:6] == ["-"] * 3 and filled(cols[6]) and cols[7] in kinds and filled(cols[8])
    return (cols[0] == "ambiguous" and cols[3] == "-" and (cols[4] == "-" or FULL_ID.fullmatch(cols[4]) is not None)
            and cols[5] == "-" and filled(cols[6]) and cols[7:] == ["-", "-"])


def copy_sources_of(path, root_dir):
    """The record of --copy-sources at path, for the unit whose proofs are under root_dir: {path under the unit's
    proofs: ([(kind, word)], [(kind, word, replacement)])} of the record's `removed` and `replaced` rows for the unit's
    files, each list in the record's order, a `\\n` of a word or a replacement read as a newline (the module docstring,
    "Removed words"). COMMENT_KIND and LISTING_KIND rows are not words this generator removes from licence lines:
    ordinary comment text and verified listing movement belong to the copy checker, not this generator's own sentence."""
    removed, replaced = collections.defaultdict(list), collections.defaultdict(list)
    header = False
    for n, line in enumerate(text_of(path).split("\n"), 1):
        if not line or line.startswith("#"):
            continue
        if not header:
            if line != COPY_SOURCES_HEADER:
                raise ValueError("line %d is not the header %r" % (n, COPY_SOURCES_HEADER))
            header = True
            continue
        cols = line.split("\t")
        if not copy_sources_row_ok(cols):
            raise ValueError("line %d is not a `source`, `removed`, `replaced` or `ambiguous` row of the record's "
                             "form: %r" % (n, line))
        if (cols[0] in ("removed", "replaced") and cols[7] not in (COMMENT_KIND, LISTING_KIND)
                and cols[2].startswith(root_dir + "/")):
            copy, word = cols[2][len(root_dir) + 1:], cols[8].replace("\\n", "\n")
            if cols[0] == "removed":
                removed[copy].append((cols[7], word))
            else:
                replaced[copy].append((cols[7], word, cols[6].replace("\\n", "\n")))
    if not header:
        raise ValueError("it has no header %r" % COPY_SOURCES_HEADER)
    return {p: (removed.get(p, []), replaced.get(p, [])) for p in sorted(set(removed) | set(replaced))}


def removed_said(kinds):
    """The lines with which a copy says that words of kinds (kinds of WORD_KINDS) came out of its comments: those kinds
    named in WORD_KINDS's order, joined as words joins them, then `in comments removed`, and, for commit ids alone, also
    `in comments replaced by public commits or removed`."""
    named = words([said for k, said in WORD_KINDS if k in kinds])
    out = ["(* Modified by Theorem Labs, 2026-11: %s in comments removed. *)" % named]
    if set(kinds) == {"commit"}:
        out.append(SCRUB_LINE)
    return out


def said_of(removed, replaced):
    """The lines with which a copy says that the record's words for it came out of its comments: removed_said of the
    kinds of its removed words, if it has any, and SCRUB_LINE, if the record replaces any."""
    return (removed_said({k for k, _w in removed}) if removed else []) + ([SCRUB_LINE] if replaced else [])


def word_spans(text, gone):
    """[(start, end)] of each place of text where a word of gone stands, in order and apart: of places that overlap,
    the first, and of those that start together, the longest.  A word of 40 lower-case hex digits (a commit id, as
    the record holds it) stands where text prints a run of 7 or more of its first digits (PRINTED_ID), as a source
    prints it."""
    found = []
    for w in set(gone):
        if FULL_ID.fullmatch(w):
            found += [(m.start(), m.end()) for m in PRINTED_ID.finditer(text) if w.startswith(m[0].lower())]
            continue
        at = text.find(w)
        while at >= 0:
            found.append((at, at + len(w)))
            at = text.find(w, at + 1)
    out = []
    for s, e in sorted(found, key=lambda x: (x[0], -x[1])):
        if not out or s >= out[-1][1]:
            out.append((s, e))
    return out


def swapped(text, swaps):
    """text with each place where a word of swaps ((word, replacement) pairs) stands (word_spans) replaced by its
    replacement, nothing else changed: of places that overlap, the first, and of those that start together, the
    longest."""
    found = sorted(((s, e, new) for w, new in swaps for s, e in word_spans(text, [w])), key=lambda x: (x[0], -x[1]))
    out, at = [], 0
    for s, e, new in found:
        if s >= at:
            out += [text[at:s], new]
            at = e
    return "".join(out) + text[at:]


def grouped(text, spans):
    """spans (word_spans' places in text), with each run of words that stand in parentheses (one space between
    neighbours, the opening parenthesis right before the first, the closing one right after the last) made one span: the
    words, the parentheses and the blanks before the opening one, as ` (a b)`."""
    runs = []
    for s, e in spans:
        if runs and s == runs[-1][-1][1] + 1 and text[s - 1] == " ":
            runs[-1].append((s, e))
        else:
            runs.append([(s, e)])
    out = []
    for run in runs:
        first, last = run[0][0], run[-1][1]
        if text[first - 1:first] == "(" and text[last:last + 1] == ")":
            start = first - 1
            while start > (out[-1][1] if out else 0) and text[start - 1] in " \t":
                start -= 1
            out.append((start, last + 1))
        else:
            out.extend(run)
    return out


def span_forms(text, gone):
    """The ways that the words of gone that stand in text (word_spans) go out: each alone, and, when some stand in
    parentheses (grouped), with the parentheses."""
    spans = word_spans(text, gone)
    merged = grouped(text, spans)
    return [spans] if merged == spans else [spans, merged]


def taken_out(text, spans, form):
    """Whether form is text with each word of spans ((start, end) offsets into text, in order, apart) taken out, each
    alone, with one character of SEPARATORS right before or right after it, or with one or two of PREPOSITIONS and the
    white space around them right before it; a character between two words goes out with one of them at most."""
    cuts = [0] + [x for s, e in spans for x in (s, e)] + [len(text)]
    pieces = [text[cuts[i]:cuts[i + 1]] for i in range(0, len(cuts), 2)]
    states = {(0, False)}   # (characters of form matched, whether the word before the piece takes its first character)
    for i, piece in enumerate(pieces):
        last, after = i == len(pieces) - 1, set()
        for at, took in states:
            head = piece[1:] if took else piece
            if last:
                if form[at:] == head:
                    return True
                continue
            ends = [""] + ([head[-1]] if head and head[-1] in SEPARATORS else []) + [
                m.group() for m in (tail.search(head) for tail in PREPOSITION_TAILS) if m]
            for end in ends:
                body = head[:len(head) - len(end)]
                if form[at:at + len(body)] == body:
                    after.add((at + len(body), False))
            if pieces[i + 1][:1] and pieces[i + 1][0] in SEPARATORS and form[at:at + len(head)] == head:
                after.add((at + len(head), True))
        states = after
    return False


def carried(lines, own, removed, replaced=()):
    """The licence lines that a file made from a source takes in place of the source's lines (lines), given the file's
    own lines (own) and what the record of --copy-sources names for it (removed: [(kind, word)]; replaced: [(kind,
    word, replacement)]), when own holds a line of said_of for the rows: each own line that is exactly a line of the
    source takes the place of the first such line not yet taken, the source's lines in order; then each line of the
    source not taken, in order, in which such words stand, takes an own line not yet taken: the first, in own's order,
    that is that line with the replaced words replaced (swapped) and the removed words taken out each alone
    (taken_out); else the first that is so with the words that stand together in parentheses taken out with their
    parentheses (span_forms); else the same two with no word replaced.  Each own line takes one place at most, and a
    line of the source that no own line takes stays the source's: one that differs from the source's by a word the
    record does not name, other than one or two of PREPOSITIONS before a recorded word, is not equal."""
    if not set(said_of(removed, replaced)) & set(own):
        return lines
    gone, swaps = [w for _k, w in removed], [(w, new) for _k, w, new in replaced]
    free, out, untaken = list(own), list(lines), []
    for i, x in enumerate(lines):
        if x in free:
            free.remove(x)
        else:
            untaken.append(i)
    for i in untaken:
        for form in dict.fromkeys([swapped(lines[i], swaps), lines[i]]):
            own_line = next((y for spans in span_forms(form, gone) for y in free if taken_out(form, spans, y)), None)
            if own_line is not None:
                free.remove(own_line)
                out[i] = own_line
                break
    return out


def taken_lines(lines, own, record=None):
    """(the licence lines that a file made from a source takes, its own lines written under them), given the source's
    lines (lines), the file's own lines (own) and the file's (removed, replaced) of the record of --copy-sources, if
    any (record): the lines carried gives, and the own lines that are not exactly one of them."""
    if record:
        lines = carried(lines, own, *record)
    return lines, [x for x in own if x not in lines]


def load_matcher(path):
    """The module of --publication-matcher at path, loaded by import as load_lexer loads the lexer, whatever the file's
    name: the Refusals of --apply.  It raises what loading the module raises, and
    ImportError when the module has no callable MATCHER_REFUSED (the module docstring, "Removed words")."""
    loader = importlib.machinery.SourceFileLoader("publication_matcher", path)
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location("publication_matcher", path,
                                                                                    loader=loader))
    loader.exec_module(module)
    refused = getattr(module, MATCHER_REFUSED, None)
    if not callable(refused):
        raise ImportError("it has no callable %s" % MATCHER_REFUSED)
    return Refusals(path, refused)


def fault_of(e):
    """How a refusal names e, what the publication matcher raised or exited with, or what loading it raised
    (load_matcher's ImportError for a module with no callable refused, the loader's FileNotFoundError for a path where
    no file is): its type's name, and its text when it gives one; an error raised or an exit made by the text gives the
    type's name alone."""
    try:
        text = str(e)
        return "%s: %s" % (type(e).__name__, text) if text else type(e).__name__
    except (Exception, SystemExit):
        return type(e).__name__


class Refusals:
    """The lines that --apply with --publication-matcher refuses to write (the module docstring, "Removed words"):
    refused gathers (file, line, words) for each line that holds a word the matcher refuses.  An error raised or an exit
    made by refused(), by a word it gives or by the error's text, or an answer that is not a list of (word, kind) pairs
    of strings, stops the run with exit REFUSED, naming the matcher and the line."""

    def __init__(self, path, matcher):
        self.path, self.matcher, self.refused = path, matcher, []

    def check(self, p, text):
        """Refuse text, a line that p would take, when the matcher refuses a word of it.  The call of refused(), the
        reading of its answer (the words' own methods among them) and the error's text (fault_of) are inside a guard."""
        try:
            got = self.matcher(text)
            ok = isinstance(got, list) and all(
                isinstance(w, (tuple, list)) and len(w) == 2 and all(isinstance(x, str) for x in w) for w in got)
            said = ", ".join("%s (%s)" % tuple(w) for w in got) if ok else ""
            why = "" if ok else "it gives %r, no list of (word, kind) pairs of strings" % (got,)
        except (Exception, SystemExit) as e:   # the matcher's fault: the run cannot say what the line holds
            ok, why = False, fault_of(e)
        if not ok:
            print("made_from.py: refusing the run: the publication matcher %s fails on the line %s (%s)"
                  % (self.path, text, why), file=sys.stderr)
            sys.exit(REFUSED)
        if said:
            self.refused.append((p, text, said))


def proof_file_counts(top, layout):
    """(how many .v files the unit has outside provenance, how many of those carry Anthropic's copyright line, the text
    of each of the others), each file read whole as UTF-8, as a run reads it.  The texts kept are those of the files
    whose first HEADER_LINES lines hold no Anthropic copyright line, in no order: only such a file can be decided, and
    read_inputs reads them for far_paths, so that it reads each file once.  Unreadable, naming the path, when the
    proofs folder is missing, a folder in it cannot be listed, or a .v file cannot be read (a byte that is not UTF-8, a
    path that cannot be opened): a run would fail on it.  A checkout that holds the licence folder but not the unit's
    proofs (a sparse checkout of the top of the tree) gives the counts 0 and 0, which read_inputs refuses, and one
    whose .v files have all lost Anthropic's copyright line gives 0 for the second, which --check refuses: a run on
    either has no file to take licence lines from, so neither is a record that differs."""
    base, files, anth, texts = os.path.join(top, layout.root_dir), 0, 0, []

    def unlisted(e):   # without this, os.walk passes over a folder it cannot list
        raise Unreadable(unreadable(top, e.filename or base, e))

    for d, dirs, names in os.walk(base, onerror=unlisted):
        dirs.sort()
        if os.path.relpath(d, base).split(os.sep)[0] == "provenance":
            continue
        for n in names:
            if n.endswith(".v"):
                files += 1
                path = os.path.join(d, n)
                try:
                    text = text_of(path)
                except (OSError, ValueError) as e:   # UnicodeDecodeError is a ValueError
                    raise Unreadable(unreadable(top, path, e))
                if ANTHROPIC.search(header_of(text)):
                    anth += 1
                else:
                    texts.append(text)
    return files, anth, texts


def read_inputs(layout, top, record, history, record_first_added=False, copy_sources=None, matcher=None):
    """Read each input of a run or of --check whole, before it runs, with the reader a run reads it with: record
    (the record --check checks, or the RECORD --record refreshes; None for a plain run) with rows_of, first-added.tsv
    with first_added_of (unless record_first_added: --record-first-added writes it), history (the history TSV, unless
    None) with history_of, the images' dune file and oft lint's lexer (LEXER) as UTF-8 text, and the proofs folder,
    which holds a .v file outside provenance, with proof_file_counts; then it loads the lexer (load_lexer), once its
    text reads; then, once the proofs folder reads and the lexer loads, each path ending in .v of another fuzz target
    that a file a run decides names (far_paths: one that cannot be read, a symbolic link among them, is refused) and,
    once each of them can be read, each .v file there, as UTF-8 text; and each other unit's made-from.tsv, and of its
    rows decided by score each copy and each source of a copy that a run reads (copies), as a run reads them; and the
    record of --copy-sources, copy_sources, unless None, with copy_sources_of, and the module of --publication-matcher,
    matcher, unless None, which it loads (load_matcher).  (the record's rows, or None; the two counts of
    proof_file_counts; the removed words of copy_sources_of, or None; the matcher's Refusals, or None; how many of the
    files proof_file_counts kept hold a comment of a program's instruction words in their first HEADER_LINES lines,
    PROGRAM), or Unreadable
    naming every input that is missing or cannot be read, and the lexer or the matcher when it does not load (an error
    raised or an exit made while it loads, or no callable tokens or refused), and why.
    Such an input is refused rather than left to fail a run: the refusal (REFUSED) names the input as what to fix; a
    named path of another fuzz target that cannot be read is refused rather than read as one where no file is, which
    would let the measure decide the file that names it, and --apply write another source's lines into it; and a copy
    in another unit, or its source, that is there and cannot be read is refused rather than read as no copy, which would
    leave a file written here that the copy decides."""
    problems = []

    def read(path, reader):
        try:
            return reader(path)
        except (OSError, ValueError) as e:   # UnicodeDecodeError is a ValueError
            problems.append(unreadable(top, path, e))

    rows = read(record, rows_of) if record else None
    if not record_first_added:
        read(os.path.join(top, layout.first_added), first_added_of)
    if history:
        read(history, history_of)
    read(os.path.join(top, layout.images_dune), text_of)
    files, anth, texts = 0, 0, []
    try:
        files, anth, texts = proof_file_counts(top, layout)
        if not files:
            problems.append("%s holds no .v file outside provenance/: this checkout does not hold the unit's proofs"
                            % layout.root_dir)
    except Unreadable as e:
        problems.append(str(e))
    loaded = False
    if read(os.path.join(top, LEXER), text_of) is not None:
        try:
            load_lexer(top)
            loaded = True
        except (Exception, SystemExit) as e:   # what the fixed block's load of this file catches
            why = "%s: %s" % (type(e).__name__, e) if str(e) else type(e).__name__
            problems.append("%s cannot be loaded: %s" % (LEXER, why))
    removed = read(copy_sources, lambda path: copy_sources_of(path, layout.root_dir)) if copy_sources else None
    refusals = None
    if matcher:
        try:
            refusals = load_matcher(matcher)
        except (Exception, SystemExit) as e:
            problems.append("the publication matcher %s cannot be loaded: %s" % (matcher, fault_of(e)))
    if files and loaded:   # files: the proofs folder read, and holds a .v file
        # which files of other fuzz targets a run reads, the lexer reads in the opening comments of the unit's files
        # (those proof_file_counts kept, the files a run can decide), so they are known only once those read and the
        # lexer loads; a named path that cannot be read is refused here with the other inputs, before any write, and
        # never read as a path where no file is
        try:
            far = far_paths(top, texts, layout.unit)
        except Unreadable as e:
            problems.append(str(e))
            far = []
        for k in far:
            read(os.path.join(top, new_layout(k)), text_of)
    # the copies in other units, keyed by the lines of code of the files a run can decide (those proof_file_counts
    # kept), as Unit reads them: a record, a copy or a source that is there and cannot be read is refused here
    try:
        copies(top, layout.unit, {copy_key(t) for t in texts})
    except Unreadable as e:
        problems.append(str(e))
    if problems:
        raise Unreadable("; ".join(problems))
    program = sum(1 for t in texts if PROGRAM.search(header_of(t)))
    return rows, files, anth, removed, refusals, program


# The counts the unit's build record (provenance/PROVENANCE.yaml and PROVENANCE.md beside the proofs) may state of its
# Rocq files, as build_record_counts reads them: `<N> of its <M> Rocq files` and `for the <N> files that carry
# Anthropic's licence header` (N the files with Anthropic's copyright line, M the .v files outside provenance/), and
# `except the <K> proof files whose first line says` (or `whose opening comments say`) `that they state or restate
# instruction words` (K the files whose first HEADER_LINES lines hold a comment of a program's instruction words,
# PROGRAM).  A record that states none of them is not read.
RECORD_FILES = ("provenance/PROVENANCE.yaml", "provenance/PROVENANCE.md")
RECORD_OF_ITS = re.compile(r"(\d+) of its (\d+) Rocq files")
RECORD_FOR = re.compile(r"for the (\d+) files that carry Anthropic's licence header")
RECORD_EXCEPT = re.compile(r"except the (\d+) proof files whose (?:first line says|opening comments say) that they "
                           r"state or restate instruction words")


def build_record_counts(layout, top, files, anth, program):
    """(stale, unread): each count of RECORD_OF_ITS, RECORD_FOR and RECORD_EXCEPT that the build record states and
    the tree at top does not hold (files, anth, program: read_inputs's counts), as `<file>:<line>: '<words>', the tree
    holds <n>`, and each record file that is there and cannot be read, as unreadable says; a record file that is not
    there states none.  A file's line breaks and runs of blanks read as one space."""
    stale, unread = [], []
    for rel in RECORD_FILES:
        try:
            raw = text_of(os.path.join(top, layout.root_dir, rel))
        except FileNotFoundError:
            continue
        except (OSError, ValueError) as e:   # UnicodeDecodeError is a ValueError
            unread.append(unreadable(top, os.path.join(top, layout.root_dir, rel), e))
            continue
        text = " ".join(raw.split())
        for m in RECORD_OF_ITS.finditer(text):
            if (int(m.group(1)), int(m.group(2))) != (anth, files):
                stale.append(f"{rel}:{line_of(raw, text, m.start())}: '{m.group(0)}', the tree holds {anth} of {files}")
        for m in RECORD_FOR.finditer(text):
            if int(m.group(1)) != anth:
                stale.append(f"{rel}:{line_of(raw, text, m.start())}: '{m.group(0)}', the tree holds {anth}")
        for m in RECORD_EXCEPT.finditer(text):
            if int(m.group(1)) != program:
                stale.append(f"{rel}:{line_of(raw, text, m.start())}: '{m.group(0)}', the tree holds {program}")
    return stale, unread


def line_of(raw, text, at):
    """The line of raw on which the word of text at offset at starts (text: raw with each run of blanks one space)."""
    return [n for n, line in enumerate(raw.split("\n"), 1) for _ in line.split()][text.count(" ", 0, at)]


def check(layout, top, record, history, copy_sources=None):
    """--check: 0 when the record's header and the rows of it that --check compares (regenerable) are, in order, the
    rows a run on the tree at top gives; 1 when they are not and the difference is not drift, printing the rows that
    differ, or when the record names a path twice, or when it holds a stamped row (`carries licence lines since ...`) of
    a file of the unit that carries no licence lines and that a run gives no row for (unfounded_stamp: the file lost the
    licence lines the row records, or the stamp was never true; --record refuses such a row as well), printing each such
    path, or, before any run, when a file of the unit's build record cannot be read (build_record_counts), and for no
    other cause; STALE_COUNT (7), before any run, when that record states a count of the unit's Rocq files that the
    tree does not hold, printing each with its file and line; DRIFT (3) when they are not and the difference is drift:
    every row that differs is one
    a run gives again (given_again), and none of them names a path that the record holds in a row that is not, printing
    the rows that differ and then a line that says `--record` brings the record up to date; DEFECT (5) for a defect of
    this generator's own code: a run exits DEFECT (it stopped on a Fault or another uncaught exception; its stderr,
    printed, holds the fault or the traceback), a run exits 0 and writes no OUT, a run's OUT is not UTF-8, or the two
    runs differ; 2 when it cannot decide, for a cause outside this code: a run cannot start or its OUT cannot be read
    (OSError), a run is killed by a signal, or a run exits non-zero otherwise (a refusal of its own); REFUSED, before
    any run, when an input is missing or cannot be read, or oft lint's lexer does not load or the record of
    --copy-sources, copy_sources, is not of its form (read_inputs), or when no .v file of the unit carries Anthropic's
    copyright line (the checkout does not hold the unit's proofs, or every file lost that line).  Each run is given
    copy_sources too, when there is one (generate).  It reads the runs' exit codes and OUT files, never the text of
    their stderr, which text of the tree (a path of left-bare.tsv, say) can shape.  An uncaught exception of the check
    itself exits DEFECT too (main)."""
    try:
        rows, files, anth, _removed, _refusals, program = read_inputs(layout, top, record, history,
                                                                      copy_sources=copy_sources)
    except Unreadable as e:
        print("made_from.py --check: refusing the check: %s" % e)
        return REFUSED
    if not anth:
        print("made_from.py --check: refusing the check: %s holds %d .v file(s) outside provenance and none with "
              "Anthropic's copyright line: this checkout does not hold the unit's proofs, or every file lost that "
              "line" % (layout.root_dir, files))
        return REFUSED
    stale, unread = build_record_counts(layout, top, files, anth, program)
    if unread:
        print(f"made_from.py --check: the build record of {layout.root_dir} cannot be checked: {'; '.join(unread)}")
        return 1
    if stale:
        print(f"made_from.py --check: the build record states counts of {layout.root_dir} that this tree does not "
              f"hold: {'; '.join(stale)}")
        return STALE_COUNT
    try:
        with tempfile.TemporaryDirectory(prefix="made_from-check-") as tmp:
            outs = [os.path.join(tmp, "run%d.tsv" % i) for i in (1, 2)]
            # at once: the check takes one run's time
            procs = [generate(layout, top, history, out, *([copy_sources] if copy_sources else [])) for out in outs]
            ends = [proc.communicate()[1] for proc in procs]
            for out, proc, err in zip(outs, procs, ends):   # a defect of this code first: the check fails closed
                if proc.returncode == DEFECT:
                    print("made_from.py --check: a run stopped on a defect of this generator, which is what to fix "
                          "(it exited %d; its stderr follows):\n%s" % (DEFECT, err.strip()))
                    return DEFECT
                if not proc.returncode and not os.path.isfile(out):
                    print("made_from.py --check: a run exited 0 and wrote no OUT, a defect of this generator, which is "
                          "what to fix; its stderr:\n%s" % err.strip())
                    return DEFECT
            for proc, err in zip(procs, ends):
                if proc.returncode:
                    print("made_from.py --check: cannot decide: a run %s:\n%s"
                          % ("was killed by signal %d" % -proc.returncode if proc.returncode < 0
                             else "exited %d" % proc.returncode, err.strip()))
                    return 2
            try:
                runs = [rows_of(out) for out in outs]
            except UnicodeDecodeError as e:   # an OUT this generator wrote
                print("made_from.py --check: a run wrote an OUT that is not UTF-8, a defect of this generator, which "
                      "is what to fix: %s" % e)
                return DEFECT
    except OSError as e:   # a run that cannot start, or whose OUT cannot be read
        print("made_from.py --check: cannot decide: a run cannot start, or its OUT cannot be read: %s" % e)
        return 2
    if runs[0] != runs[1]:
        print("made_from.py --check: its two runs on the same tree differ, a defect of this generator, which is what "
              "to fix; the rows that differ (`-` the first run's, `+` the second's):")
        print("".join("%s %s\n" % d for d in differing(runs[0], runs[1])), end="")
        return DEFECT
    shown = os.path.relpath(record, top)
    # a record naming a path twice: the rows a run gives again can hold the run's row for a file beside a row of
    # its own that no run gives, which reads as a match while the record says two things about one file
    twice = sorted(p for p, n in collections.Counter(r.split("\t")[0] for r in rows[1:]).items() if n > 1)
    if twice:
        print("made_from.py --check: %s names %s twice: a record says one thing about each file of the unit"
              % (shown, ", ".join(twice)))
        return 1
    # a stamped row says its file carries licence lines (STAMPED), and --check compares none, so a stamped row that says
    # what is not so (unfounded_stamp) is read here.  It has one of two causes, as the `back` refusal of --record names
    # them: its file has lost the licence lines the row records and was left in a shape no run decides (give the file
    # those lines back), or the stamp was never true, as an earlier --record wrote such rows for files that took no
    # licence lines (take the row out of the record by hand).  --record refuses such a row too (decide: unfounded).  A
    # stamped row of a file a run decides is left to the rows below: the run's row for it is for a path the record holds
    # in a row a run does not give again, which is 1, not drift
    stamped = [r for r in rows[1:] if not regenerable(r) and r.split("\t")[6].startswith(STAMPED)]
    if stamped:   # the unit's files are walked, and the stamped ones read, only when a row is stamped
        paths, base = set(unit_paths(top, layout)), os.path.join(top, layout.root_dir)
        stamped_texts = {p: text_of(os.path.join(base, p)) for p in (r.split("\t")[0] for r in stamped) if p in paths}
        decided = {r.split("\t")[0] for r in runs[0][1:]}
        unfounded = sorted(r.split("\t")[0] for r in stamped if unfounded_stamp(r, stamped_texts, decided))
        if unfounded:
            print("made_from.py --check: %s holds stamped rows (`%s ...`) of files of the unit that carry no licence "
                  "lines (no copyright line and no SPDX tag in their first %d lines) and that a run does not decide: "
                  "%s.  Either such a file has lost the licence lines its stamped row records and was left in a "
                  "shape no run decides: give it those licence lines back.  Or its stamp was never true (an earlier "
                  "--record stamped a file that took no licence lines): take that row out of the record by hand, "
                  "since a bare file has no licence lines to lose.  `made_from.py --record` refuses such a row too"
                  % (shown, STAMPED, HEADER_LINES, ", ".join(unfounded)))
            return 1
    have = rows[:1] + [r for r in rows[1:] if regenerable(r)]   # the header, then the rows --check compares
    diff = differing(have, runs[0])
    if not diff:
        print("made_from.py --check: %s matches: its %d rows that a run gives again are the run's rows (its other "
              "%d rows are not ones a run gives again -- files that carry licence lines, and files no longer in "
              "the unit -- and are not compared)"
              % (shown, len(have) - 1, len(rows) - len(have)))
        return 0
    print("made_from.py --check: %s is not what this generator gives on this tree; the rows that differ (`-` the "
          "record has it there, `+` the generator gives it there; a row under both is in the record at another "
          "place):" % shown)
    print("".join("%s %s\n" % d for d in diff), end="")
    # a run gives a row of a decision --apply carries out wherever the file does not carry what that decision gives
    # it, and three different things look like that: the file was added or newly decided since the record was made
    # and never got it, it lost it, or the decision is wrong about the file.  The check cannot tell them apart, so it
    # names all three instead of sending the reader to --apply.
    unapplied = [r.split("\t")[0] for s, r in diff if s == "+" and r != HEADER and not regenerable(r)]
    if unapplied:
        print("of these, the `+` rows of %s are decisions --apply carries out, and those files do not carry what "
              "the decision gives them. Either the file never got it (added or newly decided since the record), or "
              "it lost it, or the decision is wrong about the file: read each row's decision and its source before "
              "running --apply, which would write what the decision gives each file." % ", ".join(unapplied))
    # drift: every row that differs is one a run gives again, and none of them is for a file that the record holds in a
    # row of another kind.  --record refuses a run that decides again a file of a row --apply carried out, and one of a
    # stamped row unless left-bare.tsv declares the file ("Refreshing the record").  A row of fewer than 7 columns is no
    # row this generator writes.  A difference with a row of either kind is 1
    other = {r.split("\t")[0] for r in rows[1:] if not given_again(r)}
    if all(given_again(r) and r.split("\t")[0] not in other for _sign, r in diff):
        print("made_from.py --check: every row that differs is one a run gives again, for a file that the record "
              "holds in no row of another kind: `made_from.py --record` brings the record up to date")
        return DRIFT
    return 1


NAMED = "made from (named origin)"   # the decision of a file made from the origin it names (licensed_in_order)
# the decision of a file made from its best source by a copy in another unit, which it names by its unit, <p>/<h>, and
# its path there (licensed_in_order's by_copy; the module docstring, "Copies in other units")
COPY_IN = "made from (copy in proofs/%s/%s)"
# licensed_in_order decides again, when a file joins the licensed files, only the undecided files that hold a hash of
# it that is not base (the rule reads no source that holds none: top_source, longest_run) or whose history row or
# named origin names it.
# False decides every undecided file again at each step: the same rows, more slowly, the run to compare it with.
SHORTCUT = True


def licensed_in_order(u, files, layout, bare, history, born, shortcut, removed=None, refusals=None):
    """Decide the files a run decides (files, a list in any order, read in that order and never sorted: the result
    does not depend on it, every choice is made by numbers and paths), one file at a time, the strongest first:

    1. The licensed files, A, start as those with Anthropic's copyright line before the run (u.anthropic, after the
       tag pass), each with the licence lines it gives a file made from it (source_licence).  Apart from A, each origin
       of another fuzz target that a file names (named_origins: it carries Anthropic's copyright line before the run)
       has its licence lines too (far, keyed by its Far: A, keyed by the unit's paths, can hold a file spelled alike,
       which is another file): a file takes it as it takes an origin in A, and it never joins A, so it is a source for
       no other file and no file waits for it.
    2. Cascade, until nothing changes, over the undecided files not left bare (bare), each by its claim (claim): a file
       whose history row (history) waits and names a file of A is `made from (history)`; a file whose history row's
       wait failed (4) and that names no origin is `made from (history)` when A holds its history source; a file with
       no history row whose named origin (named_origins) is in A, or is of another fuzz target, is `made from (named
       origin)`.  A file whose history row's wait failed and that names an origin is deferred (deferred): when no other
       file is left to join, each deferred file is decided against that one A (either), by its history source when A
       holds it, else by its named origin when A holds it (or it is of another fuzz target), and the cascade goes on
       with the files that name the files decided.  Each file decided joins A; a deferred file that neither source
       decides stays undecided.
    3. Rule: each undecided file open to the rule (no named origin it waits for, not left bare, no history row that
       waits) takes the rule's decision (top_source, then longest_run) against the files of A that the age test (born)
       lets be its source.  Of those it finds `made from`, the one with the largest held_distinctive, then the largest
       held, then the first path, joins A with that decision.  Back to 2.  When it finds none, every file open to the
       rule that it finds written here or borderline and that takes the decision of a copy in another unit (by_copy:
       its best source is in A, and a copy of u.copies has its lines of code and a source with that source's) is
       decided at once, all against this one A, each row read before any of them joins: each is made from its best
       source, `made from (copy in proofs/<p>/<h>/<path>)` with the rule's counts, and they all join A.  Back to 2.
    4. Stall: when 3 finds neither, each history row that still waits fails: 2 decides its file as one whose wait
       failed, and a file that names no origin is open to the rule as well; back to 2.  When none waits, each file not
       decided that waits for its named origin stops waiting for it when the origin is a tagged file (one that --apply
       gives the MIT tag, after which it names no origin), or when the file is on a cycle of named origins
       (named_origins: the first file of a cycle that joins A cannot take its origin) of which A holds no file and no
       file is tagged (may_stop): one not left bare is open to the rule, and 2 still decides it if its origin, or its
       history source, joins A while it is undecided; one left bare takes at the end what 5 gives it.  A file of a
       cycle waits again once A holds a file of its cycle.  Back to 3.  When there is none, the run ends.
    5. End: each file still undecided takes its history source when the final A holds it, else its named origin when
       the final A holds it (either; only a file left bare, which 2 passes over, can have one of them in A then, and
       its history row's wait can stand to the end, since a file left bare never stalls); its history decision names
       no origin that is a tagged file the final A does not hold, since --apply gives that the MIT tag.  Else each
       file that waits for no origin takes the rule's decision against the final A (written here, or borderline); a
       file whose named origin is not in A and that still waits for it takes its origin's decision (the origin
       decided first), with its own counts and best source, and the origin's reason when that is a `left bare` one (a
       `left bare` one is plain `left bare` for a tagged file, which --apply gives the MIT tag); a file left bare
       takes `left bare`, or `left bare (overrules <what 2 to 5 give it>)`, against the final A, and never joins A.

    A file joins A with a source already in A and is not decided again, so no chain of sources returns to a file of
    the chain, and each ends at a file with Anthropic's lines before the run; a file a copy decides keeps that decision.
    An undecided file that is not deferred has at most one claim at any moment, the deferred files are decided together
    against one A, and so are the files that copies decide at a fixpoint of the rule (two files with one copy are each
    made from their own best source, never from each other), so no decision depends on the order of the files.
    shortcut: SHORTCUT.  removed: the removed and replaced words of --copy-sources ({file: ([(kind, word)], [(kind,
    word, replacement)])}: copy_sources_of), with which a file's licence lines taken from its source are read
    (carried); refusals: the Refusals of --apply's --publication-matcher, which check those lines and the `made from`
    line.  Each None without its option.
    (result {file: (held, held_distinctive, lines of code, share, source, decision)}, taken {file made from: the licence
    lines written at its top, its `made from` line last when it takes one}, written {file made from: its text as
    written}, reasons {file: the reason of left-bare.tsv its line carries}, sentences {file made from that takes a
    `made from` line: that line}, (files licensed by named origin, by history, by the rule, by a copy in another unit,
    steps))."""
    older = lambda q, p: not (q in born and p in born and born[q] > born[p])   # the rule's age test
    origins, cycle = named_origins(u, files)
    lic = {q: source_licence(u.files[q]) for q in sorted(u.anthropic)}   # A: each file's lines, copied whole
    # the origins of other fuzz targets, kept apart from A: what a file made from one takes (Unit.far).  Each is a Far,
    # and a file of the unit can be spelled as one, so they are told from the unit's by their type, not by u.files
    far = {o: source_licence(u.far[o]) for o in sorted({o for o in origins.values() if isinstance(o, Far)})}
    result, taken, written, reasons, sentences, ruled, failed = {}, {}, {}, {}, {}, {}, set()
    counts = collections.Counter()
    waiters = collections.defaultdict(list)   # a file -> the files whose history row or named origin names it
    near = collections.defaultdict(list)      # a hash that is not base -> the files to decide that hold it (shortcut)
    holders = collections.defaultdict(list)   # a hash that is not base -> the files of A that hold it, as they joined
    released = set()   # the files that stopped waiting for an origin not in A, a tagged one or one of a cycle (step 4)
    # A's index, kept only at the hashes that are not base of the files to decide (wanted): the rule reads it at those
    # alone (top_source, longest_run), and a file that joins A is one of those files, so an entry at another hash of a
    # file of A would never be read.  Unit.base, which nonbase reads, counts the base over every file of the unit
    wanted = {h for p in files for h in u.nonbase(p)}
    for q in sorted(lic):
        for h in u.hashes(q) & wanted:
            holders[h].append(q)
    for p in files:
        for source in (history.get(p), origins.get(p)):
            # a file of another fuzz target never joins A, so no file waits for it; kept here, it would be woken by a
            # file of the unit spelled alike that joins A
            if source is not None and not isinstance(source, Far):
                waiters[source].append(p)
        if shortcut:
            for h in u.nonbase(p):
                near[h].append(p)

    def top_source(p):
        """(held, held_distinctive, source): p's best source among the files of A that its age test lets be its source,
        the one that holds the most of p's hashes that are not base (held_distinctive); on a tie the most of its hashes
        (held, base ones included), then the twin's X.v, then the file of the same name, then path order.  (0, 0, None)
        when none holds MIN_F of them.  Only the files of A that hold such a hash are read (holders)."""
        shared = collections.Counter(q for h in u.nonbase(p) for q in holders.get(h, ()))
        top = max((n for q, n in shared.items() if older(q, p)), default=0)
        if top < MIN_F:
            return 0, 0, None
        tied = [q for q, n in sorted(shared.items()) if n == top and older(q, p)]
        held = {q: len(u.hashes(p) & u.hashes(q)) for q in tied}
        most = max(held.values())
        ties = [q for q in tied if held[q] == most]
        twin, name = twin_of(p, ties), p.rsplit("/", 1)[-1]
        return most, top, twin or next((q for q in ties if q.rsplit("/", 1)[-1] == name), ties[0])

    def longest_run(p):
        """(N, source): the largest N of a run of p's sequence (its fingerprints that are not base, in position order:
        Unit.sequence) against a file of A that its age test lets be its source, and that file, the first path of those
        with the largest; (0, None) when none reaches RUN_F.  A run is a series of entries in a row whose hashes the
        file holds, as long as it goes, and its N the number of distinct hashes among them: a hash repeated in a row
        counts once, so one hash in a row is a run of 1, as a file that repeats one run of tokens is no copy of a source
        that holds it."""
        seq = u.sequence(p)
        at = collections.defaultdict(list)   # a file of A -> the positions of p's sequence whose hashes it holds
        for i, h in enumerate(seq):
            for q in holders.get(h, ()):
                at[q].append(i)
        out = (0, None)
        for q in sorted(at):
            if not older(q, p):
                continue
            top, run = 0, set()
            for j, i in enumerate(at[q]):
                if not (j and at[q][j - 1] == i - 1):
                    run.clear()   # a position that does not follow the one before it starts a run
                run.add(seq[i])
                top = max(top, len(run))
            if top > out[0]:
                out = (top, q)
        return out if out[0] >= RUN_F else (0, None)

    def rule(p):
        """The rule's decision for p against the files of A its age test lets be its source, kept until a file that
        holds a hash of p that is not base joins A: no other file can be its best source or the source of its run."""
        if p in ruled:
            return ruled[p]
        held, distinctive, q = top_source(p)
        mine = len(u.nonbase(p))
        share = distinctive / mine if mine else 0.0
        if q and distinctive >= HELD_F:
            decision = "made from (block)"
        elif q and share >= SHARE:
            decision = "made from (share)"
        else:
            run, rq = longest_run(p)
            if rq:
                ruled[p] = against(p, rq, "made from (run of %d)" % run)
                return ruled[p]
            decision = ("borderline: written here" if q and (share >= BORDER or distinctive >= HELD_F // 2)
                        else "written here")
        ruled[p] = (held, distinctive, u.lines_of_code(p), share, q, decision)
        return ruled[p]

    def against(p, q, decision):
        """The row of p made from q with decision, held, held_distinctive and share counted against q whatever their
        size: q is the source its history row or its named origin gives (no score, no age test; an origin of another
        fuzz target among them, measured as a file of the unit is: Unit.far), or the source of a run."""
        mine, theirs = u.nonbase(p), u.hashes(q)
        distinctive = sum(1 for h in mine if h in theirs)
        return (len(u.hashes(p) & theirs), distinctive, u.lines_of_code(p), distinctive / len(mine) if mine else 0.0, q,
                decision)

    def by_history(p):
        """The decision of p made from its history source: it names p's origin too when that is another file.  The
        source of a history row is a path of the unit, so an origin of another fuzz target spelled as it is (Far) is
        another file."""
        o = origins.get(p)
        same = o is None or (not isinstance(o, Far) and o == history[p])
        return "made from (history)" if same else "made from (history; it names %s)" % o

    def by_copy(p):
        """The row of p, a file open to the rule at its fixpoint, made from its best source by a copy in another unit
        (the module docstring, "Copies in other units"), or None.  The rule finds p written here or borderline against
        A, its best source q, which its row names, is a file of A (one with Anthropic's copyright line in its first
        HEADER_LINES lines before the run, u.anthropic, or one the run licensed, whose text as written holds that line
        there), and a copy in another unit has p's lines of code and a source with q's (u.copies, code_key).  The row
        keeps the rule's counts and source, and names the first such copy in the order of the string <p>/<h> of its
        unit, then of its path, the order u.copies keeps.  A row of this decision is no copy for any file (RULE).  Where
        the loop calls it, the rule's fixpoint, the rule finds no file open to it made from a source, so the test that
        its row is written here or borderline always holds there: it is kept so that this states R7 on its own.  A best
        source that is not in A, or none (None, which is in no A), fails (c)."""
        row, mine = rule(p), u.copies.get(u.code_key(p), ())
        q = row[4]
        if not mine or row[5] not in REGENERABLE or q not in lic:
            return None
        theirs = u.code_key(q)
        for unit, path, source in mine:
            if source == theirs:
                return row[:5] + (COPY_IN % (unit, path),)
        return None

    def join(p, row):
        """p is decided made from the source of row and joins A; the files whose history row or origin names it."""
        result[p] = row
        q = row[4]
        lines = far[q] if isinstance(q, Far) else lic[q]   # an origin of another fuzz target, or a file of A
        # the file's own `Modified by` lines, wherever they stand among its opening comments, go under the lines it
        # takes (own_and_rest), and one that is exactly a comment of those lines is not written again; its other
        # comments and its code stay as they are, below
        own, rest = own_and_rest(u.files[p])
        apart = [x for x in own if x not in lines]
        lines, own = taken_lines(lines, own, removed.get(p) if removed else None)
        if refusals is not None:
            for x in lines:
                refusals.check(p, x)
        taken[p] = lines + own
        # then the one `made from` line: a file made from a file of A by the rule or its history row takes the line of
        # that source; one made from its named origin in the unit takes none (Named origins); one made from its named
        # origin in another fuzz target takes the line far_sentence gives, when it gives one: when its code differs from
        # the origin's and no `Modified by` comment of the file's own names the origin after `copied from` or `Relocated
        # from`.  far_sentence reads the file's own lines that the origin's lines do not hold, as they were before
        # carried, so that a line of the origin's own that names the origin, which the file takes and may carry too,
        # holds nothing back, and an own line that carried puts in the place of one of the origin's lines counts as
        # the file's, with the record as without it
        if row[5] != NAMED:
            n, mm, k, kinds = u.describe(p, q)
            said = sentence("%s/%s" % (layout.logical, q), kinds, n, mm, k)
        else:
            said = far_sentence(u, p, q, apart) if isinstance(q, Far) else None
        if said is not None:
            if refusals is not None:
                refusals.check(p, said)
            taken[p].append(said)
            sentences[p] = said
        written[p] = "\n".join(taken[p]) + "\n" + rest
        # what p gives a file made from it: the licence comments among the opening comments of p as it is written
        # (source_licence), the rule of a source this run does not write.  taken[p] alone would leave out a licence
        # comment of p's body other than its own `Modified by` lines, a copyright or a tag below a note or line 10
        lic[p] = source_licence(written[p])
        for h in u.nonbase(p):   # p is a candidate source of each file that holds a hash of it that is not base
            holders[h].append(p)
        if shortcut:
            for h in u.nonbase(p):
                for x in near.get(h, ()):
                    ruled.pop(x, None)
        else:
            ruled.clear()
        return waiters.get(p, [])

    def waits(p):
        """p's history row holds it back: p has one, and its wait has not failed at a stall (step 4).  A file left bare
        never stalls, so its wait can stand to the end, where either reads its history row as for any file (step 5)."""
        return p in history and p not in failed

    def may_stop(p):
        """p may stop waiting for its named origin at a stall (step 4): the origin is a tagged file, which --apply gives
        the MIT tag when A does not hold it, or p is on a cycle of named origins of which A holds no file and no file
        is tagged, which --apply leaves a cycle.  A run on the output of --apply then reads no origin of p, or the
        same cycle.  Once A holds a file of p's cycle, that run finds no cycle there, so p waits again."""
        if tagged(u.files[origins[p]]):
            return True
        return p in cycle and not any(q in lic or tagged(u.files[q]) for q in cycle[p])

    def licensed(o):
        """The origin o carries Anthropic's lines: an origin of another fuzz target (far, a Far), which carried them
        before the run and never joins A, or a file of A; never the one for the other, though spelled alike."""
        return o in far if isinstance(o, Far) else o in lic

    def waits_for_origin(p):
        """p names an origin that is not licensed, and has not stopped waiting for it at a stall, or waits again
        (may_stop, step 4)."""
        return p in origins and not licensed(origins[p]) and not (p in released and may_stop(p))

    def open_to_rule(p):
        """p is open to the rule (step 3): undecided, not left bare, waiting for no named origin, and with no history
        row that waits."""
        return p not in result and p not in bare and not waits_for_origin(p) and not waits(p)

    def deferred(p):
        """p's history row's wait failed and p names an origin: a cascade defers p until no other file is left to
        join, and either then decides it (step 2)."""
        return p in failed and p in origins

    def either(p):
        """(source, decision) of p's history row when A holds its source, else of p's named origin when it is licensed,
        else None.  Its three callers: claim, for a file not deferred, unless its history row waits for a source that
        A does not hold (claim relies on this order, history first: a row that waits decides its file once A holds its
        source, whatever its named origin); cascade, for each deferred file (step 2); and given, for a file still
        undecided at the end (step 5)."""
        if history.get(p) in lic:
            return history[p], by_history(p)
        return (origins[p], NAMED) if licensed(origins.get(p)) else None

    def claim(p):
        """(source, decision) that decides p, a file not deferred, in a cascade against A, or None: while p's history
        row waits, it alone can decide p, when A holds its source; once its wait failed (p names no origin, or it would
        be deferred), the history row decides p when A holds its source, even when that joins A later; and a file with
        no history row is decided by its named origin when A holds it.  So each file not deferred has at most one
        claim at any moment, and none depends on the order of the files."""
        return None if waits(p) and history[p] not in lic else either(p)

    def take(p, c):
        """p joins A by its history row or its named origin, c (source, decision); the files that name p."""
        counts["named origin" if c[1] == NAMED else "history"] += 1
        return join(p, against(p, *c))

    def cascade(todo):
        """Step 2 from the files of todo: each file not deferred joins A by its claim, and the files that name it are
        read next; each deferred file read is set aside (deferred_now) until no other file is left, and then the files
        set aside are decided against that one A (either), all before any of them joins, and the files that name those
        that join are read next."""
        todo, deferred_now = collections.deque(todo), set()
        while todo or deferred_now:
            while todo:
                p = todo.popleft()
                if p in result or p in bare:
                    continue
                if deferred(p):
                    deferred_now.add(p)
                    continue
                c = claim(p)
                if c:
                    todo.extend(take(p, c))
            decided = [(p, either(p)) for p in sorted(deferred_now)]   # one A for all of them
            deferred_now.clear()
            for p, c in decided:
                if c:
                    todo.extend(take(p, c))

    cascade(files)
    steps = 0
    while True:
        steps += 1
        pick = None
        for p in files:
            if not open_to_rule(p):
                continue
            row = rule(p)
            if row[5].startswith("made from") and (pick is None or (-row[1], -row[0], p) < pick[0]):
                pick = ((-row[1], -row[0], p), row)
        if pick:
            counts["rule"] += 1
            cascade(join(pick[0][2], pick[1]))
            continue
        # the rule's fixpoint: every file open to it that a copy in another unit decides (by_copy), each row read
        # against this one A before any of them joins, so that two files with one copy are each made from their own
        # best source and not from each other, and no order of the files changes a row; then they all join A, and the
        # rule may find other files made from them.  A file decided so is not decided again
        copied = [(p, row) for p, row in ((p, by_copy(p)) for p in files if open_to_rule(p)) if row]
        if copied:
            counts["copy"] += len(copied)
            cascade([x for p, row in copied for x in join(p, row)])
            continue
        stalled = [p for p in files if p not in result and p not in bare and waits(p)]
        if stalled:
            failed.update(stalled)
            cascade(stalled)
            continue
        # an origin that carries Anthropic's tag alone and that A does not hold is one --apply gives the MIT tag, and
        # a run on that output reads no origin there: the file is open to the rule now, unless it is left bare, as it
        # is then where a run still decides it.  And the first file of a cycle of named origins that joins A cannot
        # take its origin: while A holds no file of a cycle, and no file of it is tagged, those of its files not left
        # bare are open to the rule, and when the run licenses one of them, the others wait again, and the file that
        # names it takes it, so that a run on the output of --apply (where that file carries Anthropic's lines, and the
        # cycle is gone) gives each file of the cycle that it still decides the same row (may_stop)
        freed = [p for p in files if p not in result and waits_for_origin(p) and may_stop(p)]
        if not freed:
            break
        released.update(freed)

    def given(p):
        """What steps 2 to 5 give p against the final A, and the reason of left-bare.tsv its line carries, if any."""
        c = either(p)
        o = origins.get(p)
        if c and o is not None and not licensed(o) and tagged(u.files[o]):
            # a history row decides p, and its origin is a tagged file that A does not hold: --apply gives that the
            # MIT tag, after which p names no origin, so the decision names none either
            c = c[0], "made from (history)"
        if c:
            return against(p, *c), None
        if not waits_for_origin(p):
            return rule(p), None
        # the origin's own decision, which holds no tag suffix (the rows add it, for the file's own tag); a `left bare`
        # one is plain `left bare` for a tagged file, whose row then gives no decision that --check compares, since
        # --apply gives the file the MIT tag
        decision = result[o][5]
        if decision.startswith(LEFT_BARE) and tagged(u.files[p]):
            decision = LEFT_BARE
        return rule(p)[:5] + (decision,), reasons.get(o) if decision.startswith(LEFT_BARE) else None

    for p in files:
        # an origin is decided before the files that name it: each chain of named origins ends at a file that waits for
        # no origin.  On a cycle of which A holds a file, that is the file that names it; on a cycle with a tagged
        # file, the file that names that one, which stopped waiting at a stall; on any other, each file (may_stop).  A
        # chain that returns to a file of it, which this walk would follow for ever, is a fault of this code: the run
        # stops there with a Fault that names the chain, and exits DEFECT, 5 (main)
        chain, x = [], p
        while x not in result:
            if x in chain:
                raise Fault("at the end of the run, the chain of named origins %s returns to %s, a file of it: no file "
                            "of its cycle stopped waiting for its origin at a stall (licensed_in_order: may_stop, "
                            "released, waits_for_origin)" % (" -> ".join(chain), x))
            chain.append(x)
            if not waits_for_origin(x):
                break
            x = origins[x]
        for x in reversed(chain):
            row, reason = given(x)
            if x in bare:
                # a file left bare on purpose takes no licence lines, so it is no source for another file either: its
                # row says what the run would give it and that the declaration overrules it
                d = row[5]
                left = LEFT_BARE if d in REGENERABLE or d.startswith(LEFT_BARE) else "%s (overrules %s)" % (
                    LEFT_BARE, d)
                row, reason = row[:5] + (left,), bare[x]
            result[x] = row
            if reason is not None:
                reasons[x] = reason
    return (result, taken, written, reasons, sentences,
            (counts["named origin"], counts["history"], counts["rule"], counts["copy"], steps))


def to_decide(u):
    """The tag pass, then the files a run decides.  The tag pass: in each file with Anthropic's copyright line,
    Anthropic's tag in the earlier bundle's form, `Apache-2.0`, becomes the final package's `Apache-2.0 OR MIT` (the
    release carries the final package), written into u.files; nothing else of the file changes.  The files decided
    are then those of u.files with no licence lines (headerless), with Anthropic's tag alone (tagged), with `Modified
    by` lines alone (modified_only), or that name a path in another fuzz target (names_another): those decides takes.
    ({file the tag pass rewrites: its text}, the files to decide in path order)."""
    line2 = {}
    for p in sorted(u.anthropic):
        lic, body = licence_lines(u.files[p])
        if BUNDLE_TAG in lic:
            line2[p] = u.files[p] = "\n".join([APACHE_TAG if x == BUNDLE_TAG else x for x in lic] + [body])
    return line2, sorted(p for p, t in u.files.items() if decides(t, u.unit))


def decide(layout, args):
    """A run: decide the unit's files on the tree at args.top, refuse what must not be written, then write OUT (and,
    with --apply, the files).  Its inputs are read first (read_inputs; --record's RECORD among them) and oft lint's
    lexer loaded, and an input that is missing or cannot be read, or a lexer that does not load, is refused with exit
    REFUSED.  Every refusal is decided before OUT or a .v file is written (--record-first-added writes first-added.tsv
    first)."""
    try:
        # the rows of the record --record refreshes; None without --record
        record_rows, _files, _anth, removed, refusals, _program = read_inputs(
            layout, args.top, args.out if args.record else None, args.history, args.record_first_added,
            args.copy_sources, args.publication_matcher)
    except Unreadable as e:
        print("made_from.py: refusing the run: %s" % e, file=sys.stderr)
        sys.exit(REFUSED)
    u = Unit(args.top, layout)
    original = dict(u.files)
    if args.record_first_added:
        git_born = first_added_git(args.top, layout)
        missing = sorted(p for p in u.files if p not in git_born)
        if missing:
            sys.exit("made_from.py: no commit adds %s" % " ".join(missing[:5]))
        with open(os.path.join(args.top, layout.first_added), "w", encoding="utf-8") as f:
            f.write("path\tfirst_added_commit_time\n")
            f.write("".join("%s\t%d\n" % (p, git_born[p]) for p in sorted(u.files)))
    line2, heads = to_decide(u)
    history = history_of(args.history) if args.history else {}
    bare = left_bare(args.top, u.files, layout)   # the files this unit declares carry no licence lines on purpose
    born = first_added(args.top, layout)
    # every file's hashes now, in a pool for a large unit, and the decision then reads them as it would compute them:
    # a run that decides a file reads the hashes of every file (Unit.base), and one that decides none reads only those
    # of Anthropic's files (licensed_in_order), as it reads them
    if heads:
        u.measure_all(processes())
    result, taken, written, reasons, sentences, (by_origin, by_history, by_rule, by_copy, steps) = licensed_in_order(
        u, heads, layout, bare, history, born, SHORTCUT, removed, refusals)
    print("licensed in this run, one file at a time: %d by named origin, %d by history, %d by the rule, %d by a copy "
          "in another unit (those of one step at once), in %d step(s)" % (by_origin, by_history, by_rule, by_copy,
                                                                           steps), file=sys.stderr)
    rows, writes, bad = [], {}, []
    for p in heads:
        held, distinctive, m, share, q, decision = result[p]
        lead, body = licence_comments(u.files[p])   # its own licence comments, and the rest: a headerless file whole
        # the reason its row of left-bare.tsv gives, for a file left bare (nothing is written to it: it is headerless,
        # and its decision is no `made from`) or for the origin left bare whose decision the file takes
        line = reasons.get(p, "")
        if decision.startswith("made from"):
            # the one `made from` line the file takes (licensed_in_order's join), or `-` for a file made from its named
            # origin that takes none: one of the unit, or one of another fuzz target that far_sentence gives none
            line = sentences.get(p, "-")
            new = written[p]
            # lint reads the copyright and the tag in the first HEADER_LINES lines of the file as written (a comment
            # of several lines counts each of its lines); `Modified by` lines may go on below, a source's among them
            # (source_licence takes them with no bound of lines).  The lines taken hold Anthropic's copyright line, or
            # the file would be written as one this generator still decides
            tags = [n for n, x in zip(lines_of(taken[p]), taken[p]) if not x.startswith("(* Modified by ")]
            if (code_lines(new) != code_lines(body) or (tags and tags[-1] >= HEADER_LINES)
                    or not any(ANTHROPIC.search(x) for x in taken[p] if not x.startswith("(* Modified by "))):
                bad.append(p)
            writes[p] = new
        elif tagged(u.files[p]):
            writes[p] = "\n".join([MIT_TAG] + lead[1:] + [body])   # written here: the repository's MIT
            decision += " (Apache-2.0 OR MIT tag becomes MIT)"
        rows.append((p, held, distinctive, m, "%.3f" % share, q or "-", decision, line))
    for p, new in line2.items():
        writes[p] = new
        rows.append((p, "-", "-", "-", "-", "-", "Anthropic-licensed: tag Apache-2.0 becomes Apache-2.0 OR MIT", ""))
    given = ["\t".join(str(x) for x in r) for r in rows]
    # every file written keeps its lines of code, read over the whole file (comments nest)
    bad += [p for p, new in writes.items() if code_lines(new) != code_lines(original[p]) and p not in bad]
    # no file is written whose comments or string literals do not close, by lint's own lexer: such a file is found
    # otherwise only when a build reaches it ("Unterminated comment"), long after the licence commit
    open_at = {p: unclosed(new) for p, new in writes.items()}
    unbalanced = sorted(p for p, what in open_at.items() if what)
    if unbalanced:
        sys.exit("made_from.py: refusing to write a file with an unclosed %s, by oft lint's lexer (%s): %s"
                 % (" or ".join(sorted({open_at[p] for p in unbalanced})), LEXER, " ".join(unbalanced)))
    if bad:
        sys.exit("made_from.py: the licence lines would change the code of, or not fit in the first %d lines of, or "
                 "hold no Anthropic copyright line for: %s" % (HEADER_LINES, " ".join(bad)))
    if refusals is not None and refusals.refused:
        sys.exit("made_from.py: refusing to write a line with words that the publication matcher %s refuses: %s"
                 % (refusals.path, "; ".join("%s takes %s: %s" % r for r in refusals.refused)))
    if args.record:
        # A run gives a row only for the files it decides, so its rows are not the record.  A refresh keeps the rows of
        # the record that no run gives again -- what --apply wrote, and what some other change stamped since -- for the
        # files this run gives no row for, and takes this run's rows, all in path order.  Keeping the stamped rows is
        # what lets a licence line that goes missing later be seen: without them the record would forget that it ever
        # decided the file.
        # A file of the unit that this run does not decide: the row of a decision a run gives again is stamped when the
        # file carries licence lines, and goes when it carries none (the comment above STAMPED says why); a stamped row
        # of a file that carries none is refused below (unfounded).
        # A file deleted from the unit: the row of a decision --apply carried out stays, because it records what the
        # repository did to that file and nothing in the tree can say it again, while the row of a decision a run
        # gives again goes, because the file is not there to decide.  So a file deleted and then written again at
        # the same path meets the refusal below, and its author says in left-bare.tsv what the new file is.
        old = record_rows[1:]
        kept = []
        for r in old:
            cols = r.split("\t")
            p = cols[0]
            if not regenerable(r):
                kept.append(r)                     # --apply wrote it, or an earlier refresh found it stamped
            elif len(cols) > 6 and p not in result and p in u.files and carries_licence_lines(u.files[p]):
                cols[6] = "%s (was: %s)" % (STAMPED, cols[6])   # decided then, not decided now: it took lines since
                kept.append("\t".join(cols))
        held_back = {r.split("\t")[0] for r in kept}
        # the rows of what --apply carried out, apart from those an earlier refresh found stamped since: a
        # declaration retires the second, because such a row is this generator's own observation, and must not
        # retire the first, because that row records what this repository did to the file
        applied = {r.split("\t")[0] for r in kept if not r.split("\t")[6].startswith(STAMPED)}
        # The refusals of --record.  Each exits 1 and writes nothing, and the first that applies is the one a run gives.
        # A kept row (held_back) is an applied row, what --apply wrote (`made from ...`, the MIT tag, the tag pass:
        # applied), or a stamped row (`carries licence lines since ...`), of a file this generator decided that took
        # licence lines since (a stamped row of a file that took none, as an earlier refresh wrote it, is kept and
        # refused: unfounded).  A refresh never replaces a kept row with the row of a decision --apply carries out.  A
        # row of left-bare.tsv declares a file only when the file carries no licence lines at all (left_bare()); a
        # declaration retires a stamped row, and never an applied row, which records what this repository did.
        # undone: the run decides a file that left-bare.tsv declares and whose kept row is an applied row.  Give the
        # file back what --apply wrote and take out its declaration; or, when its content is this unit's own, take the
        # applied row out of the record by hand, where it stands in the record's diff, and refresh.
        # back: the run decides a file that the record keeps a row for and left-bare.tsv does not declare: the file has
        # lost the licence lines its row records, or that row was written for a bare file.  Give the file those licence
        # lines; or, when its content is this unit's own, take every licence line left off the file and declare it,
        # after taking its row out of the record by hand when that row is an applied row.
        # unfounded: the record keeps a stamped row for a file of the unit that carries no licence lines and that the
        # run does not decide (unfounded_stamp), so the row says what is not so.  The file has lost the licence lines
        # its stamped row records and was left in a shape no run decides: give the file those lines back.  Or the stamp
        # was never true, as an earlier --record wrote such rows for files that took none: take the row out of the
        # record by hand, where it stands in the record's diff, and refresh.
        # replacing: the run gives the row of a decision --apply carries out for a file the record keeps a row for, with
        # --apply or without.  Only the tag pass's row comes here: a file the run decides that the record keeps a row
        # for meets undone or back first, or its row is `left bare`.  Give the file by hand what that decision gives it
        # (the tag Apache-2.0 OR MIT in place of Apache-2.0), and refresh.
        # unwritten: without --apply, the run gives the row of a decision --apply carries out for a file the record
        # keeps no row for.  No run gives such a row again, so --check would report it on every run.  The file never got
        # what its decision gives it (added or newly decided since the record), or it lost its licence lines, or the
        # decision is wrong about it: read the decision and its source.  A file decided with the MIT tag keeps
        # Anthropic's tag without Anthropic's copyright line, and the code cannot tell which of two files it is: this
        # unit's own work written with Anthropic's tag, for which --record --apply is right, or Anthropic's file that
        # lost that line, for which a person gives the line back by hand, since --apply would put our MIT tag on it.
        # Its history (git log of the file, and where it was copied from) tells which.  When the decision is right,
        # --record --apply writes the file and its row; when the file's content is this unit's own and the file carries
        # no licence lines, declare it.
        # A file the record holds no row for at all is outside what it can tell: see "What neither can see" in the
        # docstring.
        undone = sorted(p for p in result if p in bare and p in applied)
        back = sorted(p for p in result if p in held_back and p not in bare)
        unfounded = sorted(r.split("\t")[0] for r in kept if unfounded_stamp(r, u.files, result))
        # this run's rows, the tag pass's among them, each read as given_again reads it
        refused = sorted((r[0], r[6]) for r, text in zip(rows, given)
                         if not given_again(text) and (not args.apply or r[0] in held_back))
        replacing = [x for x in refused if x[0] in held_back]
        unwritten = [x for x in refused if x[0] not in held_back]
        if undone:
            sys.exit("made_from.py: %s declares %s, whose row of this record says --apply wrote the file: an applied "
                     "row, which a declaration never retires.  Give the file back what --apply wrote and take out its "
                     "declaration; or, when its content is this unit's own, take that row out of the record by hand, "
                     "where it stands in the record's diff, and refresh again (the comment above the refusals in "
                     "decide() says why)"
                     % (layout.left_bare_tsv, " ".join(undone)))
        if back:
            sys.exit("made_from.py: a run decides %s again, which the record accounts for as a file that carries "
                     "licence lines: the file has lost the licence lines its row records, or that row was written for "
                     "a bare file.  Give the file those licence lines; or, when its content is this unit's own, take "
                     "every licence line left off it (a row of %s declares no file that carries one) and declare it in "
                     "%s with a reason, after taking its row out of the record by hand when that row is an applied row "
                     "(`made from ...`, the MIT tag, the tag pass): a declaration retires only a stamped row"
                     % (" ".join(back), layout.left_bare_tsv, layout.left_bare_tsv))
        if unfounded:
            sys.exit("made_from.py: the record keeps a stamped row (`%s ...`), which says its file carries licence "
                     "lines, for %s, a file of the unit that carries none (no copyright line and no SPDX tag in its "
                     "first %d lines) and that no run decides.  Either the file has lost the licence lines its stamped "
                     "row records and was left in a shape no run decides: give the file those licence lines back.  Or "
                     "the stamp was never true (an earlier --record stamped a file that took none): take that row out "
                     "of the record by hand, where it stands in the record's diff, and refresh again (the comment "
                     "above the refusals in decide() says why)"
                     % (STAMPED, " ".join(unfounded), HEADER_LINES))
        if replacing:
            sys.exit("made_from.py: this run gives the row of a decision --apply carries out for a file the record "
                     "keeps a row for: %s.  A refresh never replaces a kept row with such a row, with --apply or "
                     "without.  Give the file by hand what that decision gives it (for the tag pass, the tag "
                     "Apache-2.0 OR MIT in place of Apache-2.0), then refresh again"
                     % "; ".join("%s, decided `%s`" % x for x in replacing))
        if unwritten:
            sys.exit("made_from.py: without --apply, this run gives the row of a decision --apply carries out for a "
                     "file the record keeps no row for: %s.  No run gives such a row again, so --check would report it "
                     "on every run.  The file never got what its decision gives it (added or newly decided since the "
                     "record), or it lost its licence lines, or the decision is wrong about it: read each decision and "
                     "its source.  A file decided with the MIT tag keeps Anthropic's tag without Anthropic's copyright "
                     "line, and this generator cannot tell which of two files it is: read its history (git log of the "
                     "file, and where it was copied from).  When it is this unit's own work written with Anthropic's "
                     "tag, --record --apply is right.  When it is Anthropic's file and lost its copyright line, give "
                     "that line back by hand, since --record --apply would put our MIT tag on it.  When the decision "
                     "is right, --record --apply writes the file and its row.  When the file's content is this unit's "
                     "own and it carries no licence lines, a row of %s declares it, with a reason"
                     % ("; ".join("%s, decided `%s`" % x for x in unwritten), layout.left_bare_tsv))
        this_run = {r[0] for r in rows}
        kept = [r for r in kept if r.split("\t")[0] not in this_run]
        given = sorted(kept + given, key=lambda r: r.split("\t")[0])
    with open(args.out, "w", encoding="utf-8") as f:
        f.write(HEADER + "\n")
        f.write("".join(r + "\n" for r in given))
    if args.apply:
        for p, new in writes.items():
            with open(os.path.join(args.top, layout.root_dir, p), "w", encoding="utf-8", newline="") as f:
                f.write(new)
    counts = collections.Counter(r[6] for r in rows)
    print("files decided: %d (no licence lines, Anthropic's tag alone, Modified by lines alone, or a path named in "
          "another fuzz target; %d files of other fuzz targets read); Anthropic-licensed: %d; %s; %d files %s%s"
          % (len(heads), len(u.far), len(u.anthropic), "; ".join("%s: %d" % kv for kv in sorted(counts.items())),
             len(writes),
             "written" if args.apply else "to write (no --apply)",
             "; %d rows kept of files that carry licence lines" % (len(given) - len(rows)) if args.record else ""))


# The unit file's end, byte for byte: unit_data() refuses a unit file that does not end with this text.
FIXED_BLOCK = '''\
# The fixed block: the same text, byte for byte, in every unit's made_from.py, to the end of the file.  It loads
# dev/licence/made_from.py from the checkout this file is in and calls it with this file, whose data it reads.
import importlib.util
import os
import sys

_GENERATOR = os.path.join(os.path.dirname(os.path.abspath(__file__)), *[os.pardir] * 7, "dev", "licence",
                          "made_from.py")
try:
    _SPEC = importlib.util.spec_from_file_location("licence_made_from", _GENERATOR)
    _MODULE = importlib.util.module_from_spec(_SPEC)
    _SPEC.loader.exec_module(_MODULE)
    _MAIN = _MODULE.main
except (Exception, SystemExit) as _ERROR:   # a load that fails is exit 4, never 1 (the record differs) or 2 (a warning)
    print("made_from.py: cannot load the shared generator %s: %r" % (os.path.normpath(_GENERATOR), _ERROR),
          file=sys.stderr)
    sys.exit(4)
_MAIN(__file__)
'''
UNIT_PATH = "projects/<p>/<h>/proofs/provenance/evidence/licence/made_from.py"
DATA = ("DONORS", "HISTORY")
DONOR = re.compile(r"[^/\s]+/[^/\s]+")
CODING = re.compile(r"^[ \t\f]*#.*?coding[:=][ \t]*([-\w.]+)")   # a coding declaration: PEP 263's regular expression
# the exit code of a refused unit file, of a fixed block that cannot load this file, of an input of a run or of
# --check that is missing or cannot be read, of oft lint's lexer or the publication matcher when it does not load
# (read_inputs), of a matcher that fails on a line or gives no list of (word, kind) (Refusals.check), and of --check
# when no .v file of the unit outside provenance carries Anthropic's copyright line (check)
REFUSED = 4
# the exit code of --check when the record names no path twice, holds no stamped row of a file of the unit that carries
# no licence lines and that a run gives no row for, and differs from a run only in drift: every row that differs is one
# a run gives again (given_again), and none of them names a path that the record holds in a row that is not.  `--record`
# brings such a record up to date.  check() alone gives it
DRIFT = 3
# the exit code of --check when the unit's build record states a count of its Rocq files that the tree does not hold
# (build_record_counts), before any run: neither 1 (the record differs) nor 3 (drift).  check() alone gives it
STALE_COUNT = 7


class Refused(Exception):
    """A unit file that holds more than its docstring, its data and the fixed block, or that is at another path; the
    message names the part."""


def layout_of(path):
    """The Layout of the unit file at path, from its path and its text, read here before any other file; Refused
    when it is not a unit file."""
    parts = os.path.abspath(path).split(os.sep)
    if (len(parts) < 9 or parts[-8] != "projects" or not parts[-7] or not parts[-6]
            or parts[-5:] != ["proofs", "provenance", "evidence", "licence", "made_from.py"]):
        raise Refused("its path is not %s" % UNIT_PATH)
    try:
        with open(path, encoding="utf-8", newline="") as f:
            text = f.read()
    except (OSError, UnicodeDecodeError) as e:
        raise Refused("it cannot be read, or is not UTF-8 text: %s" % e)
    donors, history = unit_data(text)
    return Layout(path, donors, history)


def unit_data(text):
    """(DONORS, HISTORY) of a unit file's text, or Refused naming the part that is not allowed: the whole text is an
    optional #! line and comment lines, the docstring (one sentence, naming dev/licence/made_from.py), DONORS = a
    tuple of "<project>/<harness>" string literals, HISTORY = a file name string literal or None, with comment lines
    and blank lines between them, then FIXED_BLOCK to the end of the file.  First of all, a byte order mark at the
    start of the text and a coding declaration (PEP 263) on its line 1 or 2, of any encoding, utf-8 included, are
    refused: Python drops the mark and reads the file in the encoding the declaration names, while this check reads
    the text as UTF-8 and ast.parse of a str passes over a declaration, so the two could read two texts, and a unit
    file needs neither."""
    lines = text.split("\n")
    if text.startswith("\ufeff"):
        raise Refused("line 1: a byte order mark (U+FEFF) at its start: Python reads the file without it, another "
                      "text than this check reads; a unit file needs none")
    # Python finds a declaration in the first two lines broken at \r, \n or \r\n, and tokenize.detect_encoding (which
    # tokenize.open uses) in the first two broken at \n alone: both readings are checked
    for split in (re.split(r"\r\n|\r|\n", text, maxsplit=2), lines):
        for n, line in enumerate(split[:2], 1):
            if CODING.match(line):
                raise Refused("line %d: a coding declaration (%r): Python would read the file in the encoding it "
                              "names, which can give another text than this check reads; a unit file needs none, "
                              "utf-8 included" % (n, line))
    first = FIXED_BLOCK.split("\n", 1)[0]
    if first not in lines:
        raise Refused("it has no fixed block: the line %r that starts FIXED_BLOCK of dev/licence/made_from.py is not "
                      "in it" % first)
    k = lines.index(first)
    tail = "\n".join(lines[k:])
    if tail != FIXED_BLOCK:
        if tail.startswith(FIXED_BLOCK):
            raise Refused("line %d: text after the fixed block: %r"
                          % (k + FIXED_BLOCK.count("\n") + 1, tail[len(FIXED_BLOCK):].split("\n", 1)[0]))
        have, want = tail.split("\n"), FIXED_BLOCK.split("\n")
        i = next((i for i, (a, b) in enumerate(zip(have, want)) if a != b), None)
        if i is None:
            raise Refused("the file ends at line %d, inside the fixed block: FIXED_BLOCK goes on to its line %d%s"
                          % (len(lines), len(want) - 1, " and its last newline" if len(have) == len(want) - 1 else ""))
        raise Refused("line %d is not line %d of the fixed block: %r, where FIXED_BLOCK has %r"
                      % (k + i + 1, i + 1, have[i], want[i]))
    head = "\n".join(lines[:k]) + "\n"
    try:
        tree = ast.parse(head)
    except SyntaxError as e:
        raise Refused("line %s: not Python: %s" % (e.lineno, e.msg))
    body = tree.body
    if not (body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant)
            and isinstance(body[0].value.value, str)):
        raise Refused("it has no docstring: its first statement must be a docstring that states the rule in one "
                      "sentence and names dev/licence/made_from.py")
    doc = body[0].value.value.strip()
    if "dev/licence/made_from.py" not in doc:
        raise Refused("line %d: the docstring does not name dev/licence/made_from.py" % body[0].lineno)
    if not doc.endswith(".") or re.search(r"[.!?]\s+\S", doc):
        raise Refused("line %d: the docstring is not one sentence" % body[0].lineno)
    values = {}
    for stmt in body[1:]:
        what = {ast.FunctionDef: "a def", ast.AsyncFunctionDef: "a def", ast.ClassDef: "a class",
                ast.Import: "an import", ast.ImportFrom: "an import"}.get(type(stmt))
        if what:
            raise Refused("line %d: %s; a unit file holds only its docstring, DONORS, HISTORY and the fixed block"
                          % (stmt.lineno, what))
        if not isinstance(stmt, ast.Assign):
            raise Refused("line %d: a statement (%s) that is not an assignment of a data name"
                          % (stmt.lineno, type(stmt).__name__))
        if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
            raise Refused("line %d: an assignment that is not of one data name (%s)" % (stmt.lineno, " or ".join(DATA)))
        name = stmt.targets[0].id
        if name not in DATA:
            raise Refused("line %d: the unknown name %s; a unit file's data names are %s"
                          % (stmt.lineno, name, " and ".join(DATA)))
        if name in values:
            raise Refused("line %d: %s is given a second time" % (stmt.lineno, name))
        if DATA.index(name) != len(values):
            raise Refused("line %d: %s before %s; the data names come in this order: %s"
                          % (stmt.lineno, name, DATA[len(values)], ", ".join(DATA)))
        values[name] = literal_of(name, stmt.value)
    for name in DATA:
        if name not in values:
            raise Refused("it gives no %s" % name)
    # the text outside the statements: comment lines and blank lines, and after a statement on its last line a comment
    spans = {}
    for stmt in body:
        for n in range(stmt.lineno, stmt.end_lineno + 1):
            spans[n] = stmt
    for n, line in enumerate(lines[:k], 1):
        stmt = spans.get(n)
        if stmt is None:
            rest = line
        elif n == stmt.end_lineno:
            rest = line.encode("utf-8")[stmt.end_col_offset:].decode("utf-8")
        else:
            continue
        if rest.strip() and not rest.lstrip().startswith("#"):
            raise Refused("line %d: %r is not a comment line, a blank line, a docstring or a data name's literal"
                          % (n, line))
    return values["DONORS"], values["HISTORY"]


def literal_of(name, node):
    """The value of a data name's literal: DONORS a tuple of "<project>/<harness>" strings, HISTORY the name of a file
    of the unit's licence directory or None.  Anything else is Refused, naming what it is."""
    def kind(x):
        if isinstance(x, (ast.Constant, ast.Tuple)):
            return None
        for types, what in (((ast.Call,), "a call"), ((ast.Name, ast.Attribute), "a name"),
                            ((ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare, ast.IfExp), "an operator")):
            if isinstance(x, types):
                return "a computed value (%s)" % what
        return "a computed value (%s)" % type(x).__name__
    where = "line %d: %s is " % (node.lineno, name)
    if name == "DONORS":
        if kind(node):
            raise Refused(where + kind(node) + ", not a tuple of string literals")
        if not isinstance(node, ast.Tuple):
            raise Refused(where + "not a tuple of string literals")
        for x in node.elts:
            if kind(x):
                raise Refused(where + "a tuple holding %s, not only string literals" % kind(x))
            if not (isinstance(x, ast.Constant) and isinstance(x.value, str) and DONOR.fullmatch(x.value)):
                raise Refused(where + "a tuple holding %s, not a \"<project>/<harness>\" string literal"
                              % ast.unparse(x))
        return tuple(x.value for x in node.elts)
    if kind(node):
        raise Refused(where + kind(node) + ", not a string literal or None")
    if not isinstance(node, ast.Constant) or not (node.value is None or isinstance(node.value, str)):
        raise Refused(where + "not a string literal or None")
    if isinstance(node.value, str) and (node.value in ("", ".", "..") or "/" in node.value or "\\" in node.value
                                        or "\0" in node.value):
        raise Refused(where + "%r, not the name of a file in the unit's licence directory" % node.value)
    return node.value


def refuse(path, why):
    print("made_from.py: refusing the unit file %s: %s" % (path, why), file=sys.stderr)
    sys.exit(REFUSED)


def main(unit_file):
    """What a unit file's fixed block calls, with the unit file's path: check the unit file (exit 4 when it is refused),
    then the command line: a run, --record, or --check.  A Fault or any other uncaught exception, of the unit file's
    check as well (an Exception: a SystemExit, a refusal or argparse's, passes as it is), exits DEFECT, 5: a Fault
    writing FAULT and the fault on stderr, with no traceback, and any other its traceback.  check() reads that exit
    code of its runs, not their text."""
    try:
        try:
            layout = layout_of(unit_file)
        except Refused as e:
            refuse(unit_file, e)   # exit 4: a SystemExit, which the clauses below pass
        command_line(layout)
    except Fault as e:
        print(FAULT + str(e), file=sys.stderr)   # the fault alone, with no traceback
        sys.exit(DEFECT)
    except Exception:
        traceback.print_exc()
        sys.exit(DEFECT)


def command_line(layout):
    """The command line of the unit file whose Layout is layout: a run, --record, or --check."""
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("out", nargs="?", help="the TSV to write; with --check, the record to check (default %s)"
                                           % layout.record)
    ap.add_argument("--top", help="the top of the checkout (default: the current directory; with --check, the "
                                  "checkout the unit file is in)")
    ap.add_argument("--history", help="TSV: path, source (paths under %s/); with --check, default %s"
                                      % (layout.root_dir, layout.history or "none"))
    ap.add_argument("--apply", action="store_true", help="write the files the run decides")
    ap.add_argument("--copy-sources", metavar="FILE",
                    help="the record of each copy's source and of the words removed from its carried lines or "
                         "replaced there: a file's own line that is its source's line with the words the record "
                         "names for it taken out or replaced stands in its place, when the file carries the line "
                         "that says so (the module docstring, \"Removed words\"); with --check, given to each run.  "
                         "Without it no word is taken out")
    ap.add_argument("--publication-matcher", metavar="FILE",
                    help="with --apply: a Python module that defines refused(text), the words of a text that a "
                         "publication check refuses, as [(word, kind)]; a line that a file takes from its source, or "
                         "its made-from line, that holds such a word refuses the run with exit 1, naming the file, "
                         "the line and the words; a matcher that does not load, or fails on a line or gives no list "
                         "of (word, kind), exits 4.  Without it no word is refused")
    ap.add_argument("--record-first-added", action="store_true",
                    help="write first-added.tsv from the git history of the checkout at --top (every .v file of the "
                         "unit), then decide as usual")
    ap.add_argument("--record", action="store_true",
                    help="write OUT as the record: this run's rows, and the rows OUT already has that no run gives "
                         "again (what --apply wrote, and files that carry licence lines since), in path order, and "
                         "drop, and do not stamp, the row of a decision a run gives again for a file of the unit that "
                         "no run decides and that carries no licence lines, and refuse (exit 1, writing nothing) a "
                         "stamped row of such a file; with --apply, write the files too")
    ap.add_argument("--check", action="store_true",
                    help="check the record against a run on the tree, writing no file of the tree: exit 0 it "
                         "matches, 1 it differs (the rows printed) or it holds a stamped row (`carries licence lines "
                         "since ...`) of a file of the unit that carries no licence lines and that a run gives no row "
                         "for (each such path printed; --record refuses it too), 2 cannot decide (a run cannot start "
                         "or its OUT cannot be read, is killed by a signal, or refuses), 3 it names no path twice, "
                         "holds no such stamped row, and differs only in rows a run gives again, none for a file that "
                         "the record holds in a row of another kind (the rows printed; --record brings it up to date), "
                         "4 an input is missing or cannot be read (a --copy-sources record not of its form among "
                         "them), oft lint's lexer does not load, or no .v file of the unit outside provenance holds "
                         "Anthropic's copyright line, 5 a defect of this generator (a run or the check stops on a "
                         "fault or an uncaught exception, a run exits 0 and writes no OUT or an OUT that is not "
                         "UTF-8, or the two runs differ)")
    args = ap.parse_args()
    # the top resolved once, with os.path.realpath, for --check and for a run alike (each run of --check, given it as
    # --top, resolves it to the same string): every path of the checkout that a run measures (too_long) and reads is
    # then one string from the root of the file system, so that a run from the top through a symbolic link, whose "."
    # is the folder the link leads to, and --check of the unit file through that link read each path alike.  The
    # record's rows stay relative.  OUT, RECORD, --history, --copy-sources and
    # --publication-matcher are the paths given, relative to the current folder
    if args.publication_matcher and not args.apply:
        ap.error("--publication-matcher is read only by --apply's refusal: it takes --apply")
    if args.check:
        if args.apply or args.record_first_added or args.record:
            ap.error("--check writes no file of the tree: it takes no --apply, --record or --record-first-added")
        top = os.path.realpath(args.top or layout.top)
        history = args.history or (os.path.join(top, layout.history) if layout.history else None)
        sys.exit(check(layout, top, args.out or os.path.join(top, layout.record), history,
                       args.copy_sources and os.path.abspath(args.copy_sources)))
    if not args.out:
        ap.error("the TSV to write is required (or --check)")
    args.top = os.path.realpath(args.top or ".")
    decide(layout, args)


def unit_file_main():
    """python3 dev/licence/made_from.py --unit-file PATH: exit 0 when PATH is a unit file of data only, 4 when it is
    refused, naming the part."""
    ap = argparse.ArgumentParser(description="check that a unit's made_from.py holds only its docstring, its data "
                                             "and the fixed block that calls this generator: exit 0 it does, 4 it "
                                             "does not")
    ap.add_argument("--unit-file", required=True, metavar="PATH", help="a unit's %s" % UNIT_PATH)
    args = ap.parse_args()
    try:
        layout = layout_of(args.unit_file)
    except Refused as e:
        refuse(args.unit_file, e)
    print("made_from.py: %s is the unit file of %s/%s: data only (DONORS: %d, HISTORY: %s) and the fixed block"
          % (args.unit_file, layout.unit[0], layout.unit[1], len(layout.donors),
             layout.history and os.path.basename(layout.history)))


if __name__ == "__main__":
    unit_file_main()
