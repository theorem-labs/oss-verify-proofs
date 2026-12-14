"""The budget-premise group census: which (harness, image) groups have a witness.

A released `halts` or `agreement` statement assumes that one build's run is never
refused memory beyond a limit.  The statements whose premise is on one build of one
harness form a group.  Layer 1, this text rule, counts a statement covered when a closed
theorem of the harness's `proofs/lib` states, at one entry and one input, `valid_entry`
and the statement's input predicate over the premise's image, with the negated refusal
at the statement's relation, configuration and limit, in a form it can read.  It need
not state an agreement statement's other `valid_entry`, the sanitizer build's.  What the
rule cannot decide is listed as unread, never guessed.  Layer 1 only filters: a statement
it counts is covered only when layer 2, Rocq on the build cluster, passes one of its
pairs; layer 2 (dev/stream/budgetwit-layer2/) runs only in the internal repository, and
this module loads it by its path only where a layer-2 option is given (`load_layer2`).
Everything is read from Git at one revision; no Rocq runs here.  README.md ("The group
census") gives the rule.
"""
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass, field, replace
from functools import cache, partial
import hashlib
import importlib.util
from pathlib import Path
import posixpath
import re
import subprocess
import sys
from typing import NamedTuple

from . import pairs
from .rocqparse import (DECL_KW, HIDDEN_BLANK_RE, IDENT, LEAD_WORDS, MODULE_PREFIX, PROOF_KW, PROOF_TERM_RE, QID,
                        QID_RE, RECORD_KW, ROCQ_BLANK, ROCQ_BLANK_RUN_RE, ROCQ_BLANKS, ROCQ_IDENT, ROCQ_IDENT_AFTER,
                        ROCQ_IDENT_CONT_RE, ROCQ_IDENT_RE, SCOPE_KW, SELECTOR, SELECTOR_WORDS, TERMINATORS, TOKEN_AFTER,
                        TOKEN_BEFORE, TYPE_KW, WHERE_RE, _WITH_RE, assigns, blank_bytes, blank_text, byte_sentences,
                        command_at, command_head, outer_text, parse_binders, parse_file, record_fields, split_sentences)
from .units import dune_forms, dune_package


class Stop(ValueError):
    """The census cannot be taken (exit status 2)."""


class Unreadable(Exception):
    """The text rule cannot decide what a theorem states."""


class Refused(Unreadable):
    """A term the parser reads and refuses (`Parser.bound`): no bracket around it makes it opaque."""


LEFT_OUT = "halts_may_fail: no budget premise (docs/statements.md)"
#: The reason the refusal of a notation gives (`notation_refused`, `library_commands`).
NOTATION_REFUSED = "a notation over a numeral or a name the census reads"
IMAGE_ORDER = ("plain", "ubsan", "asan", "asan_ubsan")
COLUMNS = ("project", "harness", "image", "statements", "premise_forms", "covering", "status",
           "in_cost_table", "table_route", "route", "notes")
#: A verdict's columns (`--verdicts`): `unread_sha256` binds it to the statement and the reason it is given for, and to
#: what that reason is read from (`Candidate.unread_sha256`); the candidate's `# unread` row prints the digest beside
#: them.
VERDICT_COLUMNS = ("file", "line", "theorem", "unread_sha256", "covers", "reason", "reviewer")
ROUTE_COLUMNS = ("project", "harness", "image", "route")
#: The statement kinds with a budget premise, the names `--kinds` takes.
KINDS = ("halts", "agreement")
#: The kinds without a budget premise, and the shapes of theories/Shapes.v their statements
#: take; a proved statement of a kind in neither KINDS nor NO_PREMISE stops the census.
NO_PREMISE = {"bound": ("disagrees_at_most", "disagrees_at_most_rv64gc"),
              "decidability": ("agreement_decidable", "agreement_decidable_rv64gc")}
#: The repository this tool runs from, two directories above this file, and the directory of layer 2 in it (LAYER2.md
#: there), which only the internal repository has: dev/stream/, which no release carries and no unit's key holds.
TOOL_ROOT = Path(__file__).resolve().parents[2]
LAYER2_DIR = "dev/stream/budgetwit-layer2"
#: The files whose text decides the census, by their paths in the repository; `# tool` names HEAD only when all match
#: it: these, and LAYER2_FILES where layer 2 runs (a layer-2 option).
TOOL_FILES = tuple(f"tools/budgetwit/{name}" for name in ("groups.py", "pairs.py", "rocqparse.py", "units.py"))
LAYER2_FILES = tuple(f"{LAYER2_DIR}/{name}" for name in ("layer2.py", "layer2-build-job", "layer2-verdict-job"))

SCFG, PLAIN = "run_scfg_budget_refused", "run_budget_refused"
#: The arguments of each refusal relation, in order.
REFUSALS = {SCFG: ("cfg", "img", "lim", "en", "inp"), PLAIN: ("img", "lim", "en", "inp")}
PREDICATES = ("valid_input", "valid_input_abort", "valid_input_hwcap_rv64gc",
              "valid_input_abort_hwcap_rv64gc")
#: Names read as lps's own, bare or qualified by `Run.`.
LPS_NAMES = frozenset(("valid_entry",) + PREDICATES + tuple(REFUSALS))
#: The qualifiers under which Rocq 9.2.0, the release's checker, names False, True and not: `Locate False.` gives
#: `Inductive Corelib.Init.Logic.False`, which Init.Logic.False and Logic.False name too, and Coq.Init.Logic.False
#: names it with a warning that Coq is deprecated for Corelib; Stdlib.Init.Logic.False is not found.
LOGIC_QUALIFIERS = ("", "Logic.", "Init.Logic.", "Corelib.Init.Logic.", "Coq.Init.Logic.")
#: The names of Rocq's the parser reads by their spelling (`logic_name`), each with the number of `Prop ->` of its type.
LOGIC_ARITY = {"False": 0, "not": 1}
#: Binder types that make a variable rather than a hypothesis.
VARIABLE_TYPES = ("ExecEntry", "ProcInput", "SpuriousCfg", "Z")


@dataclass(frozen=True)
class Shape:
    """A budget-premise shape of theories/Shapes.v."""
    args: tuple
    relation: str
    #: The argument that is the configuration, a fixed configuration, or None.
    cfg: object
    predicate: str


_AGREES = ("lim", "lim_san", "img", "san")
_AGREES_IN = ("env",) + _AGREES
#: Argument order as in theories/Shapes.v; `lim` and `img` are the premise's.
SHAPES = {
    "halts_within_budget": Shape(("lim", "allowed", "img"), SCFG, "forced_only_cfg", "valid_input"),
    "agrees": Shape(_AGREES, PLAIN, None, "valid_input"),
    "agrees_abort_modelled": Shape(_AGREES, PLAIN, None, "valid_input_abort"),
    "agrees_in": Shape(_AGREES_IN, SCFG, "env", "valid_input"),
    "agrees_in_abort_modelled": Shape(_AGREES_IN, SCFG, "env", "valid_input_abort"),
    "agrees_rv64gc": Shape(_AGREES, PLAIN, None, "valid_input_hwcap_rv64gc"),
    "agrees_abort_modelled_rv64gc": Shape(_AGREES, PLAIN, None, "valid_input_abort_hwcap_rv64gc"),
    "agrees_in_rv64gc": Shape(_AGREES_IN, SCFG, "env", "valid_input_hwcap_rv64gc"),
}
SHAPE_QUALIFIERS = ("OSSVerify.Core.Shapes.", "Shapes.")

STANDARD, ASAN = "Standard", "Asan"
#: lps's Equivalence.ShippedBudgets / SanitizerBudgets, as Shapes.v's Module Budgets
#: aliases them (SHAPES_V_DIGESTS) and `standard_budgets` and `asan_budgets` state them.
LIMITS = {
    "Budgets.Standard.lim_source": STANDARD,
    "Equivalence.ShippedBudgets.lim_source": STANDARD,
    "ShippedBudgets.lim_source": STANDARD,
    "Budgets.Asan.lim_source": ASAN,
    "Equivalence.SanitizerBudgets.lim_source": ASAN,
    "SanitizerBudgets.lim_source": ASAN,
}
LIMIT_VALUES = {0x400000000: STANDARD, 0x80000000: ASAN}
FORCED, ALLOC, MAY_FAIL = "forced_only_cfg", "Env.alloc_forced_only", "Env.may_fail"
CONFIGS = {
    "forced_only_cfg": FORCED, "Run.forced_only_cfg": FORCED, "Env.forced_only": FORCED,
    "Env.alloc_forced_only": ALLOC,
    "Env.may_fail": MAY_FAIL, "Run.may_fail_cfg": MAY_FAIL, "may_fail_cfg": MAY_FAIL,
}
#: Applied to ALLOC_ONLY_ARGUMENT, these are Env.alloc_forced_only (`config_key`).
ALLOC_ONLY = ("Run.alloc_only_cfg", "alloc_only_cfg")
#: The argument the census reads ALLOC_ONLY's names applied to, by its spelling: Rocq's `false`, which a proof library
#: may give another meaning too (after `Definition false := true.` or `Notation "'false'" := true.` Rocq 9.2 reads
#: `alloc_only_cfg false` as `alloc_only_cfg true`).  The census reads `true` nowhere: `alloc_only_cfg true` is a
#: configuration it cannot read.
ALLOC_ONLY_ARGUMENT = "false"
#: The names the census reads by their spelling, as each table spells them: lps's (LPS_NAMES, bare and qualified by
#: `Run.`, as `lps_name` takes them), the configurations (CONFIGS, ALLOC_ONLY and ALLOC_ONLY_ARGUMENT, `config_key`),
#: the limits (LIMITS, `limit_key`), Rocq's False and not under each qualifier Rocq names them by (`logic_name`), and
#: the binder types (VARIABLE_TYPES, `universal`, `quantified_refusal`): after `Definition SpuriousCfg := unit.` and a
#: coercion from unit to Run's SpuriousCfg, `forall (cfg : SpuriousCfg) ...` is over one configuration.  Bound in a
#: statement, or declared by the proof library, such a name may mean anything.
READ_NAMES = (LPS_NAMES | {"Run." + name for name in LPS_NAMES} | frozenset(CONFIGS) | frozenset(ALLOC_ONLY)
              | {ALLOC_ONLY_ARGUMENT} | frozenset(LIMITS)
              | {qualifier + name for qualifier in LOGIC_QUALIFIERS for name in LOGIC_ARITY}
              | frozenset(VARIABLE_TYPES))
#: The names a statement must not bind (`Parser.bound`): READ_NAMES's, and True.  The census does not read True by
#: its spelling (a conjunct `True` is one more it passes over, a hypothesis `True` one it cannot read), but a
#: statement that binds it is not what it reads as to the person who reviews it, so it is refused all the same.
SPELLED = READ_NAMES | {"True"}
#: The last component of each of READ_NAMES: the constants an `Arguments` command must not name, by its name or by an
#: abbreviation of it (`library_commands`), since it gives a constant's arguments other scopes and implicit statuses.
READ_SHORT_NAMES = frozenset(name.rsplit(".", 1)[-1] for name in READ_NAMES)
#: The names a proof-library declaration must take to give one of SPELLED's another meaning (`redefinitions`): the
#: last component of each, as a declaration names it, which is READ_SHORT_NAMES and True, the one name of SPELLED the
#: exact rule adds to READ_NAMES.  Which names of a statement it may rebind its full path then decides (`Declared`):
#: `Definition lim_source` at the top of Other.v is `Other.lim_source`, which `Budgets.Standard.lim_source` does not
#: name, and a `lim_source` of a file `Budgets/Standard.v` is.
DECLARED = READ_SHORT_NAMES | {"True"}
#: The qualifiers the census reads a name under: each of READ_NAMES's (the keys of LIMITS, CONFIGS and ALLOC_ONLY,
#: lps's `Run.` (`lps_name`) and LOGIC_QUALIFIERS), an image's `Images.` (`image_key`), and SHAPE_QUALIFIERS.
_QUALIFIERS = ({tuple(name.split(".")[:-1]) for name in READ_NAMES} | {("Images",)}
               | {tuple(qualifier.split(".")[:-1]) for qualifier in SHAPE_QUALIFIERS}) - {()}
#: The modules that may rebind a name the census reads (`library_commands`, `Library.path_refused`).  Rocq reads a
#: partly qualified `A.B.c` as a name whose full path ends with A.B.c, so a rebinding of it must pass through a module
#: path that holds every component of its qualifier, in order, and refusing a module named by any one component of
#: each qualifier is enough.  The heads are each qualifier of one component (Env, Images, Logic, Run,
#: SanitizerBudgets, Shapes, ShippedBudgets), then the first component of each qualifier that holds none of them
#: (Budgets, for Budgets.Asan and Budgets.Standard): Coq.Init.Logic, Corelib.Init.Logic, Init.Logic,
#: Equivalence.ShippedBudgets and OSSVerify.Core.Shapes hold one already.
_SINGLE_HEADS = frozenset(qualifier[0] for qualifier in _QUALIFIERS if len(qualifier) == 1)
MODULE_HEADS = _SINGLE_HEADS | frozenset(qualifier[0] for qualifier in _QUALIFIERS
                                         if _SINGLE_HEADS.isdisjoint(qualifier))
#: The directories that may: a directory holds file modules and no constant, so a head counts as a directory only
#: where it stands before the last component of a qualifier (Budgets, for `Budgets/Asan.v`); a directory `Logic/` or
#: `Run/` rebinds no `Logic.False` or `Run.valid_entry`, a file `Logic.v` or `Run.v` may.
DIRECTORY_HEADS = frozenset(head for qualifier in _QUALIFIERS for head in qualifier[:-1] if head in MODULE_HEADS)
#: The classes a coercion may insert a term at in a statement the census reads (`coercion_class`, `Library.refusal`).
#: Rocq inserts one only where a term's type is not the type expected, and each position the census reads has a type
#: lps or Shapes.v fixes: VARIABLE_TYPES, an image's `Image`, a conjunct's `Prop`; then Sortclass, and the sorts, by
#: which a field's type or a SubClass's body names Sortclass.  Not Funclass: Rocq inserts a Funclass coercion only at
#: an application whose head is not a function, and each head the census reads applied (`valid_entry`, the input
#: predicates, the refusals, `not`, `Run.alloc_only_cfg`) is a name layer 1 and the exact rule protect, as they do the
#: names and the numerals at those positions.  Then the classes from which a coercion the modelled libraries declare
#: reaches one of these, since a coercion into such a class chains on through it (a proof library's `positive >-> N`
#: with Flocq's `N >-> Z`): Rocq 9.2's `Print Graph.` after `Require Import` of every module of Corelib, Stdlib,
#: stdpp, Flocq, Ltac2 and LinuxProcessSemantics gives `N >-> Z`, `nat >-> Z`, `mag_prop >-> Z` and `radix >-> Z`
#: (Flocq), `t >-> nat` (stdpp's fin), `bool >-> Sortclass` (`is_true`, `Is_true`), `option`, `sum`, `sumbool` and
#: `sumor >-> bool` (ssrbool), `predArgType`, `predType`, `tele`, `call_of` and `type >-> Sortclass`; theories/
#: declares none.  A class is compared by its last component (`BinNums.Z` is `Z`), so `t` stands for any `M.t`.
COERCION_TARGETS = (frozenset(VARIABLE_TYPES) | {"Image", "Prop", "Sortclass", "Set", "Type", "SProp"}
                    | {"N", "nat", "mag_prop", "radix", "t", "bool", "option", "sum", "sumbool", "sumor", "predArgType",
                       "predType", "tele", "call_of", "type"})
#: The text each table that rests on theories/Shapes.v is written for, by table: the SHA-256 of
#: each declaration the table rests on, by qualified name (`declarations`), in theories/Shapes.v
#: at the census commit of generation 1, which OSSV-573's run record names, comments removed and whitespace joined
#: (`normalize`).  Another text at the revision stops the census (`check_shapes`).
SHAPES_V_DIGESTS = {
    # Each shape's Definition.
    "SHAPES": {
        "halts_within_budget": "b93c89db646f0c5f91632c8cdc72c46c5ca861cb963d4d35b19580deb92335dd",
        "agrees": "de9ba5a6270a71fb82a9cd09b6236e4d1bf7f301956cf46db8537bd0d191fab4",
        "agrees_abort_modelled": "8627a6ea4367e603e712af4a3f05d7aa6b86af4bda8d65b85adac45b29280a14",
        "agrees_in": "8230ce01432c12138f0243e9844b268c8c4480471275149ddf7d6a600a24200b",
        "agrees_in_abort_modelled": "c628a6a103014fcb9f3ea0e722abfd5f7f4572697e02fcca2a9a50981dd6cab6",
        "agrees_rv64gc": "6c7295d342dfa13332a3c173bd7568501af65b349698e016cc031881317b7501",
        "agrees_abort_modelled_rv64gc": "652144dffe5393b147c04d152037e42268283c73bdec0dbc41e51e1baa89055c",
        "agrees_in_rv64gc": "aa405215d2fd9aac8668117c2ad16dd7d32f02c6c247fc29dcddf7a06d7da515",
    },
    # Shapes.v's two lemmas.
    "LIMIT_VALUES": {
        "standard_budgets": "7acd926af2e74958868f1cac6f13b62558ec9e2142e75d81d675013333e4a099",
        "asan_budgets": "5ab968ea42b6e5d1938876144c92b1133cc2a0812180b2580ff65a6f72157d1c",
    },
    # The module aliases of Shapes.v's Module Budgets.
    "LIMITS": {
        "Budgets.Standard": "699b639a156e4c8ef2db7715f08989fe9ca4c28e502e5a3c6613f856e1233c6c",
        "Budgets.Asan": "347ed99f349b3058185cc85cc8cac6b45a0085a8f2bfd336cca900b9eccc4e4f",
    },
    # The Definitions of Shapes.v's Module Env that it reads as Run's configurations.
    "CONFIGS": {
        "Env.may_fail": "793f7fff5a60bffdbbb78f5dfbb118eb34d3f7b14b5d0b0d9a6b50189710354d",
        "Env.forced_only": "97be117aff75db5eba03fd54f2b219359007cfa94d991f69f483945d5ef58ae7",
    },
    # Module Env's alloc_forced_only.
    "ALLOC_ONLY": {
        "Env.alloc_forced_only": "530e40303591ac0a394a6f2db4e3d7d9d755d4a0450f7642df6c9eaee57f6d36",
    },
    # halts_may_fail.
    "LEFT_OUT": {
        "halts_may_fail": "d10601b8f78c24111ea149df1ce502d6094c5d93b4903a4bf2eebd66d795037b",
    },
    # Its shapes, and the `classifies` and `classifies_rv64gc` that agreement_decidable and
    # agreement_decidable_rv64gc state.
    "NO_PREMISE": {
        "disagrees_at_most": "e5931bfb229cc8eb76d18f0174b5c6330bc5512ebcc0d045f703327a505f6bd2",
        "disagrees_at_most_rv64gc": "20851d6368c3e51b4f12886c0a19a706f628f7dfa8380602718b6108499ba5b4",
        "agreement_decidable": "e94a3f75920e6c0c74c7b6a3e6d728309d9db5c9bd190c98204b409d6a824d42",
        "agreement_decidable_rv64gc": "3984be9338b41831d1c055549de27ada6e00bd17675aef220d0a6a0879b1277f",
        "classifies": "0d5037980beac1c099c110878de33a5e5d1c4fe7d82f024c50c709f818b90a49",
        "classifies_rv64gc": "af45bce1aad6eede542538342cf2ee201bd8b551986db6d1f6f5e6ad3bd05021",
    },
}
#: A configuration or a limit the theorem quantifies.
ANY = "*"


# --------------------------------------------------------------- terms

KEYWORDS = frozenset(("forall", "exists", "exists2", "fun", "let", "match", "with", "end", "if",
                      "then", "else", "in", "as", "return", "fix", "cofix"))
TOKEN_RE = re.compile(r"""\s*(?:
    (?P<str>"(?:[^"]|"")*")
  | (?P<num>0[xX][0-9A-Fa-f_]+|[0-9][0-9_]*)
  | (?P<id>""" + QID + r""")
  | (?P<br>[()\[\]{}])
  | (?P<op>[^\sA-Za-z0-9_()\[\]{}"]+))""", re.X)
OPS = sorted(("<->", "->", "<-", "/\\", "\\/", "<>", "<=", ">=", "=>", ":=", "::", "++", "||",
              "&&", "%", "~", ":", "=", "<", ">", "+", "-", "*", "/", "@", "|", ";", ",", "!",
              "&", "^", "?", "\\", "$", "#", "'", "`", "."), key=len, reverse=True)
#: Binary operators that bind tighter than `~`; their operands are opaque here.
BINOPS = frozenset(("=", "<>", "<=", "<", ">=", ">", "+", "-", "*", "/", "++", "::", "||", "&&",
                    "^"))
#: The tokens the parser reads by their spelling, as READ_NAMES's names: the connectives `->`, `<->`, `\/`, `/\` and
#: `~`, the quantifiers `forall` and `exists`, `exists2` (which it refuses to read), `:` (a cast, a binder's type),
#: `@` and `%` (a scope).  Rocq 9.2.0 lets a notation give each of them another meaning (`notation_redefines`):
#: after `Notation "x : y" := True (at level 100)`, `(False : Prop)` is True, after `Notation "@ x" := (x /\ True)
#: (at level 10)`, `@False` is `False /\ True`, and after `Notation "x % 'type'" := (x /\ True) (at level 1)`,
#: `False%type` is too.  It reads `,`, `(` and `)` by their spelling too, but no notation gives them another
#: meaning there: after `Notation "," := True`, `Notation "x , y" := (x /\ y) (at level 100)` or `Notation "( x )"
#: := (x /\ True)`, Rocq reads `exists n, n = 0`, `forall (n : nat), n = 0` and `(False)` as before, and
#: `exists n : nat, n = 0` as no term.
SPELLED_TOKENS = frozenset(("->", "<->", "\\/", "/\\", "~", "forall", "exists", "exists2", ":", "@", "%"))
#: The tokens the tokenizer reads whole: OPS's and the brackets.  A notation's token that is a symbol and none of
#: these (`/\~`, `-->`, `%type`) Rocq then lexes whole, longest match first, where the tokenizer splits it (`lexed`).
TOKENIZER_TOKENS = frozenset(OPS) | frozenset("()[]{}")


def normalize(src):
    """Comments removed, whitespace joined."""
    return " ".join(blank_text(src, strings=False).split())


def lex(text):
    """(kind, word, offset in `text`) of each token of `text`; Unreadable at what it cannot read."""
    toks = []
    pos = 0
    while True:
        m = TOKEN_RE.match(text, pos)
        if not m or m.end() == pos:
            break
        pos = m.end()
        kind = m.lastgroup
        word, at = m.group(kind), m.start(kind)
        if kind != "op":
            toks.append((kind, word, at))
            continue
        i = 0
        while i < len(word):
            op = next((o for o in OPS if word.startswith(o, i)), word[i])
            toks.append(("op", op, at + i))
            i += len(op)
    if text[pos:].strip():
        raise Unreadable(f"cannot read `{text[pos:pos + 20]}`")
    return toks


def tokenize(text):
    """(kind, word) of each token of `text` (`lex`)."""
    return [(kind, word) for kind, word, _ in lex(text)]


def render(toks):
    text = " ".join(word for _, word in toks)
    text = re.sub(r"([(\[{]) ", r"\1", text)
    text = re.sub(r" ([)\]},])", r"\1", text)
    return text.replace(" % ", "%")


@dataclass
class Term:
    """A parsed term; `text` is its source, comments removed."""
    kind: str        # id num str app not and or imp iff ops forall exists paren cast scope raw
    text: str
    parts: tuple = ()
    name: str = ""
    binders: tuple = ()   # ((name, type Term or None), ...)


def unparen(term):
    while term.kind == "paren":
        term = term.parts[0]
    return term


def logic_name(term):
    """`False` or `not` when `term` is Rocq's (LOGIC_ARITY), else None.  It may be spelled through parentheses, a
    `%scope`, `@` (the parser keeps the name), a qualifier of LOGIC_QUALIFIERS and a cast to its own type
    (`(False : Prop)`, `(not : Prop -> Prop)`); a cast to another type may insert a coercion, so it is not read."""
    while term.kind in ("paren", "scope"):
        term = term.parts[0]
    if term.kind == "cast":
        name = logic_name(term.parts[0])
        return name if name is not None and prop_arity(term.parts[1]) == LOGIC_ARITY[name] else None
    if term.kind != "id":
        return None
    return next((term.name[len(q):] for q in LOGIC_QUALIFIERS
                 if term.name.startswith(q) and term.name[len(q):] in LOGIC_ARITY), None)


def prop_arity(term):
    """n when `term` is the type `Prop -> ... -> Prop` with n arrows (an arrow may be `forall _ : Prop,`), else None."""
    while term.kind in ("paren", "scope"):
        term = term.parts[0]
    if term.kind == "id":
        return 0 if term.name == "Prop" else None
    if term.kind == "imp":
        left, right = term.parts
    elif term.kind == "forall" and len(term.binders) == 1 and term.binders[0][1] is not None:
        left, right = term.binders[0][1], term.parts[0]
    else:
        return None
    rest = prop_arity(right)
    return rest + 1 if rest is not None and prop_arity(left) == 0 else None


def conjuncts(term):
    """The conjuncts of `term`; each keeps its own parentheses."""
    bare = unparen(term)
    if bare.kind == "and":
        return conjuncts(bare.parts[0]) + conjuncts(bare.parts[1])
    return [term]


def identifiers(term):
    return set(QID_RE.findall(term.text))


class Parser(object):
    """Recursive descent over the propositional skeleton Rocq gives `->`, `/\\`, `~`.

    `not X` and `X -> False` are read as `~ X`, as Rocq defines them, with `not` and `False` spelled any way that
    names Rocq's constant (`logic_name`): through parentheses, `%scope`, `@`, the qualifiers LOGIC_QUALIFIERS and a
    cast to the constant's own type.  Any other cast `(t : T)` is a `cast` term, read through nowhere else.  A
    binder of a name of SPELLED (one the census reads by its spelling, or True) raises Refused wherever the parser
    reads binders: a `forall`, an `exists` and a declaration's header; `exists2`, `fun`, `let`, `fix` and `match` it
    never reads.  Operands of other operators, and bracketed terms that are not one term, are kept opaque; anything
    else it cannot read raises Unreadable.
    """

    def __init__(self, toks):
        self.toks = toks
        self.i = 0

    def peek(self, k=0):
        j = self.i + k
        return self.toks[j][1] if j < len(self.toks) else None

    def kind(self, k=0):
        j = self.i + k
        return self.toks[j][0] if j < len(self.toks) else None

    def take(self):
        word = self.peek()
        if word is None:
            raise Unreadable("statement ends early")
        self.i += 1
        return word

    def expect(self, word):
        if self.peek() != word:
            raise Unreadable(f"expected `{word}` at `{render(self.toks[self.i:self.i + 6])}`")
        self.i += 1

    def done(self):
        return self.i >= len(self.toks)

    def make(self, kind, start, **kw):
        return Term(kind, render(self.toks[start:self.i]), **kw)

    def term(self):
        start = self.i
        word = self.peek()
        if word in ("forall", "exists") and self.kind() == "id":
            self.take()
            binders = self.binders()
            self.expect(",")
            body = self.term()
            return self.make(word, start, parts=(body,), binders=binders)
        if word in KEYWORDS and self.kind() == "id":
            raise Unreadable(f"`{word}`")
        left = self.iff()
        if self.peek() == "->":
            self.take()
            right = self.term()
            if logic_name(right) == "False":
                return self.make("not", start, parts=(left,))
            return self.make("imp", start, parts=(left, right))
        return left

    def iff(self):
        start = self.i
        left = self.disj()
        if self.peek() == "<->":
            self.take()
            return self.make("iff", start, parts=(left, self.disj()))
        return left

    def disj(self):
        start = self.i
        left = self.conj()
        if self.peek() == "\\/":
            self.take()
            return self.make("or", start, parts=(left, self.disj()))
        return left

    def conj(self):
        start = self.i
        left = self.negation()
        if self.peek() == "/\\":
            self.take()
            return self.make("and", start, parts=(left, self.conj()))
        return left

    def negation(self):
        start = self.i
        if self.peek() == "~":
            self.take()
            return self.make("not", start, parts=(self.negation(),))
        return self.relation()

    def relation(self):
        start = self.i
        items = [self.application()]
        while self.peek() in BINOPS and self.kind() == "op":
            self.take()
            items.append(self.application())
        return items[0] if len(items) == 1 else self.make("ops", start, parts=tuple(items))

    def starts_atom(self):
        kind, word = self.kind(), self.peek()
        if kind in ("num", "str"):
            return True
        if kind == "id":
            return word not in KEYWORDS
        return word in ("(", "[", "{", "@")

    def application(self):
        start = self.i
        head = self.atom()
        if head.kind in ("forall", "exists"):
            return head
        args = []
        while self.starts_atom():
            args.append(self.atom())
        if not args:
            return head
        if logic_name(head) == "not" and len(args) == 1:
            return self.make("not", start, parts=(args[0],))
        return self.make("app", start, parts=(head,) + tuple(args))

    def atom(self):
        start = self.i
        kind, word = self.kind(), self.peek()
        if word in ("forall", "exists") and kind == "id":
            return self.term()
        if word == "@" and self.kind(1) == "id":
            self.take()
            node = self.make("id", start, name=self.take())
        elif word == "(":
            self.take()
            save = self.i
            try:
                inner = self.term()
                if self.peek() == ":":
                    self.take()
                    typ = self.term()
                    self.expect(")")
                    node = self.make("cast", start, parts=(inner, typ))
                else:
                    self.expect(")")
                    node = self.make("paren", start, parts=(inner,))
            except Refused:
                raise
            except Unreadable:
                self.i = save
                self.skip(")")
                node = self.make("raw", start)
        elif word in ("[", "{"):
            self.take()
            self.skip("]" if word == "[" else "}")
            node = self.make("raw", start)
        elif kind in ("id", "num", "str") and word not in KEYWORDS:
            self.take()
            node = self.make(kind, start, name=word)
        else:
            raise Unreadable(f"cannot read `{render(self.toks[self.i:self.i + 6])}`")
        while self.peek() == "%" and self.kind(1) == "id":
            self.take()
            scope = self.take()
            node = self.make("scope", start, parts=(node,), name=scope)
        return node

    def skip(self, close):
        """Skip to the bracket closing an already-taken opening one."""
        depth = 1
        while depth:
            word = self.take()
            if word in ("(", "[", "{"):
                depth += 1
            elif word in (")", "]", "}"):
                depth -= 1
        if self.toks[self.i - 1][1] != close:
            raise Unreadable("unbalanced brackets")

    def binders(self, header=False):
        """`x y`, `x y : T` or `(x y : T) {z : U} ...`; in a header, no bare type."""
        out = []
        if self.kind() == "id" and self.peek() not in KEYWORDS:
            names = []
            while self.kind() == "id" and self.peek() not in KEYWORDS:
                names.append(self.take())
            if header or self.peek() != ":":
                out += [(name, None) for name in names]
            else:
                self.take()
                typ = self.term()
                return self.bound([(name, typ) for name in names])
        while self.peek() in ("(", "{") or (self.kind() == "id" and self.peek() not in KEYWORDS):
            if self.kind() == "id":
                out.append((self.take(), None))
                continue
            close = ")" if self.take() == "(" else "}"
            names = []
            while self.kind() == "id" and self.peek() not in KEYWORDS:
                names.append(self.take())
            if not names:
                raise Unreadable(f"binder `{render(self.toks[self.i - 1:self.i + 5])}`")
            typ = None
            if self.peek() == ":":
                self.take()
                typ = self.term()
            self.expect(close)
            out += [(name, typ) for name in names]
        if not out and not header:
            raise Unreadable(f"binder `{render(self.toks[self.i:self.i + 6])}`")
        return self.bound(out)

    @staticmethod
    def bound(binders):
        """`binders` as a tuple; Refused when one binds a name of SPELLED, which the binder makes mean anything:
        `exists (False : Prop), ... /\\ (R ... -> False)` holds with False := True.  The reason says why: the census
        reads a name of READ_NAMES by its spelling, and refuses True, which it does not read, all the same."""
        for name, _ in binders:
            if name in READ_NAMES:
                raise Refused(f"binder {name}: the census reads `{name}` by its spelling")
            if name in SPELLED:
                raise Refused(f"binder {name}: the census refuses a binder of `{name}`, which it does not read")
        return tuple(binders)


def parse_term(text):
    parser = Parser(tokenize(text))
    term = parser.term()
    if not parser.done():
        raise Unreadable(f"cannot read `{render(parser.toks[parser.i:parser.i + 6])}`")
    return term


# --------------------------------------------------------------- aliases

def lps_name(term):
    """The lps name `term` is (valid_entry, a predicate, a refusal), or None."""
    term = unparen(term)
    if term.kind != "id":
        return None
    name = term.name[4:] if term.name.startswith("Run.") else term.name
    return name if name in LPS_NAMES else None


def limit_key(term, quantified=()):
    """Standard, Asan, an integer, or ANY for a quantified variable."""
    term = unparen(term)
    if term.kind == "scope" and term.name == "Z":
        term = unparen(term.parts[0])
    if term.kind == "num":
        digits = term.name.replace("_", "")
        value = int(digits, 16) if digits[:2] in ("0x", "0X") else int(digits)
        return LIMIT_VALUES.get(value, value)
    if term.kind == "id":
        if term.name in LIMITS:
            return LIMITS[term.name]
        if term.name in quantified:
            return ANY
    raise Unreadable(f"limit `{term.text}`")


def config_key(term, quantified=()):
    """forced_only_cfg, Env.alloc_forced_only, Env.may_fail, or ANY."""
    term = unparen(term)
    if term.kind == "id":
        if term.name in CONFIGS:
            return CONFIGS[term.name]
        if term.name in quantified:
            return ANY
    if (term.kind == "app" and len(term.parts) == 2 and unparen(term.parts[0]).kind == "id"
            and unparen(term.parts[0]).name in ALLOC_ONLY and unparen(term.parts[1]).text == ALLOC_ONLY_ARGUMENT):
        return ALLOC
    raise Unreadable(f"configuration `{term.text}`")


def ident(name):
    """A project's or a harness's name as the identifier `oft generate` names its theory by (tools/oft/names.py's
    `ident`, copied: budgetwit imports nothing from tools/oft): each character outside [A-Za-z0-9_] written `_`, and
    `h_` before a leading digit (`a-b` is `a_b`, `fuzz.utf-8` is `fuzz_utf_8`, `9lives` is `h_9lives`)."""
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    return "h_" + s if s[:1].isdigit() else s


def harness_path(unit):
    """The components of the logical name of a unit's harness theory, its own statements, images and modules, as `oft
    generate` names it (tools/oft/names.py's `rocq_harness`, which harness.yaml's `rocq` is and generate.py's
    `harness_dune` and `images_dune` render): `OSSVerify.<ident(project)>.<ident(harness)>` (`ident`).  The unit's
    paths keep the directories' own names (projects/<project>/<harness>/, bin/<harness>/<harness>.<build>)."""
    return ("OSSVerify", ident(unit[0]), ident(unit[1]))


def image_key(name, unit):
    """('own', image) or ('foreign', name); Unreadable for anything else.

    An image is compared by its last two components, `Images.<img>`; a qualifier must
    be (a suffix of) the unit's own `OSSVerify.<project>.<harness>`, the names as identifiers (`harness_path`).
    """
    parts = name.split(".")
    if len(parts) < 2 or parts[-2] != "Images":
        raise Unreadable(f"image `{name}`")
    own = harness_path(unit)
    qualifier = tuple(parts[:-2])
    if qualifier and (len(qualifier) > len(own) or own[len(own) - len(qualifier):] != qualifier):
        return ("foreign", name)
    return ("own", parts[-1])


def image_of(term, unit):
    term = unparen(term)
    if term.kind != "id":
        raise Unreadable(f"image `{term.text}`")
    return image_key(term.name, unit)


# --------------------------------------------------------------- statements

@dataclass(frozen=True)
class Premise:
    """The budget premise of one released statement."""
    id: str
    name: str
    shape: str
    relation: str
    cfg: object
    limit: object
    limit_text: str
    image: str
    predicate: str

    @property
    def form(self):
        refusal = "scfg" if self.relation == SCFG else "plain"
        limit = self.limit if self.limit in (STANDARD, ASAN) else self.limit_text
        return f"{self.name}={refusal}:{self.cfg or '-'}@{limit}:{self.predicate}"


def definition(sid, statements_v, binders=False):
    """(shape, argument terms) of `Definition <name> : Prop := <shape> <args>.`; with
    `binders`, the name may take binders, as a bound statement's does: `<name> (b : Q)`."""
    name = sid.rsplit("/", 1)[1]
    found = [it for it in statements_v.decls() if it.kw == "Definition" and it.name == name]
    if len(found) != 1:
        raise Stop(f"{sid}: {len(found)} definitions named {name} in Statements.v")
    text = normalize(found[0].stmt)
    params = r"(?:\s*\([^()]*\))*" if binders else ""
    m = re.fullmatch(r"Definition\s+" + re.escape(name) + params + r"\s*:\s*Prop\s*:=\s*(.*?)\s*\.", text, re.S)
    if not m:
        raise Stop(f"{sid}: cannot read `{text}` as `Definition {name}{' <binders>' if binders else ''} : Prop "
                   ":= <shape> <args>.`")
    try:
        term = unparen(parse_term(m[1]))
    except Unreadable as error:
        raise Stop(f"{sid}: cannot read the definition: {error}")
    if term.kind != "app" or unparen(term.parts[0]).kind != "id":
        raise Stop(f"{sid}: `{term.text}` is not a shape applied to arguments")
    head = unparen(term.parts[0]).name
    for qualifier in SHAPE_QUALIFIERS:
        if head.startswith(qualifier):
            head = head[len(qualifier):]
            break
    return head, term.parts[1:]


def read_premise(sid, statements_v, unit):
    shape_name, args = definition(sid, statements_v)
    shape = SHAPES.get(shape_name)
    if shape is None:
        raise Stop(f"{sid}: shape {shape_name} is not a budget-premise shape this census reads")
    if len(args) != len(shape.args):
        raise Stop(f"{sid}: {shape_name} takes {len(shape.args)} arguments, the definition gives {len(args)}")
    named = dict(zip(shape.args, args))
    try:
        image = image_of(named["img"], unit)
        if image[0] != "own":
            raise Unreadable(f"image `{named['img'].text}` is not this harness's")
        limit = limit_key(named["lim"])
        cfg = config_key(named[shape.cfg]) if shape.cfg in shape.args else shape.cfg
    except Unreadable as error:
        raise Stop(f"{sid}: {error}")
    return Premise(sid, sid.rsplit("/", 1)[1], shape_name, shape.relation, cfg, limit,
                   unparen(named["lim"]).text, image[1], shape.predicate)


def declarations(vf, name):
    """The declarations of a parsed file that `name`, qualified by its modules, may denote:
    each Definition, Lemma, ... or module (`Module X.`, or `Module X := Y.`, which rocqparse
    keeps as an `other` item with its name) whose modules end with the qualifier.  So
    `agrees` is any `agrees`, and `Env.may_fail` a `may_fail` in a module Env, never one
    elsewhere."""
    key = name.split(".")
    return [it for it in vf.items if it.kind in ("decl", "module_open", "other") and it.name is not None
            and (list(it.modules) + [it.name])[-len(key):] == key]


def check_shapes(shapes_v):
    """Stop unless theories/Shapes.v declares each name a table rests on (SHAPES_V_DIGESTS)
    once, with the text the table is written for; the message names every one that does not."""
    problems = []
    for table, digests in SHAPES_V_DIGESTS.items():
        for name, expected in digests.items():
            found = [(it.line, normalize(it.stmt if it.kind == "decl" else it.text))
                     for it in declarations(shapes_v, name)]
            if len(found) != 1:
                shown = ", ".join(f"line {line} `{text}`" for line, text in found)
                problems.append(f"theories/Shapes.v: {len(found)} declarations named {name}; {table} rests on one"
                                + (f": {shown}" if found else ""))
            elif hashlib.sha256(found[0][1].encode("utf8")).hexdigest() != expected:
                problems.append(f"theories/Shapes.v: {name} is not the text {table} is written for: `{found[0][1]}`")
    if problems:
        raise Stop("\n".join(problems))


# --------------------------------------------------------------- theorems

@dataclass(frozen=True)
class Point:
    """valid_entry, input predicates and refusals over one entry and one input, and the form of the statement it is
    read from (pairs.EXISTENTIAL, pairs.UNIVERSAL), in which layer 2 checks the premise it covers."""
    image: tuple
    predicates: frozenset
    refusals: tuple       # ((relation, cfg, image, limit), ...)
    form: str

    def covers(self, premise):
        own = ("own", premise.image)
        return (self.image == own and premise.predicate in self.predicates
                and any(relation == premise.relation and image == own and cfg in (ANY, premise.cfg)
                        and limit in (ANY, premise.limit)
                        for relation, cfg, image, limit in self.refusals))


@dataclass
class Candidate:
    """A declaration under the harness's proofs/lib whose statement has valid_entry and a negated refusal
    (`witness_like`), and whose proof is closed (CLOSED), closed by `Save` (which declares it under another name),
    or ends where the rule cannot tell (its proof extent holds another declaration, or no sentence ends it); or such a
    statement inside another declaration's proof extent.  Only one closed by CLOSED, not under `Program`, may be read."""
    file: str
    rel: str
    line: int
    name: str
    unit: tuple
    modules: tuple              # the modules it is declared in, which its kernel name holds (layer 2)
    text: str                   # its statement (`candidate_statements`), which its `# unread` row prints
    points: tuple = None        # None: unread
    reason: str = ""
    #: what an unread candidate's reason is read from beyond what it shows, as bytes (`scan`): all of each sentence it
    #: names (`_sentence`), and every cause of its unit with the git object it is about (`read_units`)
    basis: tuple = ()
    images: frozenset = frozenset()   # an unread theorem's refusal images; None: unreadable
    verdict: object = None      # frozenset of statement ids, from --verdicts

    @property
    def unread_sha256(self):
        """The SHA-256 a verdict on the unread candidate is given for (`--verdicts`): of its statement and the reason it
        is unread for, as its `# unread` row prints them (UTF-8), then each item of its basis, what the reason is read
        from: each as the decimal number of its bytes, a newline and its bytes, so that no two lists of items give one
        text to hash."""
        found = hashlib.sha256()
        for part in (self.text.encode("utf8"), self.reason.encode("utf8"), *self.basis):
            found.update(b"%d\n%s" % (len(part), part))
        return found.hexdigest()

    def covers(self, premise):
        if self.points is None:
            return self.verdict is not None and premise.id in self.verdict
        return any(point.covers(premise) for point in self.points)

    def may_cover(self, premise):
        """An unread theorem without a verdict may cover a statement of an image its
        refusals are over, or of any image when one of them cannot be read."""
        return (self.points is None and self.verdict is None
                and (None in self.images or ("own", premise.image) in self.images))


#: The declarations that state a theorem: Rocq's theorem keywords, and Example and Definition,
#: which prove their type (their statement, the text before a `:=` body) by a proof or by
#: the body.  A Definition that gives no type, or whose type is no witness (`Definition P :
#: Prop := ...` defines a predicate), states nothing the rule reads, so it is no candidate.
#: Fixpoint, CoFixpoint and Instance declare a function or an instance; Let is a section's.
CANDIDATE_KW = ("Theorem", "Lemma", "Corollary", "Proposition", "Fact", "Remark", "Property", "Example",
                "Definition")
#: How a candidate's proof ends when it declares what the statement states: the recorded terminator
#: (rocqparse's `Item.terminator`, after any control flags and attributes: `Time Qed.` ends a proof,
#: `Succeed Qed.` and `Fail Qed.` do not) is `Qed` or `Defined`, `Proof` (`Proof <term>.`, Rocq's
#: `Proof. exact <term>. Qed.`), or `:=` (a body).  Abort declares nothing and Admitted an axiom.  Save
#: is left out on purpose: `Save <name>.` declares the proof under that other name, so the theorem
#: the census would name does not exist; such a candidate is listed as unread (`candidate_statements`).
CLOSED = ("Qed", "Defined", "Proof", ":=")
#: A candidate's header after its lead (rocqparse's `Item.lead`: control flags, attributes, `Local`,
#: `Program`, ...), so that rocqparse's COMMAND_LEAD_RE is the one list of what may precede a keyword; its
#: name a whole Rocq identifier (ROCQ_IDENT), as every name a declaration takes is read here.
HEADER_RE = re.compile(r"(?:" + "|".join(CANDIDATE_KW) + r")\s+(" + ROCQ_IDENT + r")(.*?)\s*\.", re.S)
REFUSAL_NAME = r"run_(?:scfg_)?budget_refused\b"
#: What may stand before a name the parser reads: parentheses and `@`; and a qualifier.
_OPEN, _QUALIFIER = r"(?:[(@]\s*)*", r"(?:" + IDENT + r"\.)*"
#: A negated refusal in a statement's text, as the parser reads one (`logic_name`): `~ R ...` or `not (R ...)`,
#: `not` spelled `(not)`, `(not : Prop -> Prop)`, `not%type`, `@not` or `Logic.not`; or `R ... -> False` at the first
#: arrow after the name, `False` spelled `(False)`, `(False : Prop)`, `@False` or `Logic.False`; and `@`,
#: parentheses and a qualifier before R.  A statement the parser reads needs none of it (`witness_like`).
REFUSED_RE = re.compile(r"(?:~|\bnot\b(?:\s*%\s*" + IDENT + r"|\s*:[^()]*\)|\s*\))*)\s*" + _OPEN + _QUALIFIER
                        + REFUSAL_NAME + r"|\b" + REFUSAL_NAME + r"(?:(?!->).)*->\s*" + _OPEN + _QUALIFIER
                        + r"False\b", re.S)
VALID_ENTRY_RE = re.compile(r"\bvalid_entry\b")
REFUSAL_NAME_RE = re.compile(r"\b" + REFUSAL_NAME)


def negated(term):
    """(relation, application) of `~ REFUSAL ...`, or None for another term."""
    term = unparen(term)
    if term.kind != "not":
        return None
    inner = unparen(term.parts[0])
    relation = lps_name(inner.parts[0]) if inner.kind == "app" else None
    return (relation, inner) if relation in REFUSALS else None


def negated_refusal(term):
    """Whether `term` holds a `~ REFUSAL ...` (`negated`) anywhere in it."""
    return negated(term) is not None or any(negated_refusal(part) for part in term.parts)


def refusal(term, unit, quantified):
    """`~ REFUSAL ...` read as (relation, cfg, image, limit, entry, input, the names at the
    configuration and limit positions), or None for another term."""
    found = negated(term)
    if found is None:
        return None
    relation, inner = found
    if len(inner.parts) - 1 != len(REFUSALS[relation]):
        raise Unreadable(f"`{inner.text}`: {relation} takes {len(REFUSALS[relation])} arguments")
    args = dict(zip(REFUSALS[relation], inner.parts[1:]))
    cfg = config_key(args["cfg"], quantified) if "cfg" in args else None
    used = {unparen(args[key]).text for key in ("cfg", "lim") if key in args}
    return (relation, cfg, image_of(args["img"], unit), limit_key(args["lim"], quantified),
            unparen(args["en"]).text, unparen(args["inp"]).text, used)


def quantified_refusal(term, unit):
    """`forall (cfg : SpuriousCfg) (lim : Z), ~ REFUSAL cfg IMG lim E I`, either binder optional."""
    term = unparen(term)
    if term.kind != "forall":
        raise Unreadable(f"conjunct `{term.text}`")
    names = [name for name, _ in term.binders]
    for name, typ in term.binders:
        if typ is not None and unparen(typ).text not in ("SpuriousCfg", "Z"):
            raise Unreadable(f"`{term.text}`: binder {name} : {typ.text}")
    found = refusal(term.parts[0], unit, names)
    if found is None:
        raise Unreadable(f"`{term.text}`: not `forall cfg lim, ~ REFUSAL ...`")
    if set(names) - found[6]:
        raise Unreadable(f"`{term.text}`: binds {', '.join(sorted(set(names) - found[6]))} "
                         "beyond the configuration and the limit")
    return found


def own_entries(term):
    """`exists ys, ...` whose every valid_entry is over an entry it binds itself, so it
    says nothing of the outer entry."""
    term = unparen(term)
    if term.kind != "exists":
        return False
    names = {name for name, _ in term.binders}
    toks = tokenize(term.text)
    for n, (kind, word) in enumerate(toks):
        if kind == "id" and word in ("valid_entry", "Run.valid_entry"):
            if n + 2 >= len(toks) or toks[n + 1][0] != "id" or toks[n + 2][1] not in names:
                return False
    return True


def existential(term, unit):
    """`exists <binders>, C1 /\\ ... /\\ Cn`: one point per valid_entry."""
    bound = []
    parts = []
    while True:
        term = unparen(term)
        if term.kind == "exists":
            bound += [name for name, _ in term.binders]
            term = term.parts[0]
            continue
        found = conjuncts(term)
        if len(found) > 1 and found[-1].kind == "exists":
            # C1 /\ exists y, C2 is exists y, C1 /\ C2 when y is not a name C1 uses
            prior = set().union(*(identifiers(c) for c in found[:-1]))
            clash = [name for name, _ in found[-1].binders if name in bound or name in prior]
            if clash:
                raise Unreadable(f"nested `exists` over {', '.join(clash)}, a name already in use")
            parts += found[:-1]
            term = found[-1]
            continue
        parts += found
        break
    entries, predicates, refusals = [], [], []
    for part in parts:
        part = unparen(part)
        head = lps_name(part.parts[0]) if part.kind == "app" else None
        if head == "valid_entry":
            if len(part.parts) != 4:
                raise Unreadable(f"`{part.text}`: valid_entry takes 3 arguments")
            entry = (image_of(part.parts[1], unit), unparen(part.parts[2]).text, unparen(part.parts[3]).text)
            if entry[1] not in bound or entry[2] not in bound:
                raise Unreadable(f"`{part.text}` is not over an entry and an input the `exists` binds")
            entries.append(entry)
        elif head in PREDICATES and len(part.parts) == 2:
            predicates.append((head, unparen(part.parts[1]).text))
        elif REFUSAL_NAME_RE.search(part.text):
            found = refusal(part, unit, ()) or quantified_refusal(part, unit)
            if found[4] not in bound or found[5] not in bound:
                raise Unreadable(f"`{part.text}` is not over an entry and an input the `exists` binds")
            refusals.append(found)
        elif VALID_ENTRY_RE.search(part.text) and not own_entries(part):
            raise Unreadable(f"conjunct `{part.text}`")
    points = []
    for image, entry, inp in entries:
        if entry != inp:
            points.append(Point(image, frozenset(p for p, arg in predicates if arg == inp),
                                tuple(r[:4] for r in refusals if r[4:6] == (entry, inp)), pairs.EXISTENTIAL))
    return tuple(points)


def universal(term, unit):
    """`forall <binders>, valid_entry IMG E I -> PRED I -> forall cfg lim, ~ REFUSAL ...`."""
    leading, trailing, hypotheses = [], [], []
    while True:
        term = unparen(term)
        if term.kind == "forall":
            for name, typ in term.binders:
                kind = unparen(typ) if typ is not None else None
                if kind is None or (kind.kind == "id" and kind.name in VARIABLE_TYPES):
                    (trailing if hypotheses else leading).append(name)
                elif kind.kind == "id":
                    raise Unreadable(f"binder {name} : {typ.text}")
                elif trailing:
                    raise Unreadable(f"hypothesis `{typ.text}` after the configuration/limit binders")
                else:
                    hypotheses.append(typ)
            term = term.parts[0]
        elif term.kind == "imp":
            if trailing:
                raise Unreadable(f"hypothesis `{term.parts[0].text}` after the configuration/limit binders")
            hypotheses.append(term.parts[0])
            term = term.parts[1]
        else:
            break
    entry = predicate = None
    for hyp in hypotheses:
        hyp = unparen(hyp)
        head = lps_name(hyp.parts[0]) if hyp.kind == "app" else None
        if head == "valid_entry" and entry is None and len(hyp.parts) == 4:
            entry = (image_of(hyp.parts[1], unit), unparen(hyp.parts[2]).text, unparen(hyp.parts[3]).text)
        elif head in PREDICATES and predicate is None and len(hyp.parts) == 2:
            predicate = (head, unparen(hyp.parts[1]).text)
        else:
            raise Unreadable(f"hypothesis `{hyp.text}`")
    if entry is None or predicate is None:
        raise Unreadable("not `forall ..., valid_entry IMG E I -> PRED I -> ~ REFUSAL ...`")
    image, e, i = entry
    if e not in leading or i not in leading or e == i or predicate[1] != i:
        raise Unreadable(f"valid_entry and {predicate[0]} are not over one bound entry and input")
    others = [name for name in leading + trailing if name not in (e, i)]
    found = refusal(term, unit, others)
    if found is None:
        raise Unreadable(f"conclusion `{term.text}` is not `~ REFUSAL ...`")
    if found[4:6] != (e, i):
        raise Unreadable(f"conclusion `{term.text}` is not over {e} and {i}")
    if set(others) - found[6]:
        raise Unreadable(f"binds {', '.join(sorted(set(others) - found[6]))} beyond the entry, "
                         "the input, the configuration and the limit")
    return (Point(image, frozenset((predicate[0],)), (found[:4],), pairs.UNIVERSAL),)


def statement_images(toks, unit):
    """The images an unread statement's refusals are over (None: unreadable).

    A theorem covers a statement only through a refusal over the statement's image,
    so an unread theorem whose refusals are all over other images cannot cover it.
    """
    out = set()
    for n, (kind, word) in enumerate(toks):
        name = word.rsplit(".", 1)[-1]
        if kind != "id" or name not in REFUSALS:
            continue
        j = n + 1
        if name == SCFG and j < len(toks):
            if toks[j][1] == "(":
                depth = 0
                while j < len(toks):
                    depth += {"(": 1, ")": -1}.get(toks[j][1], 0)
                    j += 1
                    if not depth:
                        break
            else:
                j += 1
        try:
            if j >= len(toks) or toks[j][0] != "id":
                raise Unreadable("no image")
            out.add(image_key(toks[j][1], unit))
        except Unreadable:
            out.add(None)
    return frozenset(out or {None})


def statement_term(toks):
    """The term a declaration's header states, from the tokens after its name (`Header.tokens`): its binders as a
    `forall`, then `:` and its type, up to the end or a `:=` body."""
    parser = Parser(toks)
    binders = parser.binders(header=True)
    parser.expect(":")
    term = parser.term()
    if not parser.done() and parser.peek() != ":=":
        raise Unreadable(f"cannot read `{render(toks[parser.i:parser.i + 6])}`")
    return Term("forall", term.text, parts=(term,), binders=binders) if binders else term


def read_candidate(header, unit, under_binders):
    """Points of a candidate's statement (its Header), or Unreadable."""
    if header.name is None:
        raise Unreadable("cannot read the declaration header")
    if under_binders:
        raise Unreadable("under Variable/Hypothesis/Context binders")
    if header.tokens is None:
        raise Unreadable(header.unlexed)
    toks = header.tokens
    if any(kind == "id" and word in ("let", "match") for kind, word in toks):
        raise Unreadable("`let`/`match` in the statement")
    term = unparen(statement_term(toks))
    if term.kind == "exists":
        return existential(term, unit)
    if term.kind == "forall":
        return universal(term, unit)
    raise Unreadable("neither `exists ..., ... /\\ ...` nor `forall ..., ... -> ~ ...`")


@dataclass(frozen=True)
class Header:
    """A candidate's statement, read once (`read_header`): its text; the name HEADER_RE reads in it; its text after
    the name (`body`); and the tokens `tokenize` reads in the body, or None with what `tokenize` cannot read
    (`unlexed`).  One rule for a text HEADER_RE does not match: it has no name and no header, so nothing reads one in it
    (`read_candidate` leaves it unread for that, `witness_like` reads it by REFUSED_RE alone, `read_header` finds no
    end of its type in it), and its body is the whole text, which what reads a statement's text after the name or its
    tokens reads (`redefinition`, `implicit_holds`, `statement_images`, the prefilter's texts in `take`)."""
    text: str
    name: str
    body: str
    tokens: tuple
    unlexed: str = None


def read_header(text):
    """The Header of a declaration's text after its lead, `normalize`d: its statement, the text up to the body an
    Example or a Definition may give (`:= ...`), where the parser finds the end of its type, as it is written there
    (the text Rocq lexes, never one the tokenizer renders); the whole text when it cannot.  HEADER_RE is matched and
    the text after the name lexed once, and the statement's tokens are those before the body."""
    m = HEADER_RE.fullmatch(text)
    name, body = (m[1], m[2]) if m else (None, text)
    try:
        toks = lex(body)
    except Unreadable as error:
        return Header(text, name, body, None, str(error))
    tokens = tuple((kind, word) for kind, word, _ in toks)
    if m:
        parser = Parser(tokens)
        try:
            parser.binders(header=True)
            if parser.peek() == ":":
                parser.take()
                parser.term()
        except Unreadable:
            return Header(text, name, body, tokens)
        if parser.peek() == ":=":
            at = toks[parser.i][2]
            return Header(text[:m.start(2) + at].rstrip() + ".", name, body[:at].rstrip(), tokens[:parser.i])
    return Header(text, name, body, tokens)


def witness_like(header):
    """valid_entry and a negated refusal in a statement (its Header): what makes a declaration a candidate.  REFUSED_RE
    finds one in the text, so a statement the parser cannot read is listed; and a statement the parser reads has one
    when its term holds one (`negated_refusal`), so every statement the rule can count is a candidate, whatever
    spelling of `~` REFUSED_RE misses.  So is one that binds a name the census reads by its spelling (Refused),
    which may then spell `~` any way."""
    text = header.text
    if not VALID_ENTRY_RE.search(text):
        return False
    if REFUSED_RE.search(text):
        return True
    if header.name is None or header.tokens is None or not REFUSAL_NAME_RE.search(text):
        return False
    try:
        return negated_refusal(statement_term(header.tokens))
    except Refused:
        return True
    except Unreadable:
        return False


#: A run of white space but plain spaces (a tab, a newline, a form feed, a non-breaking space ...), which `candidate`
#: makes one space in a reason.
_BREAK_RE = re.compile(r"[^\S ]+")


def candidate(file, rel, line, name, modules, unit, header, under_binders, why=None, basis=()):
    """The Candidate of the statement `header` (its Header), declared in `modules`: read, or unread for `why`, read from
    `basis` (`Candidate.basis`), or for what the rule cannot read.  The reason's white space is joined here, once, so
    that it is one cell of a TSV row: a raw path or a link's target may hold a tab or a newline, and each run of white
    space but spaces is made one space (_BREAK_RE); its spaces stay as its parts give them (`_quoted` has joined a
    command's)."""
    found = Candidate(file, rel, line, name, unit, modules, header.text)
    if not why:
        try:
            found.points = read_candidate(header, unit, under_binders)
            return found
        except Unreadable as error:
            why = str(error)
    found.reason = _BREAK_RE.sub(" ", why)
    found.basis = tuple(basis)
    found.images = statement_images(header.tokens or (), unit)
    return found


def _hidden_blank(header, src):
    """The Header `header` that `read_header` reads in a declaration's raw text after its lead `src`, `normalize`d, with
    no tokens where the code of `src` holds a character Python reads as white space and Rocq does not (rocqparse's
    HIDDEN_BLANK_RE), which `normalize` joins as white space: `-> False\\u00a0` is no `False` to Rocq, and would be
    Logic.False to the parser.  So no rule reads its statement or its tokens, as for a text the tokenizer cannot read
    (`read_candidate`, `redefinition`, `implicit_holds`, `statement_images`); its text and its name stay."""
    found = HIDDEN_BLANK_RE.search(blank_text(src, strings=False))
    return header if found is None else replace(
        header, tokens=None, unlexed=f"U+{ord(found[0]):04X} in the statement, which Rocq reads as no white space")


#: The commands that bind a section's names (`hidden_binder`), each by its first word after its lead.
SECTION_BINDER_KW = ("Variable", "Variables", "Hypothesis", "Hypotheses", "Context")
#: The items of parse_file's for a section's binders: `candidate_statements` marks a frame with one, and
#: `hidden_binder` hides every binder sentence that starts none.
BINDER_ITEMS = ("variable", "context", "hypothesis")


def hidden_binder(vf):
    """The reason every candidate of the parsed file `vf` is unread for, or None: its first sentence, a proof's too,
    whose first word after its lead (`command_head`) is one of SECTION_BINDER_KW, under no `Fail` (or `Succeed`,
    `Lead.undone`), and that starts no binder item of parse_file's: a sentence in a proof extent, which parse_file reads
    as the proof's, or a binder that it reads as another command (`Context(H : False).`).  Rocq 9.2 binds its name in
    both."""
    if not any(word in vf.blank for word in SECTION_BINDER_KW):      # no sentence can start with one
        return None
    items = {item.start for item in vf.items if item.kind in BINDER_ITEMS}
    for start, end in split_sentences(vf.blank):
        lead, word = command_head(vf.blank[start:end])
        if word in SECTION_BINDER_KW and not lead.undone and start not in items:
            return f"its file holds `{word}` at line {vf.lineno(start)}, a binder that the census does not read"
    return None


def candidate_statements(file, rel, src):
    """The statements of one proof-library file's candidates, each (line, name, the modules it is declared in, its
    Header (`read_header`), whether it is under section binders, the reason it is unread for or None): a declaration of
    CANDIDATE_KW whose statement is witness-like (`witness_like`) and whose proof is closed (CLOSED), closed by `Save`,
    or ends where the rule cannot tell; and one inside another declaration's proof extent whose header HEADER_RE
    reads.  Each is named as its raw text writes the name (_NAME_RE, with Rocq's blanks: `Theorem w\\u00a0x` is named
    `w\\u00a0x`), and its Header is `_hidden_blank`'s.  One declared inside a `Module Type` named by a head is unread
    (`_head_module_type`), in a file whose scopes and proof extents parse_file reads as Rocq does (`_misread`); in
    another, layer 1 refuses the type by its name.  In a file with a `hidden_binder`, or whose declaration extent
    holds a Section, Module or End sentence under no Fail or Succeed (parse_file reads no scope), each is unread too."""
    vf = parse_file(file, rel, src=src)
    misread = cache(partial(_misread, vf))      # read only for a module type named by a head
    frames = [False]      # per open section (the file first): binders seen
    types = []      # per open module (parse_file's `modules`): the reason for a module type named by a head, or None
    out = []
    scope = None      # the reason of the first Section, Module or End sentence in a declaration's extent
    for item in vf.items:
        if item.kind == "section_open":
            frames.append(False)
        elif item.kind == "section_close" and len(frames) > 1:
            frames.pop()
        elif item.kind == "module_open":
            types.append(_head_module_type(vf, item, misread))
        elif item.kind == "module_close":
            types.pop()
        elif item.kind in BINDER_ITEMS:
            frames[-1] = True
        elif item.kind == "decl":
            inner, typed = item.inner, next(filter(None, types), None)
            for start, end, lead, word in inner:
                if scope is None and word in SCOPE_KW:      # a Section, Module or End that this extent hides
                    scope = (f"its file holds `{word}` at line {vf.lineno(start)} in a declaration's extent, "
                             "a scope that the census does not read")
                # a declaration inside another's proof extent is no item of parse_file's: listed, never read
                header = read_header(normalize(vf.src[start + lead.end:end]))
                if header.name is not None and witness_like(header):
                    outer = declared_name(vf, item) or f"a {item.kw} whose name the census cannot read"
                    why = f"proof extent unreadable: inside the proof of {outer} (line {item.line})"
                    name = _NAME_RE.match(vf.blank, start + lead.end + len(word))
                    out.append((vf.lineno(start), name[1] if name else header.name, tuple(item.modules),
                                _hidden_blank(header, vf.src[start + lead.end:end]), any(frames), why))
            if item.kw not in CANDIDATE_KW:
                continue
            header = read_header(normalize(item.stmt[item.lead.end:]))
            if not witness_like(header):
                continue
            header = _hidden_blank(header, item.stmt[item.lead.end:])
            if inner:
                why = (f"proof extent unreadable: it holds `{inner[0][3]}` at line {vf.lineno(inner[0][0])}, "
                       "so where its proof ends is not known")
            elif item.terminator is None:
                why = "proof extent unreadable: no sentence of the file ends its proof"
            elif item.terminator == "Save":
                why = "closed by `Save`, which declares the proof under another name"
            elif item.terminator not in CLOSED:
                continue
            elif item.lead.program:
                why = "Program: its obligations can be closed by `Admit Obligations`, which the census does not read"
            else:
                why = None
            out.append((item.line, declared_name(vf, item) or header.name, tuple(item.modules), header, any(frames),
                        "; ".join(filter(None, (why, typed))) or None))
    hidden = (hidden_binder(vf) or scope) if out else None
    if hidden:      # a name bound or a scope opened where the census does not read it: no candidate of the file is read
        out = [(*found, "; ".join(filter(None, (why, hidden)))) for *found, why in out]
    return out


def scan(file, rel, unit, found, redefined=(), refusal=None, basis=()):
    """The candidates of one proof-library file, from its `candidate_statements` `found`, each unread for its reason
    there (read from `basis`, its unit's causes where the census reads none of the unit: `read_units`); for the reason
    layer 1 gives for its statement at its line (`refusal`, `Library.refusal` for the file), if any; and with
    `redefined`, its unit's `redefinitions` [(file, line, what, names or tokens, its sentence)], one whose statement
    holds a name or a token of one is unread for it too (`redefinition`).  Each of the latter two is (its reason, what
    it is read from) or None, and the candidate's basis is each reason's, in its reason's order."""
    out = []
    for line, name, modules, header, under_binders, why in found:
        reasons = [given for given in ((why, basis), refusal and refusal(line, header), redefinition(redefined, header))
                   if given and given[0]]
        out.append(candidate(file, rel, line, name, modules, unit, header, under_binders,
                             "; ".join(reason for reason, _ in reasons) or None,
                             [part for _, parts in reasons for part in parts]))
    return out


# --------------------------------------------------------------- redefinitions

#: Commands that declare the names of a binder list (`Parameters x False : Prop.`), and other commands that declare
#: the name after their keyword (`Canonical Structure`, `Coercion`, `Scheme`, `Combined Scheme`, `Primitive`).
BINDER_DECL_KW = ("Parameter", "Parameters", "Axiom", "Axioms", "Conjecture", "Conjectures")
OTHER_DECL_KW = ("Canonical", "Coercion", "Scheme", "Combined", "Primitive")
#: The keywords before a name the command declares: rocqparse's declarations (but Goal, which names nothing), Let,
#: abbreviations (`Notation False := True.`), the two lists above, and `Save` and `Defined`, after which a proof's
#: last sentence may name what it declares (`Defined False.` declares the proof as `False`).
NAMING_KW = (tuple(kw for kw in DECL_KW if kw != "Goal") + ("Let", "Notation", "Abbreviation") + BINDER_DECL_KW
             + OTHER_DECL_KW + ("Save", "Defined"))
#: The commands whose string is a notation, and those whose `where` clause may give one (a type or a fixpoint): the
#: commands a notation string is in, with `Let`, the command word of a `Let Fixpoint` and a `Let CoFixpoint`, whose
#: `where` clause Rocq 9.2 takes too (a plain `Let` takes none).
NOTATION_KW = ("Notation", "Infix", "Reserved", "Abbreviation")
WHERE_KW = TYPE_KW + ("Fixpoint", "CoFixpoint")
NOTATION_COMMANDS = NOTATION_KW + WHERE_KW + ("Let",)
#: The theorem keywords (Rocq's `thm_token`), which declare a mutual statement after each `with` (`Lemma x : A with
#: y : B.`).
THEOREM_KW = tuple(kw for kw in PROOF_KW if kw != "Goal")
#: The commands that declare a name after each `with` that nests in nothing (`outer_text`): mutual types, fixpoints
#: and theorems, and `Let Fixpoint`.
MUTUAL_KW = WHERE_KW + THEOREM_KW + ("Let",)
#: What stands before a constructor in a type's text where it nests in nothing (`outer_text`): its body's `:=` and a
#: constructor's `|`; after them, and after a `with`, `redefinitions` reads a constructor's and a block's name, and a
#: type's fields as rocqparse's `record_fields` reads them.  What stands before a field too: a field block's `{` and a
#: field's `;`, after which the byte prefilter reads a name (`may_redefine`), past the attributes a field may carry.
CONSTRUCTOR_SEPARATORS = (":=", "|")
TYPE_SEPARATORS = CONSTRUCTOR_SEPARATORS + ("{", ";")
_AFTER_RE = re.compile(r"(?:" + TOKEN_BEFORE + r"with" + ROCQ_BLANK + r"+|(?:"
                       + "|".join(map(re.escape, CONSTRUCTOR_SEPARATORS)) + r")" + ROCQ_BLANK + r"*)("
                       + ROCQ_IDENT + r")")
_MUTUAL_RE = re.compile(TOKEN_BEFORE + r"with" + ROCQ_BLANK + r"+(" + ROCQ_IDENT + r")")
#: A notation command's string, after its lead (`Reserved Notation "x /\ y"`); the words a `where` clause's strings
#: follow (the one after `where` and each after `and`, Rocq's `decl_notations`; rocqparse's WHERE_RE finds a clause),
#: and a string after one.
_NOTATION_STRING_RE = re.compile(r'(?:Reserved\s+)?(?:Notation|Infix)\s*"((?:[^"]|"")*)"')
_WHERE_WORD_RE = re.compile(TOKEN_BEFORE + r"(?:where|and)" + TOKEN_AFTER)
_STRING_AFTER_RE = re.compile(r'\s*"((?:[^"]|"")*)"')
#: The name a command declares, read as a whole Rocq identifier (ROCQ_IDENT) from its text, where parse_file and
#: the index read an ASCII prefix: after a declaration's keyword, a `Let` (`Let Fixpoint` too), an abbreviation's
#: `Notation` or `Abbreviation`, and the other commands that declare the name after their keyword, each after Rocq's
#: blanks (ROCQ_BLANK): `Definition \u00a0False` declares `\u00a0False`, which `_words` compares.
_NAME_RE = re.compile(ROCQ_BLANK + r"*(" + ROCQ_IDENT + r")")
_LET_NAME_RE = re.compile(r"Let" + ROCQ_BLANK + r"+(?:(?:Co)?Fixpoint" + ROCQ_BLANK + r"+)?(" + ROCQ_IDENT + r")")
_ABBREVIATION_RE = re.compile(r"(?:Notation|Abbreviation)" + ROCQ_BLANK + r"+(" + ROCQ_IDENT + r")")
_NAMED_RE = re.compile(r"(?:Canonical(?:" + ROCQ_BLANK + r"+Structure)?|Coercion|(?:Combined" + ROCQ_BLANK
                       + r"+)?Scheme|Primitive)" + ROCQ_BLANK + r"+(" + ROCQ_IDENT + r")")
_MODULE_NAME_RE = re.compile(r"(?:Declare" + ROCQ_BLANK + r"+)?" + MODULE_PREFIX + "(" + ROCQ_IDENT + ")")
#: The whole name (ROCQ_IDENT) of the scope a `Section`, a module command or an `End` opens or closes (`_misread`).
_SCOPE_NAME_RE = re.compile(r"(?:(?:Section|End)" + ROCQ_BLANK + "+|" + MODULE_PREFIX + ")(" + ROCQ_IDENT + ")")
#: A `Module Type` command's start, as MODULE_PREFIX reads its `Type`: after Rocq's blanks, and before one
#: (`Module Type\u00a0X` is the module `Type\u00a0X`).  Rocq gives a name declared in a module type no meaning outside
#: it (Rocq 9.2: after `Module Type Logic. Parameter False : Prop. End Logic.`, `Logic.False` is Corelib's False), so
#: its own name is no module that a rebinding of a name the census reads passes through outside it, where the census
#: knows its scope (in a file not `_misread`; a candidate inside it is unread, `_head_module_type`); the names it
#: declares count all the same, since an `Include` of it declares them again.
_MODULE_TYPE_RE = re.compile(r"Module" + ROCQ_BLANK + r"+Type" + ROCQ_BLANK)
#: The name a proof's last sentence declares it under, `Save <name>` or `Defined <name>`, at the end of a parsed
#: declaration's text; and what `_proof_extents` blanks.
_RENAMED_RE = re.compile(TOKEN_BEFORE + r"(?:Save|Defined)" + ROCQ_BLANK + r"+(" + ROCQ_IDENT + r")" + ROCQ_BLANK
                         + r"*\.\Z")
_NOT_NEWLINE_RE = re.compile(r"[^\n]")
#: A word a command `redefinitions` reads starts with (a declaration, Let, Goal, a notation, a binder list, the other
#: naming commands, a module): a proof extent that holds none declares nothing it reads, and is not parsed.  `Save` and
#: `Defined` are none of them: one inside an extent ends a declaration of it, whose keyword is one.
_DECLARING_RE = re.compile(TOKEN_BEFORE + r"(?:" + "|".join(sorted((set(NAMING_KW) | set(NOTATION_KW)
                                                                    | {"Goal", "Module", "Declare"}) - {"Save", "Defined"}))
                           + r")" + ROCQ_IDENT_AFTER)
#: A Rocq numeral (Rocq's `number`, unsigned): decimal or hexadecimal, with a fraction and an exponent.
NUMERAL_RE = re.compile(r"[0-9][0-9_]*(?:\.[0-9_]+)?(?:[eE][+-]?[0-9][0-9_]*)?"
                        r"|0[xX][0-9A-Fa-f][0-9A-Fa-f_]*(?:\.[0-9A-Fa-f_]+)?(?:[pP][+-]?[0-9][0-9_]*)?")


def declared_name(vf, item):
    """A parsed declaration's name as a whole Rocq identifier (ROCQ_IDENT), read from its text after its keyword; or
    None.  parse_file's `item.name` is the name's ASCII prefix, as the index reads every name."""
    m = _NAME_RE.match(vf.blank, item.start + item.lead.end + len(item.kw))
    return m[1] if m else None


def _misread(vf):
    """Whether parse_file may read a scope of the parsed file `vf` otherwise than Rocq 9.2, or take a command of it into
    a proof extent, where it is no item of the file, so that the census knows neither a module type's scope nor what
    it declares (README.md, "The group census", gives Rocq 9.2's reading of each case): a declaration whose keyword is
    no theorem's (PROOF_KW) with no `:=` outside brackets (parse_file's `_find_top`), which parse_file reads as one
    that opens a proof up to the next terminator (Rocq 9.2 opens none at `Inductive E : Prop.`); a proof extent that
    holds a command (COMMAND_WORDS, after its lead) other than `Proof` and its end; a sentence that starts with a word
    of SCOPE_KW, other than, with no lead, one that opens a scope to parse_file under its whole name (_SCOPE_NAME_RE),
    with no `<` but in `<:` (Rocq 9.2 refuses `Module M <<: U.`), and an End whose whole name is the name parse_file
    stored for the scope open innermost, of its kind (it stores an ASCII prefix: `Logic` at `Module Logicé.`, and
    closes it at `End Logicé.`), and a module alias, one `:=` that nests in nothing (`assigns`) and no `with` (Rocq 9.2
    opens a scope at `Module M (X : T with Definition t := nat).` and at `Module éM.`, where parse_file opens none);
    and a scope open at the end of the file."""
    for item in vf.decls():
        extent = vf.blank[item.start + len(item.stmt):item.end]
        if item.kw not in PROOF_KW and item.terminator != ":=" or any(
                command_head(extent[start:end])[1] in _HIDDEN_WORDS for start, end in split_sentences(extent)):
            return True
    scopes = []     # (section or module, the name parse_file stored) of each scope it has open, the innermost last
    for item in vf.items:
        text = "" if item.kind == "decl" else vf.blank[item.start:item.end]     # a declaration starts with its keyword
        lead, word = command_head(text)
        if word in SCOPE_KW:
            kind, _, how = item.kind.partition("_")
            name = not (lead.words or lead.attributes or lead.in_proof) and _SCOPE_NAME_RE.match(text, lead.end)
            if name and how == "open" and name[1] == item.name and "<" not in text.replace("<:", ""):
                scopes.append((kind, item.name))
            elif name and how == "close" and scopes[-1:] == [(kind, name[1])]:
                scopes.pop()
            elif not (word == "Module" and item.kind == "other" and text.count(":=") == 1 and assigns(text)
                      and not _WITH_RE.search(text)):
                return True
    return bool(scopes)


def _module_name(blank, at, misread):
    """The module that the module command at `at` of a blanked text declares, as _MODULE_NAME_RE reads its name; None
    for a `Module Type` named by a head (_MODULE_TYPE_RE) in a file that is not `misread` (`_misread`), where the
    census knows its scope, which declares none."""
    name = _MODULE_NAME_RE.match(blank, at)
    if name and not MODULE_HEADS.isdisjoint(_words(name[1])) and _MODULE_TYPE_RE.match(blank, at) and not misread():
        return None
    return name


def _module_word_at(blank, item):
    """Where the first word, `Module`, of the command of a module_open `item` of the blanked text `blank` starts: after
    its lead (`command_head`), where _MODULE_TYPE_RE and _MODULE_NAME_RE read it."""
    return item.start + command_head(blank[item.start:item.end])[0].end


def _head_module_type(vf, item, misread):
    """The reason a candidate declared inside the scope that the module_open `item` of a parsed file opens is unread
    for, where it is a `Module Type` named by a head (_MODULE_TYPE_RE, MODULE_HEADS) in a file that is not `misread`
    (`_misread`, where layer 1 refuses the type by its name), or None.  Inside it, Rocq reads a name through the type's
    own name, one an `Include` gives it too (Rocq 9.2: in `Module Type Logic. Include T.`, `Logic.False` is T's
    `False`), which the census does not follow."""
    at = _module_word_at(vf.blank, item)
    named = _MODULE_TYPE_RE.match(vf.blank, at) and _MODULE_NAME_RE.match(vf.blank, at)
    if named is None or MODULE_HEADS.isdisjoint(_words(named[1])) or misread():
        return None
    return f"declared in a module type the census reads a name by, `Module Type {named[1]}` (line {item.line})"


#: A run of a name that holds no mark, no non-breaking space and no other white space (`\w`, `'` and a path's `.`):
#: what `normalize`, the ASCII tokenizer and a name read by its spelling show of it.
_WORD_RUN_RE = re.compile(r"[\w'.]+")


def _words(name, marks=True):
    """The words a name the census reads whole (ROCQ_IDENT, or a path of them) may be where it is compared with what
    `normalize` or the ASCII tokenizer reads (a statement's text and tokens), or with a name the census reads by its
    spelling (DECLARED, MODULE_HEADS, READ_SHORT_NAMES, a coercion's class): none for None; the name itself where it
    holds no mark, no non-breaking space and no other white space; else each of its runs (_WORD_RUN_RE: `False\\u00a0`,
    `\\u00a0False` and `False\\u0323` may be `False`).  With `marks` False (a Definition's name, a field and a scope
    key), a mark is a character of the name and only white space splits it: Rocq 9.2 reads such a name as its own
    where it lexes the mark as one of an identifier (U+0323: test_groups_layer2's
    test_the_census_reads_each_name_it_reports_as_a_whole_identifier and
    test_a_marked_scope_key_and_marked_tactics_read_as_rocq_9_2_reads_them), and fails at a mark it calls Unknown
    (U+0903), where the gate's compile rejects the file (README.md, the group census's step 3)."""
    if not name:
        return []
    return _WORD_RUN_RE.findall(name) if marks else name.split()


#: A character Rocq 9.2 lexes as neither a blank nor one of an identifier, and fails at unless a notation starts
#: there: one of HIDDEN_BLANK_RE but the non-breaking space, which is a letter to Rocq (a vertical tab, U+2003).
_STRAY_BLANK_RE = re.compile(r"[^\S\u00a0" + ROCQ_BLANKS + "]")
#: A character `_words` may split a name at, a mark or a non-breaking space (one of ROCQ_IDENT_CONT that _WORD_RUN_RE
#: is not), or one of HIDDEN_BLANK_RE: `may_redefine` parses a file that holds one.
_SPLIT_RE = re.compile(r"(?![\w'])" + ROCQ_IDENT_CONT_RE.pattern + "|" + HIDDEN_BLANK_RE.pattern)
#: A run of non-ASCII characters: `may_redefine` reads _SPLIT_RE in these alone, and HIDDEN_BLANK_RE in a whole text,
#: so that it tests no ASCII character against _SPLIT_RE's marks.
_NON_ASCII_RE = re.compile(r"[^\x00-\x7f]+")


def lexed(token):
    """Whether a notation's token is a symbol that Rocq, once the notation declares it, lexes whole, longest match
    first, where the tokenizer splits it (`/\\~`, `-->`, `~~>`, `%type`): no token of TOKENIZER_TOKENS, no identifier
    in Rocq's sense (ROCQ_IDENT, Unicode letters too: `'φ'`), no numeral (the `2` of `"x ^ 2"`), and not the `..` of
    a recursive notation.  It changes how Rocq reads any text that holds it.  A declared identifier is a keyword only
    where a whole identifier is it, so it matters only as a name of DECLARED (`notation_redefines`)."""
    return (bool(token) and token != ".." and token not in TOKENIZER_TOKENS and not ROCQ_IDENT_RE.fullmatch(token)
            and not NUMERAL_RE.fullmatch(token))


def notation_redefines(string):
    """The names of DECLARED and the tokens a notation string may give another meaning, as a set (empty: none): a
    name it starts with, quoted or not (`"'False'"`), or quotes (`"x -> 'False'"`); each token of SPELLED_TOKENS it
    holds anywhere, quoted or not (`"x /\\ y"`, `"'/\\'"`, `"x ~ y"`, `"'exists' x .. y , p"`); and each token it
    holds that Rocq then lexes whole (`lexed`: `"x /\\~ y"`, `"x %type"`, `"~x"`, `"x --> y"`).  An unquoted name
    after the start is a variable; so is an unquoted `exists` or `forall` to Rocq, which this counts all the same.  A
    token is what white space separates, as Rocq splits a notation string, its quotes stripped."""
    tokens = string.split()
    out = {token.strip("'") for token in tokens
           if token.strip("'") in SPELLED_TOKENS or lexed(token.strip("'"))
           or (token.startswith("'") and token.strip("'") in DECLARED)}
    if tokens and tokens[0].strip("'") in DECLARED:
        out.add(tokens[0].strip("'"))
    return frozenset(out)


@dataclass(frozen=True)
class Declared:
    """A name or a module a proof-library command declares, by its full path: the logical name of its file's library
    (the unit's proofs/lib, or the harness's theory for a module of it a Require loads), the file's directories and stem
    under it, then the modules it is declared in, then its name (`redefinitions`)."""
    path: tuple
    module: bool = False

    def rebinds(self, name):
        """Whether the declaration may be what `name` (a name's components, as a statement spells it) means: a name
        whose components end the path, or, for a module, a name a prefix of whose components ends the path.  A
        `lim_source` in a module `M` of Other.v is `Other.M.lim_source`, which `Budgets.Standard.lim_source` does not
        name; a module `Budgets` is what the `Budgets` of `Budgets.Asan.lim_source` may mean."""
        if self.module:
            return any(name[:k] == self.path[-k:] for k in range(1, len(name)))
        return name == self.path[-len(name):]


def redefinitions(vf, prefix):
    """(line, what, the names or tokens it may give another meaning, the command's text) of each command of a parsed
    proof-library file that may give a name of DECLARED, a token of SPELLED_TOKENS or a token Rocq then lexes whole
    (`lexed`) another meaning, but none under `Fail` or `Succeed`, which declares nothing: one that declares the name
    (the name after a keyword of NAMING_KW, `Let Fixpoint` too, a name of a BINDER_DECL_KW list, a constructor or a
    `with` type of a type, a `with` block of a fixpoint, a theorem or a `Let Fixpoint`, each outside what nests in it,
    `outer_text`; a
    field of a type, as layer 1's refusal of a field reads it, rocqparse's `record_fields`: after any attributes, a
    definitional class's one field, a field of an `Inductive` with a record's syntax; none of a type whose fields it
    cannot read, which layer 1 refuses in the import closure), a module named by a head (MODULE_HEADS: `Module`, a
    functor, an alias, `Declare Module`; a `Module Type` is none in a file that is not `_misread`, where the census
    knows its scope), the modules a rebinding of a name the census reads must
    pass through and the only ones `may_redefine` parses a file for, and a notation (NOTATION_KW, or a `where` clause of
    WHERE_KW, a `Let Fixpoint` or a `Let CoFixpoint`) whose string `notation_redefines` finds one in: the string after
    `Notation` or `Infix` (`Reserved Notation`, `Reserved Infix`) after the command's lead, which may hold a string of
    its own (`Redirect "file"`), or each string of a `where` clause (after `where` and after each `and` of the
    command's code, `where_strings`).  A
    declared name or module is recorded by its full path (`Declared`): `prefix`, the logical name of the file's library
    (the unit's proofs/lib's, or the harness's theory's, `Library.module`), the file's path under the library's
    directory (`vf.module`), its modules and its name.  Each name is read from the command's text as a whole Rocq
    identifier (`declared_name`, _NAME_RE, ...), where parse_file reads its ASCII prefix: `Definition Falseα := True.`
    declares no `False`.  Each is compared by its words (`_words`), each word once: `Definition False\\u00a0 := True.`
    and `Lemma False\\u0323 : True.` may declare `False`, the run of it `normalize` and the tokenizer show; a
    Definition's marked name and a marked field, a definitional class's too (`Class C := f\\u0323 : T.`, which only
    `record_fields` reads), are their own, as Rocq 9.2 reads them where it lexes the mark (`_words`' `marks`); and a
    command that holds a character of _STRAY_BLANK_RE, where Rocq fails, may declare each identifier its text holds.
    Variable, Context and
    Hypothesis bind a section's names, and a candidate under them is unread already.  A proof ended by `Save <name>`
    or `Defined <name>` declares that name (Rocq 9.2: after `Lemma x : Prop. Proof. exact True. Defined False.`, a
    file that requires the file proves `1 = 0 -> False` by `intros _; exact I`).  Each command inside a declaration's
    proof extent is read too (Rocq 9.2 takes a Definition or a Notation there, and keeps it after the proof), as one
    of the declaration's modules (`_proof_extents`).  The command's text is all of it (a declaration's with its proof),
    as `normalize` joins a statement (comments removed, its white space joined as `str.split` splits it), in UTF-8:
    what a verdict on a candidate it leaves unread is read from."""
    file = prefix + tuple(vf.module.removesuffix(".v").split("/"))
    misread = cache(partial(_misread, vf))      # read only for a module type named by a head
    out = []
    level, items = vf, [(item, tuple(item.modules)) for item in vf.items]
    while items:
        extents = []
        for item, scope in items:
            names, exact, modules, strings = [], [], [], []
            if item.kind == "decl":
                if item.kw != "Goal":
                    text = level.blank[item.start:item.start + len(item.stmt)]
                    stmt = outer_text(text)
                    (exact if item.kw == "Definition" else names).append(declared_name(level, item))
                    if item.kw in TYPE_KW:
                        # its fields, from its keyword; a definitional class's one field is the name after its `:=`
                        # too (`Class C := f : T.`)
                        record = record_fields(item.kw, text[item.lead.end:])
                        exact += [name for name, _, _ in (record[1] if record else ())]
                        # its constructors and `with` types; a record's by `record_fields`, so no field is one of them
                        names += (record[0] + _MUTUAL_RE.findall(stmt) if record and item.kw in RECORD_KW
                                  else _AFTER_RE.findall(stmt))
                    elif item.kw in MUTUAL_KW:
                        names += _MUTUAL_RE.findall(stmt)
                    if item.kw in WHERE_KW:
                        strings = where_strings(blank_text(item.stmt, strings=False))
                if item.terminator in ("Save", "Defined"):
                    renamed = _RENAMED_RE.search(level.blank, item.start, item.end)
                    names.append(renamed and renamed[1])
                start = item.start + len(item.stmt)
                if start < item.end and _DECLARING_RE.search(level.blank, start, item.end):
                    extents.append((start, item.end, scope))
            elif item.kind == "let":
                lead = command_head(level.blank[item.start:item.end])[0]
                name = _LET_NAME_RE.match(level.blank, item.start + lead.end)
                names = [name and name[1]] + _MUTUAL_RE.findall(outer_text(level.blank[item.start:item.end]))
                strings = where_strings(blank_text(item.text, strings=False))
            elif item.kind == "module_open":
                at = _module_word_at(level.blank, item)
                modules = [_module_name(level.blank, at, misread)]
            elif item.kind in ("notation", "other") and not item.lead.undone:   # `Reserved Infix` is other to parse_file
                lead = item.lead
                first = ROCQ_IDENT_RE.match(level.blank, item.start + lead.end)
                word = first[0] if first else None
                if word in NOTATION_KW:
                    name = _ABBREVIATION_RE.match(level.blank, item.start + lead.end)
                    found = _NOTATION_STRING_RE.match(blank_text(item.text, strings=False), lead.end)
                    names, strings = [name and name[1]], [found[1]] if found else []
                elif word in BINDER_DECL_KW + OTHER_DECL_KW:
                    rest = level.blank[item.start + lead.end:item.end].rstrip(ROCQ_BLANKS).rstrip(".")
                    if word in BINDER_DECL_KW:
                        names = [name for group in parse_binders(rest[len(word):], ROCQ_IDENT_RE) for name in group[0]]
                    else:
                        found = _NAMED_RE.match(rest)
                        names = [found[1]] if found else []
                elif word in ("Module", "Declare"):      # a module alias (`Module X := M.`) or `Declare Module X : T.`
                    modules = [_module_name(level.blank, item.start + lead.end, misread)]
            scope = file + scope
            declared = dict.fromkeys([word for name in names for word in _words(name)]
                                     + [word for name in exact for word in _words(name, marks=False)])
            heads = dict.fromkeys(word for named in modules for word in _words(named and named[1]))
            # where Rocq fails (_STRAY_BLANK_RE) any identifier may be a name
            if _STRAY_BLANK_RE.search(level.blank, item.start, item.end):
                unknown = {word for name in ROCQ_IDENT_RE.findall(normalize(item.text)) for word in _words(name)}
                declared |= dict.fromkeys(sorted(unknown & DECLARED))
                heads |= dict.fromkeys(sorted(unknown & MODULE_HEADS))
            found = ([(f"`{word}`", frozenset((Declared(scope + (word,)),))) for word in declared if word in DECLARED]
                     + [(f"`Module {word}`", frozenset((Declared(scope + (word,), module=True),)))
                        for word in heads if word in MODULE_HEADS]
                     + [(f'the notation `"{string}"`', spellings) for string in strings
                        for spellings in (notation_redefines(string),) if spellings])
            if found:
                sentence = normalize(item.text).encode("utf8")
                out += [(item.line, what, spellings, sentence) for what, spellings in found]
        level, items = _proof_extents(level, extents) if extents else (level, [])
    return out


def _proof_extents(vf, extents):
    """The commands of the proof extents `extents` [(start, end, modules)] of a parsed file's declarations, each from
    after the sentence that states the declaration to the one that ends its proof: (parse_file of the file's text
    with all else blanked to white space, newlines kept, so that lines and offsets are the file's; [(item, the modules
    of the declaration whose proof it is in)])."""
    parts, last = [], 0
    for start, end, _ in extents:
        parts += [_NOT_NEWLINE_RE.sub(" ", vf.src[last:start]), vf.src[start:end]]
        last = end
    parts.append(_NOT_NEWLINE_RE.sub(" ", vf.src[last:]))
    inner = parse_file(vf.path, vf.module, src="".join(parts))
    starts = [start for start, _, _ in extents]
    return inner, [(item, extents[bisect_right(starts, item.start) - 1][2]) for item in inner.items]


def _stems(words):
    """The words of `words` that hold no other of them, sorted, as bytes: a text holds a word of `words` only where
    it holds one of these."""
    return tuple(word.encode() for word in sorted(words) if not any(other != word and other in word for other in words))


#: Find, in a file's bytes, the stems of DECLARED's words (a word added to DECLARED is found too), a byte of a word,
#: one that cannot start it, and the rest of a word.
_STEMS = _stems(DECLARED)
_WORD_BYTES = frozenset(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_'")
_NOT_FIRST_BYTES = frozenset(b"0123456789'")
_WORD_END_RE = re.compile(rb"[A-Za-z0-9_']*")
_DECLARED_BYTES = frozenset(name.encode() for name in DECLARED)
#: A one-letter stem (`Z`) that no other word of DECLARED holds matters only as a whole word, which this finds where
#: the stem has no byte of a word, nor a `.` and a letter, after it: `Z` is far more often a part of a word
#: (`ZArith`) or a qualifier (`Z.add`) than a word, and a longer stem is found faster by `bytes.find`.
_WHOLE_STEMS = {stem: re.compile(re.escape(stem) + rb"(?![A-Za-z0-9_'\x80-\xff]|\.[A-Za-z_])") for stem in _STEMS
                if len(stem) == 1 and not any(word != stem and stem in word for word in _DECLARED_BYTES)}


def _stem_at(data, stem, i):
    """The offset of the next occurrence of `stem` in `data` from `i` that may be a word of DECLARED, or -1."""
    whole = _WHOLE_STEMS.get(stem)
    if whole is None:
        return data.find(stem, i)
    found = whole.search(data, i)
    return found.start() if found else -1


#: A module command's name where `Module` stands (`Module Type`, `Module Import` too): a file is parsed for one of
#: MODULE_HEADS, or one this cannot read (a non-ASCII letter after it), after MODULE_PREFIX in the blanked bytes.
_MODULE_BYTES_RE = re.compile(MODULE_PREFIX.encode() + b"(" + IDENT.encode() + rb")(?![A-Za-z0-9_'\x80-\xff])")
_READ_MODULE_BYTES = frozenset(name.encode() for name in MODULE_HEADS)
#: A file holds a keyword of BINDER_DECL_KW only where it holds one of these.
_BINDER_STEMS = _stems(BINDER_DECL_KW)
#: What may stand before a name a command declares: a keyword, a comment (`Definition (* c *) False`), or, in a
#: type or a fixpoint, what precedes a constructor, a field or a `with` block, and the `]` of an attribute a field
#: carries (`{ #[canonical=no] False : Prop }`).
_TAILS = tuple(kw.encode() for kw in NAMING_KW + ("*)",) + TYPE_SEPARATORS + ("with", "]"))
#: The keywords a notation string follows: `Notation` and `Infix` (after `Reserved` too), and a `where` clause's
#: `where` and `and`.
_STRING_KW = (b"Notation", b"Infix", b"where", b"and")
#: Rocq's white space (rocqparse's ROCQ_BLANKS): a non-breaking space is a character of a word.
_SPACE_BYTES = frozenset(ROCQ_BLANKS.encode())


def _before_attributes(text):
    """`text` without the attributes it ends with (`#[canonical=no]`, which a field may carry after a field block's `{`
    or a field's `;`), and the white space before them."""
    while text.endswith("]"):
        start = text.rfind("#[")
        if start < 0 or "]" in text[start:-1]:
            break
        text = text[:start].rstrip()
    return text


def _char_before(data, at):
    """The character of a file's bytes that ends at byte offset `at`, not 0: U+FFFD for bytes
    that are no UTF-8 character."""
    start = at - 1
    while start > max(at - 4, 0) and 0x80 <= data[start] < 0xc0:       # back to the character's first byte
        start -= 1
    return data[start:at].decode("utf8", errors="replace")[-1]


def _word_char(data, at, after):
    """Whether the character of a file's bytes just after its byte offset `at` (`after`), or just before it, is one of
    a word, as ROCQ_IDENT reads one (ROCQ_IDENT_CONT): a letter, a digit, `_`, `'`, a non-breaking space or a mark, a
    non-ASCII one's bytes included, and not a byte-order mark's or a symbol's; none past the file's ends."""
    if after:
        if at >= len(data):
            return False
        if data[at] < 0x80:
            return data[at] in _WORD_BYTES
        char = data[at:at + 4].decode("utf8", errors="replace")[0]
    else:
        if not at:
            return False
        if data[at - 1] < 0x80:
            return data[at - 1] in _WORD_BYTES
        char = _char_before(data, at)
    return ROCQ_IDENT_CONT_RE.match(char) is not None


def _space_start(data, at):
    """Where the white space (_SPACE_BYTES) that ends at a file's byte offset `at` starts."""
    while at and data[at - 1] in _SPACE_BYTES:
        at -= 1
    return at


def whole_word(data, at, size):
    """Whether the `size` bytes at a file's byte offset `at` are a whole word: no character of a word (`_word_char`)
    and no qualifying `.` just before them, and no character of a word just after (`\\ufeffModule` holds one;
    `Require\\u00a0X`, `\\u00a0Coercion`, `Module\\u0323` and `αModule` none)."""
    return not (_word_char(data, at, False) or data[at - 1:at] == b"." or _word_char(data, at + size, True))


def may_redefine(data, blank):
    """Whether `redefinitions` may find a command in a proof-library file's bytes, read before any parse, as the
    census reads every file of the proof library: True for a word of DECLARED after a keyword of NAMING_KW; after
    `:=`, `|`, `{`, `;` or `with` in a type (a field's past any attributes, `{ #[canonical=no] False`, as rocqparse's
    `record_fields` reads one), or `with` in a command of MUTUAL_KW; anywhere in a BINDER_DECL_KW
    command; for a `Module` or `Declare Module` command of a module of MODULE_HEADS, or one whose name it cannot read
    so (`_MODULE_BYTES_RE`); or a string after a keyword of _STRING_KW whose `notation_redefines` holds a name or a
    token other than one Rocq lexes whole, in a notation, a type, a fixpoint or a `Let Fixpoint` (NOTATION_COMMANDS).
    What stands before a word is read over Rocq's blanks (`Definition` and lines, then `False`); a file that holds a
    character of _SPLIT_RE (HIDDEN_BLANK_RE's anywhere, the others in a run of _NON_ASCII_RE) is parsed, since a name
    may hold one, and `_words` split it there (`Definition \\u00a0False` and `Lemma a\\u0323False` may declare
    `False`), where this byte reading reads no blank (`_space_start`) and no word's start.  A word in a comment or a
    string counts nowhere (`blank`, the file's bytes as `blank_bytes` gives them).
    A string after a comment counts when it is in such a command (`Notation (* c *) "..."`), and so does a word or a
    string whose command `command_at` cannot find.  Else the tokens Rocq lexes whole (`lexed`) that such strings hold
    (empty: none): they change only a statement whose text holds one, so the census parses the file only when a
    candidate's statement holds one.  It finds the strings by their quotes, in pairs as Rocq lexes them, not by the
    keywords or the tokens, which a file holds far more often (`where` in prose, `->` in code) and which would each
    take one more search of the whole file."""
    text = blank.decode("utf8", errors="replace")
    if HIDDEN_BLANK_RE.search(text) or not blank.isascii() and any(map(_SPLIT_RE.search, _NON_ASCII_RE.findall(text))):
        return True
    binder_file = None
    for stem in _STEMS:
        i = _stem_at(data, stem, 0)
        while i >= 0:
            start = i
            while start and data[start - 1] in _WORD_BYTES:
                start -= 1
            while data[start] in _NOT_FIRST_BYTES:      # a word starts with a letter or `_`
                start += 1
            end = _WORD_END_RE.match(data, i).end()
            i = _stem_at(data, stem, end)
            if data[start:end] not in _DECLARED_BYTES or data[start - 1:start] == b".":
                continue
            k = _space_start(data, start)
            if not data.endswith(_TAILS, 0, k):
                if binder_file is None:
                    binder_file = any(kw in data for kw in _BINDER_STEMS)
                if not binder_file:
                    continue
            if blank[start:end] != data[start:end]:
                continue        # a word of a comment or a string, which declares nothing
            found = command_at(data, start)
            if found is None:
                return True
            command, text = found
            text = text.rstrip()
            if (text.endswith(NAMING_KW) or command in BINDER_DECL_KW
                    or (text.endswith("with") and command in MUTUAL_KW)
                    or (_before_attributes(text).endswith(TYPE_SEPARATORS) and command in TYPE_KW)):
                return True
    i = data.find(b"Module")
    while i >= 0:
        at, i = i, data.find(b"Module", i + 6)
        named = _MODULE_BYTES_RE.match(blank, at)
        if whole_word(data, at, 6) and (named is None or named[1] in _READ_MODULE_BYTES):
            if blank[at:at + 6] != b"Module":
                continue
            found = command_at(data, at)
            if found is None or found[0] in (None, "Declare"):
                return True
    symbols = set()
    i = data.find(b'"')
    while i >= 0:
        end = data.find(b'"', i + 1)
        while end >= 0 and data[end + 1:end + 2] == b'"':       # `""` stands for `"` in a string
            end = data.find(b'"', end + 2)
        if end < 0:
            end = len(data)
        before = _previous_word(data, i)
        if before == b"*)":
            found = command_at(data, i)
            if found is None or found[0] in NOTATION_COMMANDS:
                return True
        elif before in _STRING_KW:       # not `somewhere "..."`
            spellings = notation_redefines(data[i + 1:end].decode("utf8", errors="replace"))
            if any(not lexed(spelling) for spelling in spellings):
                found = command_at(data, i + 1, quoted=True)
                if found is None or found[0] in NOTATION_COMMANDS:
                    return True
            else:
                symbols |= spellings
        i = data.find(b'"', end + 1)
    return frozenset(symbols)


def redefinition(redefined, header):
    """(the reason the candidate statement `header` (its Header) is unread for, what it is read from), from its unit's
    `redefinitions` [(file, line, what, the names or tokens it may give another meaning, its text)], or None.  A
    redefinition changes only a statement
    that holds its name or one of its tokens, as `tokenize` reads its text after the declaration's name
    (`Header.tokens`), all of them when it cannot read the text into tokens.  A declared name or module (`Declared`)
    rebinds a name the census reads (one of SPELLED, or an image `<qualifier>.Images.<img>`, `image_key`) as the
    statement spells it (`Logic.False`, `Budgets.Standard.lim_source`): one whose components end its path, or, for a
    module, one a prefix of whose components ends it.  A notation's name or token is held by its last component
    (`Logic.False` holds `False`), and a token Rocq lexes whole where the tokenizer splits it (`lexed`) anywhere in
    that text (`Header.body`), since Rocq lexes it longest match first.  The reason names each such one, the first in
    its sentence and every other after it, and is read from the text of each (`_another_meaning`), so that a verdict
    given for the reason (`Candidate.unread_sha256`) is given for each as it stands."""
    if not redefined:
        return None
    body, toks = header.body, header.tokens
    held = None if toks is None else {word.rsplit(".", 1)[-1] if kind == "id" else word for kind, word in toks}
    read = None if toks is None else [tuple(word.split(".")) for kind, word in toks if kind == "id" and (
        word in SPELLED or word.split(".")[-2:-1] == ["Images"])]

    def holds(spelling):
        if isinstance(spelling, Declared):
            return read is None or any(spelling.rebinds(name) for name in read)
        return spelling in body if lexed(spelling) else held is None or spelling in held

    holding = sorted((file, line, what, text) for file, line, what, spellings, text in redefined
                     if any(map(holds, spellings)))
    if not holding:
        return None
    where = ("the unit's proofs/lib" if "/proofs/lib/" in holding[0][0]
             else "a module of the harness's theory it requires")
    return _another_meaning(f"{where} declares", holding)


def _another_meaning(head, found):
    """(the reason a candidate is unread for, what it is read from), from the sentences `found` [(file, line, what,
    its text)] that may give its statement another meaning, sorted: `head` and the first, then each other after it
    (`; and <what> (<file>:<line>)`), and the text of each (a refused sentence's as `_sentence` gives it; a
    declaration's, of `redefinitions`, as `normalize` joins a statement, in UTF-8), so that a verdict given for the
    reason (`Candidate.unread_sha256`) is given for each, all of it, where the reason shows only the first 100
    characters of a command (`_shown`).  `redefinition` and `Library.refusal` give their reasons so."""
    (file, line, what, _), rest = found[0], found[1:]
    return ((f"{head} {what} ({file}:{line}), which may give this statement another meaning than the census reads"
             + "".join(f"; and {other} ({path}:{at})" for path, at, other, _ in rest)),
            tuple(text for _, _, _, text in found))


# --------------------------------------------------------------- the import closure and layer 1

#: The libraries outside a unit's proofs/lib whose modules the census models, by their logical roots: what a statement
#: names from one is what the census reads it as.  lps, theories/ (OSSVerify.Core, whose Shapes.v `check_shapes`
#: reads), Rocq's own and stdpp, and the two others the census units' proof libraries require at the census commit of
#: generation 1, Ltac2 and Flocq.  Of a unit's harness theory, `OSSVerify.<project>.<harness>` (`harness_path`), the
#: census models only the names of its statements and images (HARNESS_MODELLED) and the image modules its images/dune
#: file builds (`Library.modelled`), and reads any other module a Require loads, Statements.v and Images.v too, as a
#: file of the closure.
MODELLED = ("LinuxProcessSemantics", "OSSVerify.Core", "Stdlib", "Corelib", "Coq", "stdpp", "Ltac2", "Flocq")
MODELLED_PATHS = tuple(tuple(root.split(".")) for root in MODELLED)
#: The modules of a unit's harness theory whose names the census reads, by their components after the theory's name:
#: the statements (Statements.v, which `definition` reads) and the images (Images.v, whose `Images.<img>` `image_key`
#: reads).  A Require of either loads its file, which the census reads as a file of the closure (`read_units`,
#: `Library.resolve`): layer 1, its own Requires and the exact rule; of each, it models only the name, which neither
#: the refusal of a file (`file_refused`) nor the path rule (`Library.path_refused`) refuses.  The modules under
#: images/ (HARNESS_IMAGES), which Images.v builds the images from, are generated when the theory is built, never
#: stored: the census models those the images/dune file `oft generate` writes builds (`images_dune`), each from the
#: binary harness.yaml pins.  The harness's dune file takes every .v file under its directory into the theory
#: (`(include_subdirs qualified)`), so any other (`Characterise.v`, `Distribution.v`, `Symbols.v`, an added file, a
#: file `Images/X.v`) is a module the census reads as a file of the closure that requires it, as it reads one of the
#: proofs/lib (`read_units`, `Library.resolve`).
HARNESS_MODELLED = (("Statements",), ("Images",))
HARNESS_IMAGES = "images"
#: The words a command of Rocq 9.2 starts with, after its lead (COMMAND_LEAD_RE): the first token of each rule of its
#: command grammar with every plugin of rocq-runtime loaded, as `Print Grammar vernac.` and `Print Grammar
#: query_command.` print them (the entries command, gallina, gallina_ext, syntax_command and query_command, and the
#: words of thm_token, def_token, assumption_token, assumptions_token, finite_token, inductive_token,
#: located_notation and enable_enable_disable), and the three that ReadFile's plugin (rocq-read-file) adds,
#: `ReadFileBytes`, `ReadFileInt63` and `ReadFileString`, each of which declares a constant: lps's Bridge/Exit.v
#: loads it (`From ReadFile Require Import ReadFile.`), and `Print Grammar vernac.` after `From ReadFile Require
#: ReadFile.` adds no other first word.  A modelled library loads no plugin but these (each `Declare ML Module` of
#: theirs names one of rocq-runtime's, and ReadFile's one rocq-read-file's), and a closure loads no other: a Require
#: of another library is refused, and `Declare ML Module` is no command layer 1 admits.  So a sentence whose first
#: word is none of these, or is a qualified name, is no command: in a proof Rocq reads it as a tactic (one no Ltac
#: defines fails: `The reference Frobnicate was not found`), and out of one it is an error.  `infoH` is the one that
#: is no capitalized word.
COMMAND_WORDS = frozenset((
    "Prenex", "Ltac2", "Generate", "Functional", "Function", "Extract", "Separate", "Recursive", "Extraction",
    "String", "Number", "infoH", "Unshelve", "Derive", "Typeclasses", "Ltac", "Tactic", "Preterm", "Obligations",
    "Admit", "Solve", "Final", "Next", "Obligation", "Optimize", "Goal", "Proof", "Abort", "Admitted", "Qed", "Save",
    "Defined", "Restart", "Undo", "Focus", "Unfocus", "Unfocused", "Show", "Guarded", "Validate", "Create", "Hint",
    "Reset", "Back", "Debug", "Comments", "Attributes", "Pwd", "Cd", "Load", "Declare", "Locate", "Type", "Inspect",
    "Set", "Unset", "Print", "Add", "Test", "Remove",
    "Symbol", "Symbols", "Fixpoint", "CoFixpoint", "Let", "Scheme", "Combined", "Register", "Primitive", "Universe",
    "Universes", "Sort", "Sorts", "Constraint", "Rewrite", "Theorem", "Lemma", "Fact", "Remark", "Corollary",
    "Proposition", "Property", "Hypothesis", "Variable", "Axiom", "Parameter", "Conjecture", "Hypotheses",
    "Variables", "Axioms", "Parameters", "Conjectures", "Definition", "Example", "SubClass", "Variant", "Record",
    "Structure", "Class", "Inductive", "CoInductive",
    "Transparent", "Opaque", "Strategy", "Canonical", "Identity", "Coercion", "Context", "Instance", "Existing",
    "Arguments", "Implicit", "Generalizable", "Module", "Section", "End", "Collection", "Require", "From", "Import",
    "Export", "Include",
    "Open", "Close", "Delimit", "Undelimit", "Bind", "Infix", "Abbreviation", "Reserved", "Notation", "Enable",
    "Disable",
    "Eval", "Compute", "Check", "About", "SearchPattern", "SearchRewrite", "Search",
    "ReadFileBytes", "ReadFileInt63", "ReadFileString"))
_COMMAND_BYTES = frozenset(word.encode() for word in COMMAND_WORDS)
#: The words of COMMAND_WORDS but `Proof` and a proof's end (TERMINATORS): a sentence of a proof extent that starts
#: with one is a command that parse_file takes into the extent (`_misread`).
_HIDDEN_WORDS = COMMAND_WORDS - {"Proof", *TERMINATORS}
#: Layer 1's kinds of command (`library_commands`): admitted; refused; or read by a rule of its own, which refuses some
#: of the commands it reads.  README.md's table ("The group census", step 3) gives each kind's rule and the reason.
ADMIT, REFUSE = "admitted", "refused"
TYPE, FIXPOINT, MODULE, PATHS, REQUIRE, FLAG = "type", "fixpoint", "module", "paths", "require", "flag"
NOTATION, ARGUMENTS, IMPLICIT, COERCION, DELIMIT = "notation", "arguments", "implicit", "coercion", "delimit"
#: Where a command's refusal counts (`_local`, `Library.refusal`), as Rocq 9.2 keeps its effect (OSSV-573's
#: probes/scoping, a file B that requires the file A that holds the command, `Require Import`, and
#: w6-evidence/probes/attributes): in each file that requires its file too (CROSSES); in its own file only
#: (IN_FILE: `Implicit Types`, on which Rocq refuses `Global`, `#[global]`, `#[export]` and `#[local]`); there unless
#: under `Global`, an item `global` or `export` of an attribute list or the `Export` command (UNLESS_GLOBAL: `Set
#: Program Mode.` in A leaves `Test Program Mode.` off in B, `Export Set Program Mode.` and `#[global,
#: warnings="-deprecated"] Set Program Mode.` turn it on; `Lead.crossing`); there only under `Local` or an item `local`
#: (UNDER_LOCAL: `Local Notation "'FOO'" := 0.` in A leaves `FOO` unknown in B, `Notation "'FOO'" := 0.` does not;
#: `Lead.is_local_decl`), and not under `Global` or `export`.  An admitted command's is None: no refusal of it counts.
CROSSES, IN_FILE, UNLESS_GLOBAL, UNDER_LOCAL = "crosses", "in its file", "unless global", "under local"


class Rule(NamedTuple):
    """A command's kind and where its refusal counts (COMMAND_RULES)."""
    kind: str
    locality: object


def _rules(*groups):
    """COMMAND_RULES from groups (kind, locality, commands), each command as its leading words, one space apart."""
    table = {}
    for kind, locality, commands in groups:
        for command in commands:
            key = tuple(command.split())
            if key in table:
                raise ValueError(f"COMMAND_RULES: `{command}` twice")
            table[key] = Rule(kind, locality)
    return table


#: Layer 1's allow list, its one table: each command layer 1 reads, keyed by its leading words, with its Rule; a
#: command takes the Rule of the longest key its words start with (`command_rule`), and one no key starts
#: (`Declare ML Module`, `Add Morphism`, `Function`, ...) is OTHER_COMMAND.  README.md's table lists the same commands
#: (test_groups checks it against this one).  Admitted: the sentences of a proof (rocqparse's TERMINATORS, which end
#: one, `Proof` and `Unshelve`); the declarations whose names the exact rule reads (`redefinitions`), Goal, Instance,
#: Scheme, Existing, Canonical and the assumptions; a section's Section and End, and its Context, Variable(s) and
#: Hypothesis/Hypotheses, under which a candidate is unread already; the tactic language and its databases; the scope
#: commands but the scope keys; `Disable Notation`; and the queries.  The types, the fixpoints and Let, the module
#: commands, Require, the notations, Arguments, Implicit Types, the coercions, the scope keys and the flags have rules
#: of their own.  `Bind Scope`, `Number Notation`, `String Notation` and `Generalizable` are refused, each where it
#: counts.
COMMAND_RULES = _rules(
    (ADMIT, None, TERMINATORS + ("Proof", "Unshelve")),
    (ADMIT, None, PROOF_KW + BINDER_DECL_KW + SECTION_BINDER_KW + ("Definition", "Example", "Instance", "Scheme",
                                                                    "Combined", "Existing", "Canonical", "Section",
                                                                    "End")),
    (ADMIT, None, ("Ltac", "Ltac2", "Tactic Notation", "Hint", "Create HintDb", "Create Rewrite HintDb", "Remove Hints",
                   "Add Zify", "Opaque", "Transparent", "Strategy", "Collection", "Optimize Proof", "Optimize Heap")),
    (ADMIT, None, ("Open Scope", "Close Scope", "Declare Scope", "Disable Notation")),
    (ADMIT, None, ("Print", "Eval", "Compute", "Check", "About", "Locate", "Search", "SearchPattern", "SearchRewrite",
                   "Show")),
    (TYPE, CROSSES, TYPE_KW),
    (FIXPOINT, CROSSES, ("Fixpoint", "CoFixpoint", "Let")),
    (MODULE, CROSSES, ("Module", "Declare Module")),
    (PATHS, CROSSES, ("Include", "Import", "Export")),
    (REQUIRE, CROSSES, ("Require", "From")),
    (NOTATION, UNDER_LOCAL, ("Notation", "Infix", "Abbreviation", "Reserved Notation", "Reserved Infix")),
    (ARGUMENTS, UNDER_LOCAL, ("Arguments",)),
    (IMPLICIT, IN_FILE, ("Implicit Type", "Implicit Types")),
    (COERCION, UNDER_LOCAL, ("Coercion", "Identity Coercion", "SubClass")),
    (DELIMIT, UNDER_LOCAL, ("Delimit Scope", "Undelimit Scope")),
    (FLAG, UNLESS_GLOBAL, ("Set", "Unset")),
    (FLAG, CROSSES, ("Export Set", "Export Unset")),
    (REFUSE, UNDER_LOCAL, ("Bind Scope", "Number Notation", "String Notation")),
    (REFUSE, UNLESS_GLOBAL, ("Generalizable",)))
OTHER_COMMAND = Rule(REFUSE, CROSSES)
#: The most words a key holds, and the first words of the keys of more than one word.
_KEY_WORDS = max(map(len, COMMAND_RULES))
_LONGER_KEYS = frozenset(key[0] for key in COMMAND_RULES if len(key) > 1)
#: The flags `Set` and `Unset` may name, by their words (Rocq's `setting_name`), each for the reason README.md's table
#: gives: the flags the census units' proof libraries set at the census commit of generation 1, and every `Printing`
#: flag.  Any other (`Program Mode`, `Universe Polymorphism`, `Asymmetric Patterns`, `Guard Checking`, ...) is none.
ADMITTED_FLAGS = frozenset((("Warnings",), ("Default", "Proof", "Using"), ("Default", "Proof", "Mode"),
                            ("Default", "Goal", "Selector"), ("Generate", "Goal", "Names"), ("Keyed", "Unification"),
                            ("Implicit", "Arguments"), ("Hyps", "Limit"), ("Suggest", "Proof", "Using"),
                            ("Elimination", "Schemes"), ("Kernel", "Term", "Sharing"), ("Primitive", "Projections"),
                            ("Ltac", "Backtrace"), ("Ltac", "Profiling"), ("Lia", "Cache"), ("Nia", "Cache"),
                            ("Nra", "Cache")))
#: `library_commands` reads a sentence's lead past the fast one of rocqparse's `byte_sentences` (white space, bullets
#: and braces) by COMMAND_LEAD_RE itself: one with a word of _LEAD_WORDS, an attribute, a goal selector, or a byte
#: that is no ASCII one (a byte-order mark, or a character of a word: a letter, a mark or a non-breaking space).
#: The words of COMMAND_LEAD_RE (rocqparse's LEAD_WORDS: its control flags and legacy attributes) and of a goal
#: selector (SELECTOR_WORDS, `all` and `par`).
_LEAD_WORDS = frozenset(word.encode() for word in LEAD_WORDS + SELECTOR_WORDS)
#: The bytes a lead may go on with past the fast one: an attribute's `#`, a goal selector's digit, `[` or `!`.
_LEAD_BYTES = frozenset(b"#0123456789[!")
#: A goal selector before a tactic (rocqparse's SELECTOR: `1:`, `2-3:`, `[g]:`, `!:`, `all:`, `par:`).
_SELECTOR_RE = re.compile(SELECTOR)
#: A tactic that declares a constant under a name its text gives: `abstract` and `transparent_abstract ... using
#: <ident>`, whose ident may be an Ltac variable, so that no name check on the text closes it (Rocq 9.2: after
#: `Lemma x : Prop. Proof. transparent_abstract (exact True) using False. Defined.`, a file that requires the file
#: proves `1 = 0 -> False` by `intros _; exact I`); and Ltac2's `Control.abstract` given anything but `None`, or a
#: `Some` written out.
_ABSTRACT_RE = re.compile(rb"(?<![\w'.])(?:transparent_)?abstract(?![\w']).*?(?<![\w'.])using(?![\w'])"
                          rb"|(?<![\w'])Control\s*\.\s*abstract(?![\w'])(?!\s*\(*\s*None(?![\w']))"
                          rb"|(?<![\w'.])abstract\s*\(*\s*Some(?![\w'])", re.S)
_FROM_REQUIRE_RE = re.compile(r"From" + ROCQ_BLANK + r"+(" + QID + r")" + ROCQ_BLANK + r"+(Require" + ROCQ_IDENT_AFTER
                              + r".*)", re.S)
_DELIMIT_RE = re.compile(r"Delimit" + ROCQ_BLANK + r"+Scope" + ROCQ_BLANK + "+[^" + ROCQ_BLANKS + "]+" + ROCQ_BLANK
                         + r"+with" + ROCQ_BLANK + r"+(" + ROCQ_IDENT + r")" + ROCQ_IDENT_AFTER)
_REQUIRE_RE = re.compile(r"Require(?:" + ROCQ_BLANK + r"+(?:Import|Export))?" + ROCQ_BLANK + r"+(.*)", re.S)
#: A name of a Require's list, as Rocq 9.2 reads one (its `filtered_import`): a qualified name, then an import filter
#: in brackets, if any (`M(f, g)`, `M(T(..))`); each after Rocq's blanks only.
_REQUIRED_RE = re.compile(ROCQ_BLANK + r"*(" + QID + ")(?=[" + ROCQ_BLANKS + r"(]|\Z)(" + ROCQ_BLANK + r"*\()?")
_PATH_RE = re.compile(ROCQ_IDENT + r"(?:\." + ROCQ_IDENT + r")*")
#: A numeral a notation string may give another value (`notation_refused`): Rocq's number (NUMERAL_RE), after an
#: optional `-`, which a notation string holds whole too: after `Notation "-0x400000000" := 2%Z : Z_scope.` Rocq 9.2
#: proves `(-0x400000000)%Z = 2%Z` by reflexivity.
_NUMERAL_TOKEN_RE = re.compile(r"-?(?:" + NUMERAL_RE.pattern + r")")
#: The constant an `Arguments` command names: its name, bare, qualified or after `@`, or a notation's string (group 1
#: None), which may denote any constant: `Arguments "~" _%_fk_scope.` gives Rocq 9.2's `not` the scope.
_ARGUMENTS_RE = re.compile(r'Arguments' + ROCQ_BLANK + r'*(?:"|@?' + ROCQ_BLANK + r"*(" + _PATH_RE.pattern
                           + r")(?![\w'.]))")
#: The body of an abbreviation that is a constant's other name, which an `Arguments` command may name it by: the name,
#: with `@`, parentheses, scope keys (`%type`) and `(only parsing)` around it.
_ALIAS_RE = re.compile("[" + ROCQ_BLANKS + "(@]*(" + _PATH_RE.pattern + ")(?:[" + ROCQ_BLANKS + ")]|%" + ROCQ_BLANK
                       + r"*[\w']+)*(?:\(" + ROCQ_BLANK + r"*only" + ROCQ_BLANK + r"+parsing" + ROCQ_BLANK + r"*\)"
                       + ROCQ_BLANK + r"*)?")


def _previous_word(data, at):
    """The word of a file's bytes before offset `at`, over white space (`_space_start`; `*)` when a comment ends
    there)."""
    k = _space_start(data, at)
    if data.endswith(b"*)", 0, k):
        return b"*)"
    start = k
    while start and data[start - 1] in _WORD_BYTES:
        start -= 1
    return data[start:k]



#: A coercion's class as the census reads it: a type's head applied to identifiers, numerals or terms in one pair of
#: parentheses.
_TARGET_RE = re.compile(r"(" + QID + r")(?:" + ROCQ_BLANK + r"+(?:" + QID + r"|[0-9]+|\([^()]*\)))*")
_FORALL_RE = re.compile(ROCQ_BLANK + r"*forall" + TOKEN_AFTER)


def coercion_class(text):
    """The class of a coercion's source or target from its text (a `Coercion`'s before and after `>->`, a `SubClass`'s
    body, a field's type after `:>`; None for one whose command gives none), as the census compares one with
    COERCION_TARGETS: its head's last component (`BinNums.Z` is `Z`); `Funclass` for a product (`forall`, or `->`
    where it nests in nothing); None for one the census cannot read (`Coercion f.`, `@list`, nested parentheses)."""
    if text is None:
        return None
    if _FORALL_RE.match(text) or "->" in outer_text(text):
        return "Funclass"
    m = _TARGET_RE.fullmatch(text.strip(ROCQ_BLANKS))
    return m[1].rsplit(".", 1)[-1] if m else None


def refused_field(fields):
    """The field of a type's fields (rocqparse's `record_fields`) that layer 1 refuses for itself, as its reason names
    it, or None: one whose name is one of DECLARED, the short names the census reads (a Rocq field is a constant under
    its short name, so a field `lim_source` is refused although the census reads `Budgets.Standard.lim_source`), one
    that carries a `where` notation, and a field the census cannot read; each name by its words (`_words`, in which a
    mark is the field's own character, as Rocq 9.2 reads `Record r := { False\\u0323 : Prop }.`).  A coercion field
    (`:>`) is a coercion (`library_commands`)."""
    if fields is None:
        return "a field the census cannot read"
    for name, notation, _ in fields:
        for word in _words(name, marks=False):
            if word in DECLARED:
                return f"the field `{word}`"
        if notation:
            return f"the field `{name}` with a `where` notation"
    return None


def _quoted(text):
    """A text as a reason shows it: its white space joined (a reason is one cell of a TSV row, so it holds no tab and no
    newline), its first 100 characters, in backquotes."""
    text = " ".join(text.split())
    return f"`{text[:100]}{' ...' if len(text) > 100 else ''}`"


def _shown(data, span):
    """A command's text after its lead, at `span` (start, end; None for the file's end) of a file's bytes `data`, as
    a reason shows it (`_quoted`)."""
    return _quoted(data[span[0]:span[1]].decode("utf8", "replace"))


def _sentence(data, start, end):
    """The sentence of a file's bytes `data` from `start` to `end` (None for the file's end), its lead too, as a
    verdict's digest reads it (`Candidate.basis`): all of it, where a reason shows the first 100 characters of its
    command (`_shown`), with its comments blanked (`blank_bytes`), its strings kept and its white space joined, as
    bytes."""
    return b" ".join(blank_bytes(data[start:end], strings=False).split())


def _said(data, what, where):
    """(`what` and the command's text as a reason shows it (`_shown`), the sentence as a verdict's digest reads it
    (`_sentence`)) of the sentence at `where` of a file's bytes `data`: (its start, its command's start after its lead,
    its end; None for the file's end)."""
    start, at, end = where
    return f"{what}, {_shown(data, (at, end))}", _sentence(data, start, end)


def _refusal(data, line, what, where, local=False):
    """A refused sentence as `library_commands` lists it: (its line, `what` and its command as a reason shows it,
    whether its refusal stays in its file (`_local`), the sentence as a verdict's digest reads it), `_said`."""
    said, sentence = _said(data, what, where)
    return line, said, local, sentence


def notation_refused(string):
    """Whether the refusal of a notation refuses a notation's string: one that holds, as a token (what white space
    separates, as Rocq splits the string, its quotes stripped, as `notation_redefines` reads one), a numeral
    (`_NUMERAL_TOKEN_RE`: `"0x400000000"`, `"x + 0x80000000"`) or a name of DECLARED, the short names the census
    reads, quoted or not (`"'valid_input' x"`).  Rocq 9.2 proves `(0x400000000 : Z) = 2%Z` by reflexivity after
    `Notation "0x400000000" := 2%Z : Z_scope.`"""
    return any(_NUMERAL_TOKEN_RE.fullmatch(token) or token in DECLARED
               for token in (word.strip("'") for word in string.split()))


def where_strings(text):
    """The strings of a `where` clause of a type, a fixpoint or a `Let Fixpoint` (Rocq's `decl_notations`: the one
    after `where` and each after `and`), from the command's `text`, comments blanked and strings kept: the string after
    each `where` and each `and` of its code (`blank_text`) from its first `where`, so that a word in a string is none
    (`String.eqb s "where" where "~ x" := (f x)`, `where "x + y" := (g "and" x) and "~ x" := (g "y" x)`)."""
    code = blank_text(text)
    where = WHERE_RE.search(code)
    if where is None:
        return []
    found = (_STRING_AFTER_RE.match(text, word.end()) for word in _WHERE_WORD_RE.finditer(code, where.start()))
    return [string[1] for string in found if string]


def _source(data, at, end):
    """The text of a file's bytes `data` from offset `at` in code to `end`, comments blanked and strings kept."""
    return blank_text(data[at:end].decode("utf8", errors="replace"), strings=False)


def _where_refused(text, data, at, end):
    """Whether a type's, a fixpoint's or a `Let Fixpoint`'s blanked `text` (from offset `at` to `end` of a file's bytes
    `data`) holds a `where` clause with a string `notation_refused` refuses (`where_strings`, over its text with its
    comments blanked and its strings kept)."""
    return bool(WHERE_RE.search(text)) and any(map(notation_refused, where_strings(_source(data, at, end))))


def _head_paths(text, start):
    """The module paths of a module command's blanked `text` from offset `start` that hold a component of MODULE_HEADS,
    the only paths `Library.path_refused` may refuse; each path by its words (`_words`: `Images\\u00a0` and
    `Images\\u0323` may be `Images`)."""
    return [word for path in _PATH_RE.findall(text, start) for word in _words(path)
            if not MODULE_HEADS.isdisjoint(word.split("."))]


def command_rule(word, blank, at, end):
    """(the key, its Rule) of the command at `at`..`end` of a file's blanked bytes `blank`, whose first word is
    `word`: the longest key of COMMAND_RULES that its words start with, `word` and the words after it, as white space
    separates them; (None, OTHER_COMMAND) for one no key starts."""
    key = (word,)
    if word in _LONGER_KEYS:
        words = key + tuple(blank[at:end].decode("utf8", errors="replace").split(None, _KEY_WORDS)[1:_KEY_WORDS])
        key = next((words[:k] for k in range(len(words), 1, -1) if words[:k] in COMMAND_RULES), key)
    rule = COMMAND_RULES.get(key)
    return (key, rule) if rule else (None, OTHER_COMMAND)


def _local(locality, lead):
    """Whether a refusal of a command of `locality` (COMMAND_RULES) under its Lead `lead` (None: no lead but white
    space, bullets and braces) stays in its file."""
    crossing = lead is not None and lead.crossing
    if locality == IN_FILE:
        return True
    if locality == UNLESS_GLOBAL:
        return not crossing
    return locality == UNDER_LOCAL and lead is not None and lead.is_local_decl and not crossing


def required_names(text):
    """The names of the files a Require's list `text` (after `Require`, `Import` or `Export`) loads, or None for a list
    the census cannot read (an import category, `-(notations) M`): each a qualified name (_REQUIRED_RE), its import
    filter skipped to its closing bracket (`M(f, g)`, `M(T(..))`), since a filter narrows what the Require imports of M
    and not what it loads, the whole of M.  The names are separated by Rocq's blanks (space, tab, CR and LF) alone: a
    list that holds other white space (`M\\u00a0N`, one name to Rocq, or `\\u00a0M`) is one the census cannot read."""
    names, at = [], 0
    while text[at:].strip(ROCQ_BLANKS):
        m = _REQUIRED_RE.match(text, at)
        if m is None:
            return None
        names.append(m[1])
        at, depth = m.end(), 1 if m[2] else 0
        while depth:
            if at == len(text):
                return None
            depth += {"(": 1, ")": -1}.get(text[at], 0)
            at += 1
        if at < len(text) and text[at] not in ROCQ_BLANKS:
            return None
    return names or None


class Commands(NamedTuple):
    """What layer 1 reads in a file (`library_commands`), for `Library.read`."""
    requires: list
    refused: list
    heads: list
    coercions: list
    delimits: list
    implicits: list


def library_commands(data, blank):
    """Layer 1's reading of a proof-library file's bytes `data` (`blank`: them as `blank_bytes` gives them, comments and
    strings blanked, so that no word of a comment or a string is read): every sentence, in a proof and out of one, by
    its first word after its lead (rocqparse's COMMAND_LEAD_RE).  A sentence under `Fail` or `Succeed` is undone and
    admitted.  One whose first word is no command (COMMAND_WORDS; a qualified name, `Z.lt`, is none) is a tactic, and
    admitted in a proof (after a goal selector too: `all: Foo.`), not out of one.  A command is read by the Rule of the
    longest key of COMMAND_RULES its words start with (`command_rule`; OTHER_COMMAND for none): admitted, refused, or
    read by its kind's rule, which admits a type whose fields `refused_field` reads, a type or a fixpoint (`Let
    Fixpoint` too) whose `where` clause holds no string `notation_refused` refuses (`_where_refused`), a module command,
    a Require, a notation, an Arguments, an Implicit Types, a coercion, a scope key, and a flag of ADMITTED_FLAGS, each
    as below.  A sentence that holds a tactic that declares a constant (_ABSTRACT_RE), a command under `Program`, and a
    text after the last sentence are refused, and so is a command that a rule of its own reads (none admitted) whose
    code holds a character of _STRAY_BLANK_RE, where Rocq fails; a command under an attribute `bypass_check` is read as
    the command it carries, since layer 2 refuses what it turns off wherever it is (Print Assumptions).  Where a proof
    is: from a declaration that opens one (a theorem's keyword, Goal, or a declaration of DECL_KW with no `:=` that
    nests in nothing, in rocqparse's `outer_text` of its text (`assigns`), or with `#[refine]`, `Lead.refine`) to a
    sentence that ends one (rocqparse's TERMINATORS, `Proof <term>`), a declaration in a proof opening one in it (a
    nested proof), and its end ending that one.  Each kind's reason is in README.md's table.  Each refusal carries
    whether it stays in its file (`_local`, by its Rule's locality) and its sentence as a verdict's digest reads it
    (`_sentence`).  Returns the six lists of its Commands, what `Library.read` reads for the unit:
    requires: (line, the `From` prefix or None, the names, where it is: (its start, its command's start after its
    lead, its end)) of each `Require`, whose text `Library.read` reads only for one it refuses; the names
    (`required_names`) are None for one the census cannot read (`Require Import -(notations) M.`).
    refused: (line, what, local, sentence) of each sentence refused (`_refusal`); `Library.refusal` reads one whose
    refusal stays in its file (`local`) only for a candidate of the file, after it.
    heads: (line, what, paths, sentence) of each `Module`, `Module Type`, `Declare Module` or functor not named by a
    head, each `Module Type` that a head names in a file that is not `_misread`, where the census knows its scope (its
    own name is no head's), and each `Include`, `Import` or `Export`, that names paths with a
    component of MODULE_HEADS (`_head_paths`), which `Library.read` refuses by `Library.path_refused` (only such a path
    is one it refuses).
    coercions: (line, source class, target class, what, local, sentence) of each `Coercion`, `Identity Coercion`,
    `SubClass` and coercion field (`coercion_class`), which `Library.refusal` refuses by the classes a coercion may
    reach.
    delimits: (line, the key, what, local, sentence) of each `Delimit Scope`, and (line, None, what, local, sentence)
    of each `Undelimit Scope`, which `Library.refusal` refuses for a statement that spells the key (`%Z`), or any key
    for None.
    implicits: (line, the names it gives types, or None where the census cannot read them, what, sentence) of each
    `Implicit Type(s)`, which `Library.refusal` reads only for a candidate of the file after it, whose statement holds a
    name it gives a type (`implicit_holds`)."""
    requires, refused, heads, coercions, delimits, implicits = [], [], [], [], [], []
    line, counted, proofs = 1, 0, 0
    # whether parse_file may misread the file's scopes or proof extents (`_misread`), for a module type a head names
    misread = cache(lambda: _misread(parse_file(None, None, src=data.decode("utf8", errors="replace"))))
    abstracts = b"abstract" in blank
    for start, end, found in byte_sentences(blank):
        first, after = found[1], found.end()
        at = after if first is None else found.start(1)
        if end is None:
            if blank[start:].strip():
                line += data.count(b"\n", counted, at)
                refused.append(_refusal(data, line, "a command whose end the census cannot find", (start, at, None)))
            break
        follows = blank[after] if after < end else 0x20
        lead = None
        if first in _LEAD_WORDS or follows >= 0x80 or (first is None and follows in _LEAD_BYTES):
            # a lead past the fast one, or a word that goes on past its ASCII letters: read by COMMAND_LEAD_RE,
            # decoded so that it encodes back to its bytes (a byte that is no UTF-8 as an escape), since the lead's end
            # counts characters and `at` bytes
            sentence = blank[start:end].decode("utf8", errors="surrogateescape")
            lead, word = command_head(sentence)
            if lead.undone:
                continue
            k = lead.end
            if "Export" in lead.words:      # before a name, `Export` is the Export command (`Export M.`, `Export Set`)
                k, word = next(at for word, at in reversed(lead.flags) if word == "Export"), "Export"
            elif word not in COMMAND_WORDS:
                selector = _SELECTOR_RE.match(sentence, k)
                if selector:
                    k = selector.end()
                    word = ROCQ_IDENT_RE.match(sentence, k)
                    word = word and word[0]
            at = start + len(sentence[:k].encode("utf8", "surrogateescape"))
            qualified = word is not None and sentence.startswith(".", k + len(word))
        elif first is None or follows == 0x2e or first not in _COMMAND_BYTES:
            word, qualified = None, False
        else:
            word, qualified = first.decode(), False
        held = abstracts and blank.find(b"abstract", at, end) >= 0 and _ABSTRACT_RE.search(blank, at, end)
        what = "a tactic that may declare a constant" if held else "a command the census does not read"
        where = (start, at, end)
        if word is None or qualified or word not in COMMAND_WORDS:
            if proofs and not held:
                continue
            line, counted = line + data.count(b"\n", counted, at), at
            refused.append(_refusal(data, line, what, where))
            continue
        line, counted = line + data.count(b"\n", counted, at), at
        if held:
            refused.append(_refusal(data, line, what, where))
        if word in DECL_KW:
            if (word in PROOF_KW or not assigns(blank[at:end].decode("latin-1"))
                    or (lead is not None and lead.refine)):
                proofs += 1
        elif word in TERMINATORS:
            proofs = max(proofs - 1, 0)
        elif word == "Proof" and blank[at + 5:end].strip():
            if PROOF_TERM_RE.match(blank[at:end].decode("utf8", errors="replace")):
                proofs = max(proofs - 1, 0)
        if lead is not None and lead.program:
            refused.append(_refusal(data, line, "a command under Program, which the census does not read", where))
            continue
        key, (kind, locality) = command_rule(word, blank, at, end)
        if kind == ADMIT:
            continue
        text = blank[at:end].decode("utf8", errors="replace")
        local = _local(locality, lead)
        if _STRAY_BLANK_RE.search(text):        # Rocq fails there, and each rule below reads by Rocq's blanks only
            refused.append(_refusal(data, line, "a command the census does not read", where, local))
            continue
        if kind == TYPE:
            record = record_fields(word, text)
            fields = record and record[1]
            field = refused_field(fields)
            if field:
                refused.append(_refusal(data, line, field, where, local))
            elif _where_refused(text, data, at, end):
                refused.append(_refusal(data, line, NOTATION_REFUSED, where, local))
            source = _NAME_RE.match(text, len(word))
            for name, _, target in fields or ():
                if target is not None:
                    said, sentence = _said(data, f"the field `{name}`, a coercion to `{' '.join(target.split())}`",
                                           where)
                    coercions.append((line, source and source[1], coercion_class(target), said, local, sentence))
        elif kind == FIXPOINT:
            if _where_refused(text, data, at, end):
                refused.append(_refusal(data, line, NOTATION_REFUSED, where, local))
        elif kind == MODULE:
            name = _MODULE_NAME_RE.match(text)
            what = "a module the census reads a name by"
            if name is None or (not MODULE_HEADS.isdisjoint(_words(name[1]))
                                and (not _MODULE_TYPE_RE.match(text) or misread())):
                refused.append(_refusal(data, line, what, where, local))
            else:
                paths = _head_paths(text, name.end())
                if paths:
                    said, sentence = _said(data, what, where)
                    heads.append((line, said, paths, sentence))
        elif kind == PATHS:
            paths = _head_paths(text, len(word))
            if paths:
                said, sentence = _said(data, f"an {word} of a module the census reads a name by", where)
                heads.append((line, said, paths, sentence))
        elif kind == REQUIRE:
            prefix, command = None, text
            if word == "From":
                command = _FROM_REQUIRE_RE.match(text)
                if command is None:
                    refused.append(_refusal(data, line, "a command the census does not read", where, local))
                    continue
                prefix, command = command[1], command[2]
            names = _REQUIRE_RE.fullmatch(command)
            requires.append((line, prefix, names and required_names(names[1]), where))
        elif kind == NOTATION:
            # a notation's string; or an abbreviation's name and parameters, each a whole identifier (`False'` is no
            # `False`), and its body, which may be an alias where it holds a character of HIDDEN_BLANK_RE
            string = _NOTATION_STRING_RE.match(_source(data, at, end))
            header, _, body = text[len(word):].partition(":=")
            alias = None if string else _ALIAS_RE.fullmatch(body)
            if (notation_refused(string[1]) if string else not DECLARED.isdisjoint(header.split())):
                refused.append(_refusal(data, line, NOTATION_REFUSED, where, local))
            elif (alias and not READ_SHORT_NAMES.isdisjoint(_words(alias[1].rsplit(".", 1)[-1]))
                  or not string and HIDDEN_BLANK_RE.search(body)):
                refused.append(_refusal(data, line, "an abbreviation of a constant the census reads", where, local))
        elif kind == ARGUMENTS:
            constant = _ARGUMENTS_RE.match(_source(data, at, end))
            if (constant is None or constant[1] is None
                    or not READ_SHORT_NAMES.isdisjoint(_words(constant[1].rsplit(".", 1)[-1]))):
                refused.append(_refusal(data, line, "an Arguments that may name a constant the census reads", where,
                                        local))
        elif kind == IMPLICIT:
            parts = ROCQ_BLANK_RUN_RE.split(text, maxsplit=2)
            names = [name for group in parse_binders(parts[2] if len(parts) > 2 else "", ROCQ_IDENT_RE)
                     for name in group[0]]
            implicits.append((line, names or None,
                              *_said(data, "an Implicit Types over a name this statement holds", where)))
        elif kind == COERCION:
            if word == "SubClass":
                source = _NAME_RE.match(text, len(word))
                source, target = source and source[1], text.split(":=", 1)[1] if ":=" in text else None
            else:
                before, arrow, target = text.rpartition(">->")
                source = coercion_class(before.split(":", 1)[1]) if arrow and ":" in before else None
                target = target if arrow else None
            said, sentence = _said(data, "a coercion", where)
            coercions.append((line, source, coercion_class(target), said, local, sentence))
        elif kind == DELIMIT:
            delimited = _DELIMIT_RE.match(text) if word == "Delimit" else None
            said, sentence = _said(data, f"{'an' if word == 'Undelimit' else 'a'} {word} Scope", where)
            delimits.append((line, delimited and delimited[1], said, local, sentence))
        elif kind == FLAG and _flag_admitted(ROCQ_BLANK_RUN_RE.split(text)[len(key):]):
            continue
        else:       # refused: a command of REFUSE, one no key starts, and a flag ADMITTED_FLAGS does not name
            refused.append(_refusal(data, line, "a command the census does not read", where, local))
    return Commands(requires, refused, heads, coercions, delimits, implicits)


def implicit_holds(names, header):
    """Whether the candidate statement `header` (its Header) holds, as an unqualified identifier (a binder among them),
    a name an `Implicit Types` gives a type (`names`; None for one the census cannot read, which counts for any
    statement), as Rocq 9.2 reads one: the name, then digits, primes and `_` (after `Implicit Types e : bool.`, the
    binders `e`, `e1`, `e'` and `e_1` are bool, and `en` and `e1a` are not; probes/rocq/implicit_types_names.v), by
    each of its words (`_words`): a name with a mark or a non-breaking space (`lim\\u00a0`, `lim\\u0323`) may be `lim`
    to the tokens `normalize` gives, and any other name (`α`) is itself.  A statement the census cannot read into
    tokens holds them all."""
    toks = header.tokens
    if names is None or toks is None:
        return True
    words = {word for kind, word in toks if kind == "id" and "." not in word}
    return any(re.fullmatch(re.escape(part) + r"[0-9_']*", word) for name in names for part in _words(name)
               for word in words)


def _flag_admitted(words):
    """Whether the words after `Set` or `Unset` name a flag ADMITTED_FLAGS admits: its name is the identifiers they
    start with (`Printing Width` of `Printing Width 80`; a string is blanked, `Warnings` of `Warnings "-all"`)."""
    flag = []
    for word in words:
        if not ROCQ_IDENT_RE.fullmatch(word):
            break
        flag.append(word)
    return tuple(flag) in ADMITTED_FLAGS or flag[:1] == ["Printing"]


def file_refused(path):
    """Whether a file of a proof library is a module the census reads a name by, by its logical name's components (the
    library's logical name and the file's directories under it, then its stem): one whose stem is one of MODULE_HEADS
    (a file is a module: `Run.v`, `Images.v`), or one under a directory of DIRECTORY_HEADS (`Budgets/Asan.v`, and
    each file of a library whose logical name is `....Budgets`, which is a directory too).  A directory holds only
    files, so `Run/X.v` is the module `Run.X` and rebinds no `Run.valid_entry`."""
    return path[-1] in MODULE_HEADS or not DIRECTORY_HEADS.isdisjoint(path[:-1])


#: The theories a harness's theory may depend on, its dune file's `theories` (`harness_dune`): the list `oft generate`
#: writes into projects/<project>/<harness>/dune (tools/oft/generate.py, `harness_dune`: `theory_deps(namespace)`),
#: which each census unit's holds at the census commit of generation 1.
HARNESS_THEORIES = ("Stdlib", "stdpp", "ReadFile", "Flocq", "LinuxProcessSemantics", "OSSVerify.Core")
#: The theories a census unit's proofs/lib may depend on, its dune file's `theories` (`lib_dune`): the list `oft
#: generate` writes into each (tools/oft/generate.py, `proof_lib_dune`: `theory_deps(namespace, proof=True)`, which
#: adds Ltac2 to HARNESS_THEORIES, then the harness's theory, `harness_path`), which each census unit's
#: holds at the census commit of generation 1.
LIB_THEORIES = HARNESS_THEORIES + ("Ltac2",)
#: The fields of a `rocq.theory` the census reads, a proof library's (`lib_dune`) and a harness's (`harness_dune`): the
#: name, which gives its logical name, the opam package, and the theories.  Any other (`flags`, whose `-l`, `-ri` or
#: `-set` loads and runs code or sets an option no Require names; `modules`, `plugins`, `stdlib`, `mode`, ...) leaves
#: every candidate of the unit unread.  A precondition of layer 2 (LAYER2.md, "Preconditions", in the internal
#: repository): with no `flags`, no `-require-import`, `-impredicative-set`, `-type-in-type` or plugin load
#: reaches the compile of the library or of the harness's theory, so a .vo file job A builds is one whose loading runs
#: no code, and the probe's premise, elaborated in job B, is the clean one (the layer-2 tests' test_groups_layer2.py,
#: test_a_dune_file_that_holds_more_than_the_generated_one_leaves_every_candidate_unread).
LIB_FIELDS = ("name", "package", "theories")
#: The stanzas that declare a Rocq theory: dune 3.23's `rocq.theory`, and `coq.theory`, which it reads too.
THEORY_STANZAS = ("rocq.theory", "coq.theory")
#: The core theory the census models (MODELLED) and the dune file that declares it, from which every unit's build
#: compiles it: OSSVerify.Core, theories/dune at the census commit of generation 1 (`core_dune`).
CORE = ("OSSVerify.Core", "theories/dune")
#: The stanzas a dune file may hold anywhere in the repository (`repository_refused`): those tools/oft/keys.py lets a
#: hand-written one hold (HAND_DUNE_STANZAS), each of which acts in its own directory and below it: a rule writes its
#: targets there (dune 3.23 builds no `(targets ../lib/Z.v)` there), and a theory is reached only by its name, which
#: `repository_refused` reads.  Any other (`include`, which reads another file's stanzas; `install`, or a `library`
#: or an `executable` with a public name, which dune puts in the workspace's install directory, first on the PATH and
#: the OCAMLPATH of every rule's action, so that the generated images/dune's `(run elf-snapshot ...)` runs a program
#: the workspace installs under that name; `subdir`, `env`, `copy_files`, ...) leaves every candidate unread.  The
#: dune files at the census commit of generation 1 hold `rule`, `rocq.theory`, `include_subdirs` and `data_only_dirs`
#: only.
REPOSITORY_STANZAS = frozenset(("rule", "alias", "include_subdirs", "data_only_dirs", "dirs") + THEORY_STANZAS)
#: The stanzas of the repository's root dune-project at the census commit of generation 1 (`project_dune`): the dune
#: language and the rocq extension, each at its version, the project's name, and the opam packages, each with no field
#: but these.  A package names what `dune install` installs, and nothing that reaches a rocq that compiles a library.
PROJECT_STANZAS = (["lang", "dune", "3.23"], ["using", "rocq", "0.13"], ["name", "oss-verify"])
PACKAGE_FIELDS = ("name", "synopsis", "license", "depends", "allow_empty")
#: The barrier dune file `oft generate` writes into a harness's proofs/ and counterexamples/ (BARRIER_DIRS,
#: tools/oft/layout.py's `barrier_dirs`; tools/oft/templates/proof-dune.tmpl, `barrier`), as dune reads it: it keeps
#: what the directory holds out of the harness's theory.
BARRIER = [["include_subdirs", "no"]]
BARRIER_DIRS = ("proofs", "counterexamples")
#: The modules `oft generate` writes a rule for into a harness's images/dune, one per build, each with its build
#: (tools/oft/names.py's BUILD_MODULE), and that rule (tools/oft/templates/images-dune.tmpl, tools/oft/generate.py's
#: `images_dune`) as `_dune_text` renders the form dune reads, with the unit's project, harness and images' logical
#: name substituted: `elf-snapshot` makes the module M of the build (`M.v`, and the hex files of its segments) from the
#: build's ELF, `projects/<project>/bin/<harness>/<harness>.<build>` (`elf`), where the binaries harness.yaml pins
#: are fetched; each of the 8718 rules of the units' images/dune files at the census commit of generation 1 reads that
#: file.
IMAGE_BUILDS = {"Plain": "plain", "Ubsan": "ubsan", "Asan": "asan", "AsanUbsan": "asan-ubsan"}
IMAGE_MODULES = tuple(IMAGE_BUILDS)
_IMAGE_RULE = (r"\(rule \(targets (?P<m>%(modules)s)\.v(?: (?P=m)_seg_[0-9]{3}(?:_chunk_[0-9]{3})?\.hex)*\)"
               r" \(deps \(:elf %%\{project_root\}/projects/%(project)s/bin/%(harness)s/(?P<elf>[^/ ()\"]+)\)\)"
               r" \(action \(run elf-snapshot %%\{elf\} (?P=m)\.v --prefix (?P=m) --module-name M"
               r" --namespace %(namespace)s\)\)\)")


def _dune_text(form):
    """A form of `units.dune_forms` as text: an atom or a quoted string as it is, a list in brackets, its items one space
    apart."""
    return "(" + " ".join(map(_dune_text, form)) + ")" if isinstance(form, list) else form


def _form_text(form):
    """A form of `units.dune_forms` as a reason shows it (`_quoted`, as `_shown` shows a command)."""
    return _quoted(_dune_text(form))


def theory_dune(text, theories, listed):
    """(the logical name the dune file `text` gives its theory, None) when the census reads it, else (None, why): as
    dune reads it (`units.dune_forms`, so that no spacing or comment changes it), one `rocq.theory` beside
    `(include_subdirs qualified)` (`units.dune_package`), and nothing else: no other stanza, and its fields as
    `_theory_refused` reads them, its theories among `theories` (what `listed` names)."""
    try:
        name, forms = dune_package(text), dune_forms(text)
    except ValueError as error:
        return None, f"gives no logical name the census reads ({error})"
    subdirs = False
    for form in forms:
        if form == ["include_subdirs", "qualified"] and not subdirs:
            subdirs = True
            continue
        if not (isinstance(form, list) and form[:1] == ["rocq.theory"]):     # dune_package found one rocq.theory
            return None, f"holds {_form_text(form)}, a stanza the census does not read"
        why = _theory_refused(form, theories, listed)
        if why:
            return None, why
    return name, None


def _theory_refused(stanza, theories, listed):
    """Why the census does not read the fields of a `rocq.theory` stanza (a form of `units.dune_forms`), or None: each
    field of LIB_FIELDS at most once, a name and a package of one atom, theories among `theories` (what `listed`
    names); no other field, and no quoted string, a value the census does not compare."""
    fields = set()
    for field in stanza[1:]:
        head = field[0] if isinstance(field, list) and field else None
        if head not in LIB_FIELDS:
            return f"holds {_form_text(field)}, a field of its rocq.theory the census does not read"
        if head in fields:
            return f"holds {_form_text(field)}, a second {head} field of its rocq.theory"
        fields.add(head)
        values = field[1:]
        if head == "theories":
            beyond = [value for value in values if not isinstance(value, str) or value not in theories]
            if beyond:
                return f"names the theory {_form_text(beyond[0])}, beyond the ones `oft generate` writes ({listed})"
        elif len(values) != 1 or not isinstance(values[0], str) or values[0].startswith('"'):
            return f"holds {_form_text(field)}, a {head} that is not one atom"
    return None


def theory_name(stanza):
    """The name a theory stanza (`rocq.theory`, `coq.theory`) declares, the one atom of its one `name` field, or None
    for one the census cannot read (no name, two, a quoted string, a list)."""
    names = [field[1:] for field in stanza[1:] if isinstance(field, list) and field[:1] == ["name"]]
    if len(names) != 1 or len(names[0]) != 1 or not isinstance(names[0][0], str) or names[0][0].startswith('"'):
        return None
    return names[0][0]


def core_dune(text):
    """Why the census does not read theories/dune, the dune file of the core theory OSSVerify.Core (CORE), which every
    unit's build compiles from the repository and the census models (MODELLED), or None: as dune reads it, one
    rocq.theory named OSSVerify.Core whose fields `_theory_refused` reads, its theories among HARNESS_THEORIES but the
    core, and nothing else, as at the census commit of generation 1 (tools/oft/keys.py: theories/dune "declares the
    core ... and holds nothing else").  Its flags would compile into the core, as a harness's into its statements."""
    try:
        forms = dune_forms(text)
    except ValueError as error:
        return f"is no file dune reads ({error})"
    extra = next((form for form in forms if not (isinstance(form, list) and form[:1] == ["rocq.theory"])), None)
    if extra is not None:
        return f"holds {_form_text(extra)}, a stanza the census does not read"
    if len(forms) != 1:
        return f"declares {len(forms)} theories, not the one core"
    why = _theory_refused(forms[0], frozenset(HARNESS_THEORIES) - {CORE[0]}, "HARNESS_THEORIES but the core")
    name = theory_name(forms[0])
    return why or (name != CORE[0] and f"names its theory `{name}`, not the core's `{CORE[0]}`") or None


def lib_dune(text, unit):
    """(the logical name the dune file `text` of unit's proofs/lib gives the library, None) when the census reads it,
    else (None, why): `theory_dune`, its theories among LIB_THEORIES and the harness's theory."""
    return theory_dune(text, frozenset(LIB_THEORIES) | {".".join(harness_path(unit))}, "LIB_THEORIES and the harness's")


def harness_dune(text, unit):
    """Why the census does not read the dune file `text` of the unit's harness's theory, or None: `theory_dune`, its
    theories among HARNESS_THEORIES, and the theory it names the harness's (`harness_path`), which the census reads
    the statements, the images and the harness's modules a Require loads by.  Its flags would compile into each of
    them as into a file of the proof library."""
    name, why = theory_dune(text, frozenset(HARNESS_THEORIES), "HARNESS_THEORIES")
    harness = ".".join(harness_path(unit))
    return why or (name != harness and f"names its theory `{name}`, not the harness's `{harness}`") or None


def mode_refused(mode):
    """Why an entry of git mode `mode` (`Git.entries`) is no file the census reads, or None for a file's (100644,
    100755): a symbolic link (120000), whose blob is the path of its target, not the text Rocq or dune reads; a
    submodule (160000), whose files the census does not have; or another mode."""
    if mode == "120000":
        return "is a symbolic link, whose target the census does not read"
    if mode == "160000":
        return "is a submodule, whose files the census does not read"
    if mode not in ("100644", "100755"):
        return f"has the git mode {mode}, which the census does not read"
    return None


def lib_entry_refused(rel, mode):
    """Why the entry `rel` of git mode `mode` under a unit's proofs/lib leaves every candidate of the unit unread, or
    None: an entry that is no file the census reads (`mode_refused`), and a dune file (pairs.DUNE_FILES) but the
    library's own `dune`, whose stanzas (an `env`, a `rule` that writes a .v file) the census does not read."""
    if rel != "dune" and rel.rsplit("/", 1)[-1] in pairs.DUNE_FILES:
        return "is a dune file below the library's own proofs/lib/dune, which the census does not read"
    return mode_refused(mode)


def project_dune(text):
    """Why the census does not read the repository's root dune-project `text`, or None: as dune reads it
    (`units.dune_forms`), PROJECT_STANZAS and `package` stanzas whose fields are of PACKAGE_FIELDS, and nothing else.
    Another stanza may change how dune reads each dune file of the project (another dune language;
    `(accept_alternative_dune_file_name)`, under which it reads a directory's `dune-file`)."""
    try:
        forms = dune_forms(text)
    except ValueError as error:
        return f"is no file dune reads ({error})"
    for form in forms:
        if form in PROJECT_STANZAS:
            continue
        if not (isinstance(form, list) and form[:1] == ["package"]):
            return f"holds {_form_text(form)}, a stanza the census does not read"
        field = next((field for field in form[1:]
                      if not (isinstance(field, list) and field[:1] and field[0] in PACKAGE_FIELDS)), None)
        if field is not None:
            return f"holds {_form_text(field)}, a field of a package the census does not read"
    return None


def barrier_dune(text):
    """Why the census does not read the dune file `text` of a harness's proofs/, or None: as dune reads it, the barrier
    `oft generate` writes there (BARRIER), and nothing else (a `subdir` stanza there would add rules to proofs/lib)."""
    try:
        forms = dune_forms(text)
    except ValueError as error:
        return f"is no file dune reads ({error})"
    if forms == BARRIER:
        return None
    extra = [form for form in forms if form != BARRIER[0]] or forms[1:]
    return (f"holds {_form_text(extra[0])}, a stanza the census does not read" if extra
            else f"is not the barrier {_form_text(BARRIER[0])} `oft generate` writes there")


def images_dune(text, unit):
    """(the modules the dune file `text` of the unit's harness's images/ builds, None) when the census reads it, else
    (None, why): as dune reads it (`units.dune_forms`), a rule `oft generate` writes there (_IMAGE_RULE) for each of
    some modules of IMAGE_MODULES, each from its build's ELF (IMAGE_BUILDS: a Plain rule that reads `<harness>.asan`
    would make Images.plain the ASan build's image), and nothing else."""
    try:
        forms = dune_forms(text)
    except ValueError as error:
        return None, f"is no file dune reads ({error})"
    rule = re.compile(_IMAGE_RULE % {"modules": "|".join(IMAGE_MODULES), "project": re.escape(unit[0]),
                                     "harness": re.escape(unit[1]),
                                     "namespace": re.escape(".".join(harness_path(unit) + (HARNESS_IMAGES,)))})
    modules = []
    for form in forms:
        found = rule.fullmatch(_dune_text(form))
        if found is None:
            return None, f"holds {_form_text(form)}, which is no rule `oft generate` writes there"
        elf = f"{unit[1]}.{IMAGE_BUILDS[found['m']]}"
        if found["elf"] != elf:
            return None, f"holds a rule for {found['m']} from `{found['elf']}`, not its build's `{elf}`"
        if found["m"] in modules:
            return None, f"holds {_form_text(form)}, a second rule for {found['m']}"
        modules.append(found["m"])
    return tuple(modules), None


def related_theories(name, other):
    """Whether a theory named `name` may stand for the theory `other`: the components of the one start the other's
    (`stdpp`, `stdpp.base`; `OSSVerify`, `OSSVerify.Core`).  dune 3.23 finds a theory of the workspace by its name
    before an installed one, and refuses two of one name; a prefix or an extension it does not take for it, but Rocq
    reads a logical name by its components, so neither is let stand."""
    a, b = name.split("."), other.split(".")
    return a[:len(b)] == b or b[:len(a)] == a


def _holds_field(form, head):
    """Whether a form of `units.dune_forms` holds, at any depth, a list whose head is `head`."""
    return isinstance(form, list) and (form[:1] == [head] or any(_holds_field(item, head) for item in form))


def dune_file_refused(path, text, places):
    """Why the census reads no unit for the dune file `path` (its text `text`) of the repository, or None, wherever it
    stands (`repository_refused`; places as there).  The root's dune-project is read for each unit (`project_dune`),
    and theories/dune as the core's (`core_dune`).  Any other dune-project, and a dune-file or a dune-workspace, is
    refused.  A dune file is read as dune reads it (`units.dune_forms`; one in OCaml syntax, which computes its stanzas,
    is refused), and holds only stanzas of REPOSITORY_STANZAS: no rule that promotes its targets into another
    directory (`(mode (promote (into ../lib)))` writes lib/X.v into the source tree, dune 3.23), and no theory whose
    name `related_theories` relates to that of a theory a census unit's build loads, but that theory in its place."""
    base = path.rsplit("/", 1)[-1]
    if base == "dune-project" and path == "dune-project":
        return None
    if base != "dune":
        return "is a dune file the census does not read"
    if path == CORE[1]:
        return core_dune(text)
    try:
        forms = dune_forms(text)
    except ValueError as error:
        return f"is no file dune reads ({error})"
    for form in forms:
        head = form[0] if isinstance(form, list) and form and isinstance(form[0], str) else None
        if head not in REPOSITORY_STANZAS:
            return f"holds {_form_text(form)}, a stanza the census does not read"
        if head == "rule" and _holds_field(form, "into"):
            return f"holds {_form_text(form)}, a rule that promotes its targets into another directory"
        if head in THEORY_STANZAS:
            name = theory_name(form)
            if name is None:
                return f"holds {_form_text(form)}, a theory whose name the census cannot read"
            other = next(((other, place) for other, place in places
                          if related_theories(name, other) and (name, path) != (other, place)), None)
            if other is not None:
                return (f"declares the theory `{name}`, which may stand for `{other[0]}`, a theory the census units' "
                        f"builds load" + (f" from {other[1]}" if other[1] else ", installed"))
    return None


def repository_refused(git, commit, places):
    """Why the census reads no unit at `commit`, from what dune reads anywhere in the repository: every cause, as
    (`<path> <why>`, the git object it is about: a symbolic link's target, another entry's object id, as bytes), in the
    listing's order; empty for none.  Every theory of the workspace is one a unit's build may load by its name (dune
    3.23 compiles a library that lists `stdpp` against a `(rocq.theory (name stdpp))` in any other directory, a
    `subdir` stanza's or a directory a symbolic link leads to too: OSSV-573's w6-evidence/probes/theory-shadow), and a
    program or a library the workspace installs is one a rule may run.  `places`: [(name, the dune file that declares
    it, None for an installed one)] of each theory a census unit's build loads (`read_units`).  The whole revision as
    `git ls-tree -r` lists it (`Git.ls_tree`, from its one listing), each entry `pairs.dune_entry` takes (the one
    filter of layer2.py's `repository_dunes`, which hashes the same entries at a verdict job's source commit): each
    dune file (pairs.DUNE_FILES), no file the census reads (`mode_refused`) or one `dune_file_refused` refuses; a
    submodule, whose files dune reads and the census does not have; and a symbolic link whose target is no file of the
    revision (dune reads a directory it leads to, outside the repository too)."""
    listing = git.ls_tree(commit, recursive=True)
    problems, links = [], []
    for at, entry in enumerate(listing):
        found = pairs.dune_entry(entry)
        if found is None:
            continue
        meta, raw, dune = found
        mode, _, name = meta.decode().split()
        path = raw.decode("utf8", errors="replace")
        if dune:
            why = mode_refused(mode) or dune_file_refused(path, git.get(name).decode("utf8", errors="replace"), places)
        elif mode == "120000":
            raw_target = git.get(name)
            target = raw_target.decode("utf8", errors="replace")
            links.append((at, path, target, posixpath.normpath(posixpath.join(posixpath.dirname(path), target)),
                          raw_target))
            continue
        else:
            why = mode_refused(mode)
        if why:
            problems.append((at, f"{path} {why}", name.encode()))
    # the git modes of the paths the symbolic links lead to, from a second pass over the listing, only when it holds one
    targets = {resolved.encode() for _, _, _, resolved, _ in links}
    modes = {}
    for entry in listing if targets else ():
        meta, _, raw = entry.partition(b"\t")
        if raw in targets:
            modes[raw.decode()] = meta.split(b" ", 1)[0].decode()
    problems += [(at, f"{path} is a symbolic link to `{target}`, which is no file of the revision: dune reads a "
                      "directory a symbolic link leads to", raw_target)
                 for at, path, target, resolved, raw_target in links
                 if target.startswith("/") or resolved.split("/", 1)[0] == ".."
                 or modes.get(resolved) not in ("100644", "100755")]
    return [(why, detail) for _, why, detail in sorted(problems)]


class Library(object):
    """A unit's proofs/lib at the revision, whose dune file the census reads (`lib_dune`), and the modules of its
    harness's theory that a Require may load as files (`read_units`): their `.v` files by their paths in the
    repository, each one's logical name (its library's, the unit's `prefix` or the harness's `harness_path`, then the
    file's directories and stem under the library's directory), and, from `read`, what each file requires of the
    others and what layer 1 reads in it (`library_commands`).  A module of the harness is read only once a file read
    requires it (`required`).  `images` are the modules the harness's images/dune file builds (`images_dune`)."""

    def __init__(self, root, unit, prefix, rels, modules, images):
        self.prefix = tuple(prefix.split("."))
        self.harness = harness_path(unit)
        # the harness's modules whose names the census reads (HARNESS_MODELLED), by their logical names
        self.models = frozenset(self.harness + name for name in HARNESS_MODELLED)
        self.images = frozenset(images)
        directory = root[:-len("proofs/lib/")]
        found = sorted([(root + rel, self.prefix, rel, None) for rel in rels]
                       + [(directory + rel, self.harness, rel, blob) for rel, blob in modules])
        self.paths = [path for path, _, _, _ in found]
        self.homes = [(library, rel) for _, library, rel, _ in found]
        self.names = [library + tuple(rel.removesuffix(".v").split("/")) for _, library, rel, _ in found]
        self.index = {path: n for n, path in enumerate(self.paths)}
        self.files = {name: n for n, name in enumerate(self.names)}
        self.by_stem = {}
        for n, name in enumerate(self.names):
            self.by_stem.setdefault(name[-1], []).append(n)
        # the harness's modules not read yet, by their blobs
        self.pending = {n: blob for n, (_, _, _, blob) in enumerate(found) if blob is not None}
        self.deps, self._resolved, self._closures, self._found = {}, {}, {}, {}
        self.coercions, self.delimits, self.implicits = {}, {}, {}
        # a file is a module of its library, named by the library's logical name, its directories and its stem; the
        # harness's Statements.v and Images.v are the modules whose names the census reads
        self.refused = {n: [(1, f"a file whose path is a module the census reads a name by, {rel}"
                                + ("" if file_refused(name[len(library):]) else f" of {'.'.join(library)}"), False,
                             rel.encode())]
                        for n, ((library, rel), name) in enumerate(zip(self.homes, self.names))
                        if file_refused(name) and name not in self.models}

    def module(self, path):
        """(the logical name of the library of the file `path`, its path under the library's directory)."""
        return self.homes[self.index[path]]

    def required(self):
        """[(path, blob)] of each module of the harness's theory that a file read requires and that is not read yet:
        read in its turn (`read`), it is a file of each closure that holds it."""
        return [(self.paths[m], self.pending[m])
                for m in sorted({m for deps in self.deps.values() for m in deps if m in self.pending})]

    def modelled(self, path, require=False):
        """Whether the module path `path` (its components) is one the census models: one from the root of a library of
        MODELLED; or, of the harness's theory (`harness_path`), a module under its images/ directory (HARNESS_IMAGES)
        that its images/dune file builds (`images`; for a `Require`, which loads a file, exactly: `images.Plain`), or,
        but for a `Require`, which loads Statements.v and Images.v as files (`resolve`), its Statements or its Images
        (HARNESS_MODELLED), whose names the census reads."""
        if any(path[:len(root)] == root for root in MODELLED_PATHS):
            return True
        rest = path[len(self.harness):] if path[:len(self.harness)] == self.harness else ()
        if rest[:1] == (HARNESS_IMAGES,):
            return len(rest) > 1 and rest[1] in self.images and (len(rest) == 2 or not require)
        return not require and rest[:1] in HARNESS_MODELLED

    def path_refused(self, path):
        """Whether a module path `path` (`library_commands`) is one the census reads a name by: one with a component of
        MODULE_HEADS; but a full path that names a file the census reads (of the unit's proofs/lib or of the harness's
        theory) names it (`file_refused`, over its library's logical name too, but for the harness's Statements and
        Images, whose names the census reads) and then modules of the file, which count only after it, and a full path
        to a module the census models (`modelled`) names the module the census reads."""
        parts = tuple(path.split("."))
        file = next((k for k in range(len(parts), 0, -1) if parts[:k] in self.files), None)
        if file is not None:
            return ((file_refused(parts[:file]) and parts[:file] not in self.models)
                    or not MODULE_HEADS.isdisjoint(parts[file:]))
        if self.modelled(parts):
            return False
        return not MODULE_HEADS.isdisjoint(parts)

    def read(self, path, data, commands):
        """Read what `library_commands` read in the bytes `data` of the file `path` (`commands`, its Commands): the
        files it requires, the sentences refused, a Require `resolve` refuses (or one the census cannot read; its text
        read from `data` here, `_refusal`) and a module command over a path `path_refused` refuses among them, each with
        whether its refusal stays in the file, and its coercions, scope keys and Implicit Types, which `refusal`
        reads."""
        n = self.index[path]
        self.pending.pop(n, None)
        refused = commands.refused + [(line, what, False, sentence) for line, what, paths, sentence in commands.heads
                                      if any(map(self.path_refused, paths))]
        deps = set()
        for line, prefix, names, where in commands.requires:
            for name in names or (None,):
                kind, found = (("refused", "a name the census cannot read") if name is None
                               else self.resolve(prefix, name))
                if kind == "files":
                    deps.update(found)
                elif kind == "refused":
                    refused.append(_refusal(data, line, f"a Require of {found}", where))
        deps.discard(n)
        if deps:
            self.deps[n] = tuple(deps)
        if refused:
            self.refused.setdefault(n, []).extend(refused)
        for table, found in ((self.coercions, commands.coercions), (self.delimits, commands.delimits),
                             (self.implicits, commands.implicits)):
            if found:
                table[n] = found

    def resolve(self, prefix, name):
        """What `From <prefix> Require <name>` (or `Require <name>`) loads: ("files", the files the census reads whose
        logical names start with the prefix and end with the name), ("modelled", None) for a module the census models
        (`modelled`), or ("refused", what) for any other.  Rocq 9.2 loads a file whose logical name is the full name
        before one whose name the full name ends (dune gives rocq the library it compiles by `-R`, under which a file
        is found by any suffix of its logical name): `Require OSSVerify.p.h.C.` loads the harness's C.v, not a proofs/lib
        file OSSVerify/p/h/C.v, though that one is compiled first (OSSV-573's w6-evidence/probes/require-exact).  So a
        name under the unit's proofs/lib loads the files of it so named; a name a file the census reads has, of the
        harness's theory, loads that file; an image module the harness's images/dune builds is the module the census
        models; and a name of a modelled library is that library's, but for a name with no prefix that ends the
        logical name of a file of the unit's proofs/lib, whose file the census reads as Rocq may load it: the census
        does not know which names an installed library holds, and Rocq loads for `Require Import Stdlib.ZArith.` a file
        `Stdlib/ZArith.v` of the proofs/lib (Stdlib's is Stdlib.ZArith.ZArith; for `From Stdlib Require Import ZArith.`
        Stdlib's).  Any other name under the harness's theory loads the files that end it, the proofs/lib's by a
        suffix too; one that names none (a file a dune rule makes, which the census does not read; a file under the
        harness's proofs/, which its barrier dune file keeps out of the theory) is refused, and so are another unit's
        proofs/lib (any other `OSSVerify.Proofs.*`) and a library the census does not model, which a name that is no
        full path and ends no file's logical name is taken for.  Where more than one file may be meant, it reads them
        all."""
        key = (prefix, name)
        if key not in self._resolved:
            first, last = tuple(prefix.split(".")) if prefix else (), tuple(name.split("."))
            full = first + last
            found = [n for n in self.by_stem.get(last[-1], ()) if len(self.names[n]) >= len(full)
                     and self.names[n][:len(first)] == first and self.names[n][-len(last):] == last]
            own = [n for n in found if self.homes[n][0] == self.prefix]
            exact = self.files.get(full)
            if full[:len(self.prefix)] == self.prefix:
                result = ("files", found) if found else ("refused", f"`{'.'.join(full)}`, which names no file of the "
                                                                    "unit's proofs/lib")
            elif full[:2] == ("OSSVerify", "Proofs"):
                result = ("refused", "another unit's proofs/lib")
            elif exact is not None:
                result = ("files", [exact])
            elif self.modelled(full, require=True):
                image = full[:len(self.harness) + 1] == self.harness + (HARNESS_IMAGES,)
                result = ("files", own) if own and not first and not image else ("modelled", None)
            elif full[:len(self.harness)] == self.harness:
                result = ("files", found) if found else ("refused", f"`{'.'.join(full)}`, which names no file of the "
                                                                    "harness's theory")
            elif found and not first:
                result = ("files", found)
            else:
                result = ("refused", "a library the census does not model")
            self._resolved[key] = result
        return self._resolved[key]

    def closure(self, n):
        """The files of file n's import closure: n and the files it requires, transitively."""
        if n not in self._closures:
            seen, todo = {n}, [n]
            while todo:
                for m in self.deps.get(todo.pop(), ()):
                    if m not in seen:
                        seen.add(m)
                        todo.append(m)
            self._closures[n] = seen
        return self._closures[n]

    def refusal(self, path, line, header):
        """(the reason layer 1 leaves the candidate statement `header` (its Header) of the file `path`, declared at
        `line`, unread for, what it is read from), or None.  A sentence of another file of its import closure
        (`closure`) counts only where its refusal crosses a Require (one not `local`, `library_commands`), and one of
        its own file only before it (at `line` or above), where its effect, file-local or not, reaches it: a sentence
        `library_commands` refuses, a file `file_refused` refuses; a coercion into a class that may reach a position the
        census reads, COERCION_TARGETS or a class from which a coercion of the closure reaches one (its own `A >-> B`
        and `B >-> Z` make A one, a source by its words, `_words`); a `Delimit Scope` of a key the statement spells
        (`%Z`, `% Z`, `%_Z`) by a word of the key (`_words`, in which a mark is the key's own character, as Rocq 9.2
        reads `Delimit Scope s with Z\\u0323.` and a plain `%Z` after it, and `Z\\u00a0` is the `Z` of the `%Z` that
        `normalize` makes of `%Z\\u00a0`), or an `Undelimit Scope` and any key; and in its own file an Implicit Types
        over a name the statement holds (`implicit_holds`).  It names each such one, and is read from each one's
        sentence (`_another_meaning`)."""
        n = self.index[path]
        files = self.closure(n)
        if n not in self._found:
            others = [m for m in files if m != n]
            self._found[n] = ([(self.paths[m], at, what, sentence) for m in others
                               for at, what, local, sentence in self.refused.get(m, ()) if not local],
                              [(self.paths[m], at, source, target, what, sentence) for m in others
                               for at, source, target, what, local, sentence in self.coercions.get(m, ()) if not local],
                              [(self.paths[m], at, key, what, sentence) for m in others
                               for at, key, what, local, sentence in self.delimits.get(m, ()) if not local])
        found, edges, delimits = self._found[n]
        own = self.paths[n]
        found = found + [(own, at, what, sentence) for at, what, _, sentence in self.refused.get(n, ()) if at <= line]
        edges = edges + [(own, at, source, target, what, sentence)
                         for at, source, target, what, _, sentence in self.coercions.get(n, ()) if at <= line]
        delimits = delimits + [(own, at, key, what, sentence)
                               for at, key, what, _, sentence in self.delimits.get(n, ()) if at <= line]
        reach, grown = set(COERCION_TARGETS), True
        while grown:
            grown = {word for _, _, source, target, _, _ in edges if target in reach for word in _words(source)} - reach
            reach |= grown
        found = sorted(found + [(file, at, what, sentence) for file, at, _, target, what, sentence in edges
                                if target is None or target in reach]
                       + [(file, at, what, sentence) for file, at, key, what, sentence in delimits
                          if any(re.search(r"%\s*_?" + (re.escape(word) + ROCQ_IDENT_AFTER if word else ROCQ_IDENT),
                                           header.text) for word in _words(key, marks=False) or [None])]
                       + [(own, at, what, sentence) for at, names, what, sentence in self.implicits.get(n, ())
                          if at <= line and implicit_holds(names, header)])
        return _another_meaning("its import closure holds", found) if found else None


# --------------------------------------------------------------- git

def run_git(repo, *args):
    """git's stdout (bytes) for `args` in the repository `repo`; Stop where git fails."""
    result = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, check=False)
    if result.returncode:
        raise Stop(f"git {' '.join(args)}: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout


class Git(object):
    """One `git cat-file --batch` process over a repository, for the whole census, and each revision's listing
    (`listing`), read once while it is kept."""

    def __init__(self, repo):
        self.repo = Path(repo)
        self.proc = subprocess.Popen(["git", "-C", str(self.repo), "cat-file", "--batch"],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.commit = None          # the census's commit (`revision`)
        self.listings = {}

    def __enter__(self):
        return self

    def __exit__(self, *_):
        # on any path git ends: at the end of its requests, or, when an error left an
        # answer unread, at the write to the closed stdout
        try:
            self.proc.stdin.close()
        except OSError:
            pass          # git ended early, with a request still buffered for it
        self.proc.stdout.close()
        self.proc.wait()

    def run(self, *args):
        return run_git(self.repo, *args)

    def _answer(self):
        """(the type, the bytes) of the object git answers for the request just written; (None, None) for none."""
        header = self.proc.stdout.readline()
        fields = header.split()
        if len(fields) != 3 or header.endswith(b" missing\n"):
            return None, None
        data = self.proc.stdout.read(int(fields[2]))
        self.proc.stdout.read(1)
        return fields[1], data

    def _object(self, spec):
        self.proc.stdin.write(spec.encode() + b"\n")
        self.proc.stdin.flush()
        return self._answer()

    def get(self, spec):
        return self._object(spec)[1]

    def blob(self, spec):
        """The bytes of the blob `spec` names (an object id, or `<commit>:<path>`), as `git cat-file blob` writes them;
        None where it names no object, or one that is no blob (a tree, a submodule's commit)."""
        kind, data = self._object(spec)
        return data if kind == b"blob" else None

    def text(self, spec):
        data = self.get(spec)
        if data is None:
            raise Stop(f"{spec}: not in the repository")
        return data.decode("utf8", errors="replace")

    def revision(self, rev):
        """The commit `rev` names, the census's, whose listing is kept for the whole census (`listing`)."""
        self.commit = self.run("rev-parse", "--verify", rev + "^{commit}").decode().strip()
        return self.commit

    def listing(self, commit):
        """(the entries of `git ls-tree -r -t -z <commit>` (bytes, `<mode> <type> <object name>\\t<path>`, in git's
        order: each tree before what it holds, which follows it whole), {path: the position of its entry}, {the
        position of a tree: the position after the last entry it holds}), read once per commit for every reader of the
        revision's tree while it is kept: the census commit's (`revision`) for the whole census, and the last other
        commit's (a verdict job's source commit, which layer 2 binds the job at) until another one is read."""
        found = self.listings.get(commit)
        if found is None:
            entries = [entry for entry in self.run("ls-tree", "-r", "-t", "-z", commit).split(b"\0") if entry]
            at, end, trees = {}, {}, []
            for n, entry in enumerate(entries):
                meta, path = entry.split(b"\t", 1)
                # the trees still open hold the entry, and those it is not under end before it
                while trees and not path.startswith(trees[-1][0]):
                    end[trees.pop()[1]] = n
                at[path] = n
                if meta.startswith(b"040000 "):
                    trees.append((path + b"/", n))
            for _, n in trees:
                end[n] = len(entries)
            found = entries, at, end
            self.listings = {kept: listing for kept, listing in self.listings.items() if kept == self.commit}
            self.listings[commit] = found
        return found

    def ls_tree(self, commit, paths=(), recursive=False):
        """The entries (bytes, `<mode> <type> <object name>\\t<path>`) that `git ls-tree [-r] -z <commit> [-- <paths>]`
        lists (each of `paths` from the repository's root), taken from the revision's one listing (`listing`), in its
        order, as git matches them: an entry is named by a path that is its own or a directory above it, and one given
        with its trailing `/` names only what is in it (and a submodule, which git takes for a directory); with no path,
        every entry is named.  With `recursive`, git lists each file named, a blob, a symbolic link or a submodule;
        without, it goes into a directory only when a path goes below it (or, with no path, into none), and lists each
        entry named there, a tree too, but never a directory it goes into."""
        entries, at, end = self.listing(commit)
        named = {path.encode("utf8", "surrogateescape") for path in paths}
        if not named:
            if recursive:
                return [entry for entry in entries if not entry.startswith(b"040000 ")]
            # each entry at the root: the next one after each entry and all that it holds
            out, n = [], 0
            while n < len(entries):
                out.append(entries[n])
                n = end.get(n, n + 1)
            return out
        # the directories a path goes below, which git goes into: each leading directory of each path
        down = {path[:i] for path in named for i in range(len(path)) if path[i:i + 1] == b"/"}
        # each path's own entry (given with its trailing `/`, a submodule's only) and the entries under it: every one
        # with `recursive`; else only those in the directories git goes into (`down`)
        picked = set()
        for path in named:
            slash = path.endswith(b"/")
            own = path[:-1] if slash else path
            n = at.get(own)
            if n is None:
                continue
            if not slash or entries[n].startswith(b"160000 "):
                picked.add(n)
            stop = end.get(n, n + 1)
            if recursive:
                picked.update(range(n + 1, stop))
            elif own in down:
                n += 1
                while n < stop:
                    picked.add(n)
                    meta, below = entries[n].split(b"\t", 1)
                    # past all a tree holds, where git does not go into it
                    n = end[n] if meta.startswith(b"040000 ") and below not in down else n + 1
        out = []
        for n in sorted(picked):
            entry = entries[n]
            meta, path = entry.split(b"\t", 1)
            tree = meta.startswith(b"040000 ")
            if recursive:
                if tree:
                    continue
            elif (b"/" in path and path[:path.rfind(b"/")] not in down) or (tree and path in down):
                continue
            out.append(entry)
        return out

    def entries(self, commit, paths, recursive=True):
        """[(path, git mode, object name)] of the entries `git ls-tree` lists for `paths` (`ls_tree`): with
        `recursive`, each file under them, a blob (mode 100644 or 100755), a symbolic link (120000: a blob that holds
        its target's path, not a file's text) or a submodule (160000: a commit); else the entries the paths name, a tree
        (040000) too."""
        out = []
        for entry in self.ls_tree(commit, paths, recursive):
            meta, path = entry.split(b"\t", 1)
            mode, _, name = meta.split()
            out.append((path.decode("utf8", errors="replace"), mode.decode(), name.decode()))
        return out

    def tool(self, layer2=False):
        """HEAD's commit if it holds the running census files (TOOL_FILES, and LAYER2_FILES where `layer2` runs) as
        TOOL_ROOT does, else uncommitted."""
        for path in TOOL_FILES + (LAYER2_FILES if layer2 else ()):
            if self.get(f"HEAD:{path}") != (TOOL_ROOT / path).read_bytes():
                return "uncommitted"
        return self.run("rev-parse", "--verify", "HEAD").decode().strip()


# --------------------------------------------------------------- tables

def read_tsv(path, columns, what):
    """Rows of a TSV with `#` comments and a header naming at least `columns`."""
    rows, header = [], None
    for number, line in enumerate(Path(path).read_text(encoding="utf8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if header is None:
            header = fields
            missing = [c for c in columns if c not in header]
            if missing:
                raise Stop(f"{path}: {what} header lacks {', '.join(missing)}")
            twice = [c for c in columns if header.count(c) > 1]
            if twice:
                raise Stop(f"{path}: {what} header names {', '.join(twice)} more than once")
            continue
        if len(fields) != len(header):
            raise Stop(f"{path}:{number}: {len(fields)} fields, the header has {len(header)}")
        rows.append((number, dict(zip(header, fields))))
    return rows


def read_kinds(text):
    """The kinds `--kinds` names; an empty list or a name not in KINDS stops the census."""
    kinds = [k.strip() for k in text.split(",")]
    unknown = [k for k in kinds if k not in KINDS]
    if unknown:
        raise Stop(f"--kinds {text!r}: the census reads {' and '.join(KINDS)}, not "
                   f"{', '.join(repr(k) for k in unknown)}")
    return frozenset(kinds)


def read_routes(path):
    """(project, harness, image) -> (line, route)."""
    routes = {}
    for number, line in enumerate(Path(path).read_text(encoding="utf8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if tuple(fields) == ROUTE_COLUMNS:
            continue
        if len(fields) != 4:
            raise Stop(f"{path}:{number}: expected project, harness, image, route")
        key = tuple(fields[:3])
        if key in routes:
            raise Stop(f"{path}:{number}: a second route for {'/'.join(key)}")
        if not fields[3].strip():
            raise Stop(f"{path}:{number}: an empty route for {'/'.join(key)}")
        routes[key] = (number, fields[3])
    return routes


def apply_routes(census, routes, path):
    """(project, harness, image) -> route, once each row names a group of the census that is
    not witnessed: a route for any other group would never be used."""
    status = {g.key: g.status for g in census.groups}
    for key, (number, _) in routes.items():
        if key not in status:
            raise Stop(f"{path}:{number}: a route for {'/'.join(key)}, which is no group of the census")
        if status[key] == "witnessed":
            raise Stop(f"{path}:{number}: a route for {'/'.join(key)}, which is witnessed and takes no route")
    return {key: route for key, (_, route) in routes.items()}


def read_verdicts(path):
    """(file, line, theorem) -> (row line, the unread_sha256 it is given for, statement ids covered)."""
    verdicts = {}
    for number, row in read_tsv(path, VERDICT_COLUMNS, "verdicts"):
        if not (row["line"].isascii() and row["line"].isdigit()):
            raise Stop(f"{path}:{number}: line {row['line']!r} is not a line number")
        key = (row["file"], int(row["line"]), row["theorem"])
        if key in verdicts:
            raise Stop(f"{path}:{number}: a second verdict for {key[0]}:{key[1]} {key[2]}")
        covers = row["covers"].strip()
        ids = [c.strip() for c in covers.split(",")]
        if covers != "-" and not all(ids):
            raise Stop(f"{path}:{number}: covers {row['covers']!r} is not statement ids or -")
        verdicts[key] = (number, row["unread_sha256"], frozenset() if covers == "-" else frozenset(ids))
    return verdicts


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest() if path else "-"


# --------------------------------------------------------------- the census

@dataclass
class Group:
    project: str
    harness: str
    image: str
    premises: list = field(default_factory=list)
    status: str = ""
    covering: dict = field(default_factory=dict)   # statement name -> candidate: layer 1 counts it, layer 2 passes it
    pending: dict = field(default_factory=dict)    # statement name -> unread candidates
    layer1: dict = field(default_factory=dict)     # statement name -> [(candidate, its Pair or None, why none)]
    layer2_reasons: dict = field(default_factory=dict)  # statement name -> why no pair of layer1's is witnessed
    layer2_job: str = ""                                # the verdict job whose pass covers a statement

    @property
    def key(self):
        return (self.project, self.harness, self.image)

    def order(self):
        rank = IMAGE_ORDER.index(self.image) if self.image in IMAGE_ORDER else len(IMAGE_ORDER)
        return (self.project, self.harness, rank, self.image)


@dataclass
class Census:
    rev: str
    commit: str
    tool: str
    kinds: frozenset
    groups: list
    left_out: list
    candidates: list


#: The full names layer 2's probe names a premise's configuration and limit by (CONFIGS, LIMITS): lps's
#: forced_only_cfg, and the names Shapes.v declares in its modules Env and Budgets (SHAPES_V_DIGESTS).
FULL_CONFIGS = {FORCED: pairs.RUN + "forced_only_cfg", ALLOC: pairs.CORE + ".Shapes.Env.alloc_forced_only",
                MAY_FAIL: pairs.CORE + ".Shapes.Env.may_fail"}
FULL_LIMITS = {STANDARD: pairs.CORE + ".Shapes.Budgets.Standard.lim_source",
               ASAN: pairs.CORE + ".Shapes.Budgets.Asan.lim_source"}


def layer2_pair(premise, candidate, library):
    """(the pairs.Pair of a premise and a candidate that covers it, None), or (None, why it has none).  The witness is
    named by its full kernel name: its library's logical name (`lib_dune`), its file's directories and stem under the
    proofs/lib, the modules it is declared in, its name; Rocq finds no constant by it for one in a functor or a module
    type, and the probe fails.  The premise is checked in the form of the candidate's point that covers it, or
    existential for a verdict's (an unread candidate has no point; each verdict that covers a statement at the census
    commit of generation 1 is over an existential).  A candidate with points is paired only with a premise one of them
    covers (`Candidate.covers`); one none covers is a broken invariant, and raises ValueError rather than take a form.
    The control is the premise at another image the harness's images/dune builds, the first in IMAGE_ORDER that the
    candidate states nothing over (any other one when it states something over each)."""
    if library is None:
        return None, "the census reads no logical name of its unit's proofs/lib"
    if premise.limit not in FULL_LIMITS:
        return None, f"the premise's limit `{premise.limit_text}` is no limit the probe names"
    module = library.prefix + tuple(candidate.rel.removesuffix(".v").split("/"))
    kernel = module + candidate.modules + (candidate.name,)
    if not all(isinstance(part, str) and ROCQ_IDENT_RE.fullmatch(part) for part in kernel):
        return None, f"`{'.'.join(map(str, kernel))}` is no name of Rocq's"
    points = candidate.points or ()
    if candidate.points is None:
        form = pairs.EXISTENTIAL
    else:
        form = next((point.form for point in points if point.covers(premise)), None)
        if form is None:
            raise ValueError(f"layer2_pair: no point of {candidate.name} ({candidate.file}:{candidate.line}) covers "
                             f"{premise.id}, and the census pairs a candidate with points only with a premise one "
                             "of them covers")
    over = [point.image for point in points] + [r[2] for point in points for r in point.refusals]
    stated = {image[1] for image in over + list(candidate.images or ()) if image and image[0] == "own"}
    built = [IMAGE_BUILDS[m].replace("-", "_") for m in IMAGE_MODULES if m in library.images]
    others = [image for image in IMAGE_ORDER if image in built and image != premise.image]
    if not others:
        return None, "the harness's images/dune builds no other image, at which the probe's control is"
    control = next((image for image in others if image not in stated), others[0])
    unit, shape = candidate.unit, SHAPES[premise.shape]
    # the role of each argument of the shape in the probe's statement check (layer2.py's `statement_check`): the image,
    # the limit and the configuration the census read, and a hole for each other one
    slots = tuple(arg if arg in ("img", "lim") else "cfg" if arg == shape.cfg else "_" for arg in shape.args)
    return pairs.Pair(unit=unit, statement=premise.id, file=candidate.file, line=candidate.line,
                      theorem=candidate.name, module=".".join(module), kernel=".".join(kernel), form=form,
                      harness=".".join(harness_path(unit)), library=".".join(library.prefix), image=premise.image,
                      control=control, predicate=premise.predicate, relation=premise.relation,
                      cfg=FULL_CONFIGS[premise.cfg] if premise.cfg else None, limit=FULL_LIMITS[premise.limit],
                      shape=premise.shape, slots=slots), None


def decide(census, verdicts, layer2=None):
    """Set each group's covering candidates and status.  A statement layer 1 counts covered (`Group.layer1`) is
    witnessed only when a verdict job of `verdicts` (`layer2.read_verdicts` of `layer2`, the module `load_layer2`
    gives; `verdicts` None without --layer2-jobs, `layer2` None without a layer-2 option) passes one of its pairs
    (`layer2.standing`); else it is unread, for Rocq's message or for why no verdict binds (without verdicts,
    `pairs.unrun`), which `Group.layer2_reasons` keeps, each reason's white space joined as `candidate` joins an unread
    candidate's (_BREAK_RE: why a pair has no probe may hold a raw path).  A group is unread when a statement is (that,
    or one an unread candidate without a verdict may cover: `Group.pending`), witnessed when each statement is, partial
    when some are, none when none are."""
    for group in census.groups:
        for premise in group.premises:
            reasons = []
            for candidate, pair, why in group.layer1.get(premise.name, ()):
                if pair is None:
                    reasons.append(_BREAK_RE.sub(" ", f"layer 2 has no probe for {candidate.name}: {why}"))
                    continue
                job, reason = (None, pairs.unrun(pair)) if verdicts is None else layer2.standing(pair, verdicts)
                if job is not None:
                    group.covering[premise.name], group.layer2_job = candidate, job
                    break
                reasons.append(reason)
            else:
                if reasons:
                    group.layer2_reasons[premise.name] = reasons
        covered = len(group.covering)
        group.status = ("unread" if group.pending or group.layer2_reasons
                        else "witnessed" if covered == len(group.premises) else "partial" if covered else "none")


# A precondition of layer 2 (LAYER2.md, "Preconditions", in the internal repository): what `read_units` refuses (an
# `env` or a `rule` in a dune file above the harness's directory or in that of its binaries, a dune file the census does
# not read under the harness's directory, a theory elsewhere that may stand for one the build loads) is what could
# change the build of job A beyond the generated dune files: a flag, a .vo file or an image written by a rule
# (the layer-2 tests' test_groups_layer2.py,
# test_a_dune_file_on_the_build_path_that_oft_generate_does_not_write_leaves_every_candidate_unread and
# test_what_dune_reads_anywhere_that_may_hide_a_theory_or_install_a_program_leaves_every_unit_unread).
def read_units(git, commit, roots):
    """What the census reads of each unit's proofs/lib at `commit`, `roots` {root: unit}: [(path, root, object name)]
    of its .v files; {root: the logical name of its library} for each unit it reads (`lib_dune`); {root: its causes}
    for each it reads none of, every candidate of the unit left unread, each cause (`<path> <why>`, the git object it is
    about: a symbolic link's target, another entry's object id, as bytes; empty for none) in a fixed order, the first
    the one its candidates' reason names (`take`); {root: [(path under the harness's directory, object
    name)]} of the .v files of its harness's theory that a Require may load as a file (`Library.resolve`): each file
    under the harness's directory (its dune file's `(include_subdirs qualified)`), Statements.v and Images.v too, but
    under its proofs/ and its counterexamples/, which their barrier dune files keep out of the theory (BARRIER_DIRS),
    and under its images/; and {root: the modules its images/dune file builds (`images_dune`)}.  The census reads a
    unit only as dune compiles its proof library and its harness's theory by the dune files `oft generate` writes, as
    tools/oft/check.py's `_lib_targets`
    checks those of a proof library: it reads none of it for an entry under its proofs/lib that `lib_entry_refused`
    refuses (a symbolic link, a submodule, a dune file below the library's own), or a proofs/lib/dune `lib_dune` does
    not read (or none); for a dune file (pairs.DUNE_FILES) of a directory above the harness's (the repository's root,
    projects/, projects/<project>/) but the root's dune-project, which `project_dune` reads (an `env` there reaches the
    rocq that compiles each directory below it, a `subdir` stanza adds rules to one, a dune-workspace sets the
    context and its binaries); and, under the harness's directory, for an entry that is no file the census reads
    (`mode_refused`: a symbolic link may stand for a directory and its dune files), a dune file but the harness's own
    (`harness_dune`; with none, the census reads no theory of the harness), the barrier proofs/dune and
    counterexamples/dune (`barrier_dune`; a barrier directory with none is refused, since the theory then takes what it
    holds) and images/dune (`images_dune`), and an entry of images/ but its dune file, whose rules make the modules
    there.  A directory of proofs/ other than lib/, or of counterexamples/, is outside the theory, below the barrier,
    and its dune files reach nothing the census reads: dune 3.23 refuses a `subdir` stanza's path out of the dune
    file's directory (`(subdir ../lib ...)`: `path outside the workspace`), and builds a rule's targets and applies an
    `env` stanza in it and below it only.  It
    reads none of a unit, too, for a dune file in the directory of its binaries (projects/<project>/bin/<harness>/),
    where a rule may write the ELF file its images/dune reads; and none of any unit for what the rest of the repository
    holds that its builds may load (`repository_refused`: a theory that may stand for one they load, by its name).
    Every cause is kept, in this order: the entries under its proofs/lib, its proofs/lib/dune, the dune files above its
    harness's directory and in that of its binaries, the harness's directory's (in `git ls-tree`'s order), and the
    repository's, which each unit has."""
    if not roots:
        return [], {}, {}, {}, {}

    def detail(mode, name):
        # what a cause is about: a symbolic link's target, or the entry's object id
        return (git.get(name) or b"") if mode == "120000" else name.encode()

    files, lib_dunes, causes = [], {}, {root: [] for root in roots}
    for path, mode, name in git.entries(commit, sorted(roots)):
        root = path[:path.index("/proofs/lib/") + len("/proofs/lib/")]
        why = lib_entry_refused(path[len(root):], mode)
        if why:
            causes[root].append((f"{path} {why}", detail(mode, name)))
        elif path[len(root):] == "dune":
            lib_dunes[root] = name
        elif path.endswith(".v"):
            files.append((path, root, name))

    def text(name):
        return git.get(name).decode("utf8", errors="replace")

    # the dune files above each harness's directory and in that of its binaries, whose ELF files its images/dune's rules
    # read (_IMAGE_RULE): those of dune's files outside the unit's directory that its build reads, which its layer 2
    # results' key holds (`pairs.dune_paths`)
    paths = {root: pairs.dune_paths(unit) for root, unit in roots.items()}
    directories = {root[:-len("proofs/lib/")]: root for root in roots}
    dunes = {}
    bins = {path for _, found in paths.values() for path in found}
    listed = sorted({path for above, found in paths.values() for path in above + found})
    for path, mode, name in git.entries(commit, listed, recursive=False):
        if mode == "040000":        # a directory named so is no file dune reads
            continue
        if path in bins:
            why = ("is a dune file in the directory of the unit's binaries, where a rule may write the ELF file its "
                   "images/dune reads in place of the one fetched there (dune 3.23 runs the rule when no file is "
                   "there)")
        else:
            why = mode_refused(mode) or (project_dune(text(name)) if path == "dune-project"
                                         else "is a dune file the census does not read")
        if why:
            dunes[path] = (f"{path} {why}", detail(mode, name))
    # each harness's directory and each of its directories, but in a barrier directory (BARRIER_DIRS) only its own
    # entries: proofs/lib/ is read above, and the rest of either is outside the theory
    top = git.entries(commit, sorted(directories), recursive=False)
    trees = [path + "/" for path, mode, _ in top if mode == "040000"]
    barriers = [path for path in trees if path.rstrip("/").rsplit("/", 1)[-1] in BARRIER_DIRS]
    below = [path for path in trees if path not in barriers]
    harness, images, theories, refused, barred = {}, {}, set(), {}, set()
    for path, mode, name in sorted(top + (git.entries(commit, barriers, recursive=False) if barriers else [])
                                   + (git.entries(commit, below) if below else [])):
        directory = "/".join(path.split("/", 3)[:3]) + "/"
        root, rel = directories[directory], path[len(directory):]
        dune = rel.rsplit("/", 1)[-1] in pairs.DUNE_FILES
        if mode == "040000" or (rel.split("/", 1)[0] in BARRIER_DIRS and not dune):
            continue
        if rel == "dune":
            theories.add(root)
        why = mode_refused(mode)
        if why is None and dune:
            if rel == "dune":
                why = harness_dune(text(name), roots[root])
            elif rel in (barrier + "/dune" for barrier in BARRIER_DIRS):
                barred.add(path)
                why = barrier_dune(text(name))
            elif rel == HARNESS_IMAGES + "/dune":
                built, why = images_dune(text(name), roots[root])
                images[root] = built or ()
            else:
                why = "is a dune file the census does not read"
        elif why is None and rel.startswith(HARNESS_IMAGES + "/"):
            why = (f"is in the harness's {HARNESS_IMAGES}/, whose modules the census reads only as the dune file "
                   "`oft generate` writes there builds them")
        elif why is None and rel.endswith(".v"):
            harness.setdefault(root, []).append((rel, name))
        if why:
            refused.setdefault(root, []).append((f"{path} {why}", detail(mode, name)))
    for path in barriers:
        if path + "dune" not in barred:
            refused.setdefault(directories["/".join(path.split("/", 3)[:3]) + "/"], []).append(
                (f"{path} holds no barrier dune file, so the harness's theory takes what it holds "
                 "(`(include_subdirs qualified)`), which the census does not read", b""))
    prefixes = {}
    for root, unit in roots.items():
        own = causes[root]
        prefix = None
        if root not in lib_dunes:
            own.append((f"{root}dune does not exist, so the census reads no logical name of the unit's proofs/lib",
                        b""))
        else:
            prefix, why = lib_dune(text(lib_dunes[root]), unit)
            if why:
                own.append((f"{root}dune {why}", lib_dunes[root].encode()))
        directory = root[:-len("proofs/lib/")]
        own += [dunes[path] for found in paths[root] for path in found if path in dunes]
        if root not in theories:
            own.append((f"{directory}dune does not exist, so the census reads no theory of the harness", b""))
        own += refused.get(root, [])
        if not own:
            prefixes[root] = prefix
    # the theories the units read load, each in its place, which no theory of the rest of the repository may stand for
    places = sorted([(name, None) for name in set(MODELLED) | set(LIB_THEORIES) if name != CORE[0]] + [CORE]
                    + [(".".join(harness_path(roots[root])), root[:-len("proofs/lib/")] + "dune") for root in prefixes]
                    + [(prefix, root + "dune") for root, prefix in prefixes.items()], key=str)
    problems = repository_refused(git, commit, places)
    if problems:
        for root in roots:
            causes[root] += problems
        prefixes = {}
    return files, prefixes, {root: found for root, found in causes.items() if found}, harness, images


def take(git, rev, kinds, verdicts=None, layer2=False):
    """Read the groups, their premises and the candidates at `rev` through `git`, the census's Git; `kinds` is
    read_kinds's, `verdicts` read_verdicts's and `layer2` whether layer 2 runs (a layer-2 option), whose files `# tool`
    then binds too (`Git.tool`)."""
    commit = git.revision(rev)
    tool = git.tool(layer2)
    check_shapes(parse_file("theories/Shapes.v", "Shapes", src=git.text(f"{commit}:theories/Shapes.v")))
    lines = git.text(f"{commit}:index/statements.tsv").splitlines()
    header = lines[0].split("\t") if lines else []
    for column in ("id", "kind", "builds", "reading", "status"):
        if column not in header:
            raise Stop(f"index/statements.tsv: no column {column}")
    groups, left_out, maybe_fail, no_premise = {}, [], [], []
    for number, line in enumerate(lines[1:], 2):
        if not line.strip():
            continue
        fields = line.split("\t")
        if len(fields) != len(header):
            raise Stop(f"index/statements.tsv:{number}: {len(fields)} fields, the header has {len(header)}")
        row = dict(zip(header, fields))
        if row["status"] != "proved":
            continue
        kind = row["kind"]
        if kind in KINDS and kind not in kinds:
            continue
        parts = row["id"].split("/")
        if len(parts) != 3:
            raise Stop(f"{row['id']}: not <project>/<harness>/<statement>")
        if kind in NO_PREMISE:
            no_premise.append((row["id"], kind))
            continue
        elif kind == "halts":
            if row["reading"] == "may-fail":
                left_out.append((row["id"], LEFT_OUT))
                maybe_fail.append(row["id"])
                continue
            image = row["builds"].replace("-", "_")
        elif kind == "agreement":
            if not row["builds"].startswith("plain,"):
                raise Stop(f"{row['id']}: agreement builds {row['builds']} do not start with plain")
            image = "plain"
        else:       # a kind in neither KINDS nor NO_PREMISE, or one added to KINDS with no reading here
            raise Stop(f"{row['id']}: kind {kind} is neither one with a budget premise "
                       f"({', '.join(KINDS)}) nor one without ({', '.join(NO_PREMISE)})")
        key = (parts[0], parts[1], image)
        groups.setdefault(key, Group(*key)).premises.append(row["id"])

    units = sorted({tuple(sid.split("/")[:2]) for sid in maybe_fail + [sid for sid, _ in no_premise]}
                   | {key[:2] for key in groups})
    statements = {}
    for unit in units:
        path = f"projects/{unit[0]}/{unit[1]}/Statements.v"
        statements[unit] = parse_file(path, "Statements", src=git.text(f"{commit}:{path}"))
    for sid in maybe_fail:
        shape, _ = definition(sid, statements[tuple(sid.split("/")[:2])])
        if shape != "halts_may_fail":
            raise Stop(f"{sid}: reading may-fail but shape {shape}, not halts_may_fail")
    for sid, kind in no_premise:
        shape, _ = definition(sid, statements[tuple(sid.split("/")[:2])], binders=True)
        if shape not in NO_PREMISE[kind]:
            raise Stop(f"{sid}: kind {kind} but shape {shape}, not {' or '.join(NO_PREMISE[kind])}")
    for group in groups.values():
        unit = (group.project, group.harness)
        group.premises = [read_premise(sid, statements[unit], unit) for sid in group.premises]
        for premise in group.premises:
            if premise.image != group.image:
                raise Stop(f"{premise.id}: premise image Images.{premise.image} "
                           f"is not the {group.image} group's")

    roots = {f"projects/{p}/{h}/proofs/lib/": (p, h) for p, h in sorted({k[:2] for k in groups})}
    # each unit's import closures (`Library`): its proofs/lib's logical name from its dune file, and what each of
    # its files requires and holds that layer 1 refuses; or why the census reads none of the unit (`read_units`)
    files, prefixes, unread_units, harness, images = read_units(git, commit, roots)
    rels = {}
    for path, root, _ in files:
        rels.setdefault(root, []).append(path[len(root):])
    libraries = {root: Library(root, roots[root], prefix, rels.get(root, []), harness.get(root, ()),
                               images.get(root, ()))
                 for root, prefix in prefixes.items()}
    # a symbol Rocq lexes whole changes only a statement whose text holds it (`redefinition`): a file whose
    # notations declare no other is parsed only when a candidate statement of its unit holds one, in the text
    # `redefinition` tests (`Header.body`)
    texts, held, to_parse, deferred = [], {}, [], []
    # layer 1 reads each blob once (`library_commands` reads nothing of the unit, `Library.read` the rest): a blob
    # that more than one file is, of a proofs/lib or a module of a harness's theory, in one unit or in several, is
    # read for the first and kept for the others
    shared = {name for name, count in (Counter(name for _, _, name in files)
                                       + Counter(blob for root in libraries for _, blob in harness.get(root, ())))
              .items() if count > 1}
    commands = {}

    def read_file(path, root, name, data):
        # the file lexed from its start once, for layer 1 and the prefilter, whose `command_at` lexes again the
        # text of each command it reads
        blank = blank_bytes(data)
        found = commands.get(name)
        if found is None:
            found = library_commands(data, blank)
            if name in shared:
                commands[name] = found
        libraries[root].read(path, data, found)
        redefines = may_redefine(data, blank)
        if redefines is True:
            to_parse.append((path, root, data))
        elif redefines:
            deferred.append((path, root, name, redefines))

    for path, root, name in files:
        data = git.get(name)
        if data is None:
            continue
        if root in libraries:
            read_file(path, root, name, data)
        if b"budget_refused" in data and b"valid_entry" in data:
            found = candidate_statements(path, path[len(root):], data.decode("utf8", errors="replace"))
            texts.append((path, root, found))
            held.setdefault(root, []).extend(header.body for _, _, _, header, _, _ in found)
    # a module of the harness's theory that a file read requires is a file of the closures that hold it, read as a
    # file of the proofs/lib is, in its turn, and so are the modules it requires (`Library.required`)
    wanted = True
    while wanted:
        wanted = [(path, root, name) for root, library in libraries.items() for path, name in library.required()]
        for path, root, name in wanted:
            read_file(path, root, name, git.get(name))
    to_parse += [(path, root, git.get(name)) for path, root, name, symbols in deferred
                 if any(symbol in body for body in held.get(root, ()) for symbol in symbols)]
    redefined = {}
    for path, root, data in to_parse:
        library, rel = libraries[root].module(path)
        vf = parse_file(path, rel, src=data.decode("utf8", errors="replace"))
        redefined.setdefault(roots[root], []).extend(
            (path, line, what, spellings, text) for line, what, spellings, text in redefinitions(vf, library))
    candidates = []
    for path, root, found in texts:
        library, basis = libraries.get(root), ()
        if library is None:
            # a unit the census reads none of: each candidate is listed, unread for its first cause first, and
            # read from every cause and the object each is about
            causes = unread_units[root]
            found = [(*statement, "; ".join(filter(None, (f"the census reads no candidate of its unit, since "
                                                          f"{causes[0][0]}", why))))
                     for *statement, why in found]
            basis = tuple(part for cause in causes for part in (cause[0].encode("utf8"), cause[1]))
        candidates += scan(path, path[len(root):], roots[root], found, redefined.get(roots[root], ()),
                           library and partial(library.refusal, path), basis)
    candidates.sort(key=lambda c: (c.unit, c.rel, c.line))

    statement_ids = {premise.id: (group.project, group.harness)
                     for group in groups.values() for premise in group.premises}
    unread = {}
    for candidate in candidates:
        if candidate.points is None:
            unread.setdefault((candidate.file, candidate.name), []).append(candidate)
    for (file, line, theorem), (number, given, covers) in (verdicts or {}).items():
        named = unread.get((file, theorem), [])
        matched = [c for c in named if c.line == line]
        if not matched and named:
            at = ", ".join(str(c.line) for c in named)
            raise Stop(f"verdict line {number}: {file} {theorem} names line {line}; the unread "
                       + (f"{theorem} in {file} is at line {at}" if len(named) == 1 else
                          f"theorems {theorem} in {file} are at lines {at}"))
        if not matched:
            raise Stop(f"verdict line {number}: {file}:{line} {theorem} matches no unread theorem")
        if len(matched) > 1:
            raise Stop(f"verdict line {number}: {file}:{line} has {len(matched)} unread theorems "
                       f"{theorem}; a verdict settles one")
        [candidate] = matched
        # a verdict is given for one statement and one reason, and what the reason is read from: a new or a changed
        # one voids it
        if given != candidate.unread_sha256:
            raise Stop(f"verdict line {number}: {file}:{line} {theorem}: the verdict is given for unread_sha256 "
                       f"{given!r}, and the theorem's is {candidate.unread_sha256}, of its statement, what its reason "
                       f"is read from and the reason it is unread for now: {candidate.reason}")
        for sid in covers:
            if statement_ids.get(sid) != candidate.unit:
                raise Stop(f"verdict line {number}: {sid} is not a statement of "
                           f"{'/'.join(candidate.unit)} in this census")
        candidate.verdict = covers

    # each candidate that covers a statement, with the Pair layer 2 checks it by (`layer2_pair`), or why it has none
    by_unit = {}
    for candidate in candidates:
        by_unit.setdefault(candidate.unit, []).append(candidate)
    ordered = sorted(groups.values(), key=Group.order)
    for group in ordered:
        found = by_unit.get((group.project, group.harness), [])
        library = libraries.get(f"projects/{group.project}/{group.harness}/proofs/lib/")
        for premise in group.premises:
            cover = [c for c in found if c.covers(premise)]
            if cover:
                group.layer1[premise.name] = [(c, *layer2_pair(premise, c, library)) for c in cover]
            else:
                pending = [c for c in found if c.may_cover(premise)]
                if pending:
                    group.pending[premise.name] = pending
    return Census(rev, commit, tool, kinds, ordered, left_out, candidates)


def read_cost_table(path):
    """(project, harness, image) -> route."""
    table = {}
    for number, row in read_tsv(path, ("project", "harness", "image", "route"), "cost table"):
        key = (row["project"], row["harness"], row["image"])
        if key in table:
            raise Stop(f"{path}:{number}: a second row for {'/'.join(key)}")
        table[key] = row["route"]
    return table


def write(census, out, table, routes, args, jobs):
    """Write the census TSV, `jobs` the rows of its `# layer2 jobs` section (`layer2.rows`; none where --layer2-jobs is
    not given); return the counts line."""
    groups = census.groups
    counts = {status: sum(g.status == status for g in groups) for status in ("witnessed", "partial", "none", "unread")}
    units = {(g.project, g.harness) for g in groups}
    open_units = {(g.project, g.harness) for g in groups if g.status != "witnessed"}
    line = (f"# counts\tgroups={len(groups)}\tharnesses={len(units)}\twitnessed={counts['witnessed']}\t"
            f"partial={counts['partial']}\tnone={counts['none']}\tunread={counts['unread']}\t"
            f"not-witnessed-units={len(open_units)}")
    rows = ["# budgetwit groups: the budget-premise group census",
            f"# rev\t{census.rev}\t{census.commit}",
            f"# tool\t{census.tool}",
            f"# kinds\t{','.join(k for k in KINDS if k in census.kinds)}",
            f"# verdicts\t{args.verdicts or '-'}\t{digest(args.verdicts)}",
            f"# layer2-jobs\t{args.layer2_jobs or '-'}\t{digest(args.layer2_jobs)}",
            f"# routes\t{args.routes or '-'}\t{digest(args.routes)}",
            f"# cost-table\t{args.cost_table}\t{digest(args.cost_table)}",
            line,
            "\t".join(COLUMNS)]
    for g in groups:
        uncovered = [p.name for p in g.premises if p.name not in g.covering]
        notes = []
        if g.pending:
            notes.append("undecided: " + "; ".join(
                f"{name} ({', '.join(f'{c.rel}:{c.line} {c.name}' for c in found)})"
                for name, found in g.pending.items()))
        if g.layer2_reasons:
            notes.append("layer 2: " + "; ".join(f"{name} ({' | '.join(reasons)})"
                                                 for name, reasons in g.layer2_reasons.items()))
        if g.status == "witnessed":
            notes.append(f"layer 2 verdict job {g.layer2_job}")
        if g.status in ("partial", "unread"):
            notes.append("uncovered: " + ",".join(uncovered))
        route = "-" if g.status == "witnessed" else routes.get(g.key, table.get(g.key, "-"))
        rows.append("\t".join((
            g.project, g.harness, g.image,
            ",".join(p.name for p in g.premises),
            ";".join(p.form for p in g.premises),
            ";".join(f"{p.name}={g.covering[p.name].rel}:{g.covering[p.name].name}"
                     if p.name in g.covering else f"{p.name}=-" for p in g.premises),
            g.status,
            "yes" if g.key in table else "no",
            table.get(g.key, "-"),
            route,
            "; ".join(notes) or "-")))
    listed = {g.key for g in groups}
    missing = [g for g in groups if g.key not in table]
    extra = sorted(key for key in table if key not in listed)
    unread = [c for c in census.candidates if c.points is None]
    rows.append(f"# layer2 jobs\t{len(jobs)}")
    rows += jobs
    rows.append(f"# left out\t{len(census.left_out)}")
    rows += [f"{sid}\t{reason}" for sid, reason in census.left_out]
    rows.append(f"# not in cost table\t{len(missing)}")
    rows += ["/".join(g.key) for g in missing]
    rows.append(f"# cost table groups not in the list\t{len(extra)}")
    rows += ["/".join(key) for key in extra]
    rows.append(f"# unread\t{len(unread)}")
    rows += [f"{c.file}:{c.line}\t{c.name}\t"
             f"{'no verdict' if c.verdict is None else ','.join(sorted(c.verdict)) or '-'}\t{c.reason}\t"
             f"{c.unread_sha256}\t{c.text}"
             for c in unread]
    Path(out).write_text("\n".join(rows) + "\n", encoding="utf8")
    return line


#: The name `load_layer2` imports layer2.py under: one module for the census and for the tests beside it.
LAYER2_MODULE = "budgetwit_layer2"


def load_layer2(option):
    """layer2.py of LAYER2_DIR, for the layer-2 option `option`, imported once by its path, as LAYER2_MODULE: only
    here, so that a census without such an option runs layer 1 alone and reads none of layer 2's files, which only the
    internal repository has (a release carries no dev/stream/).  Where this tree has no layer2.py, `option` stops the
    census.  layer2.py imports pairs.py of this package, as tools.budgetwit.pairs."""
    module = sys.modules.get(LAYER2_MODULE)
    if module is not None:
        return module
    path = TOOL_ROOT / LAYER2_DIR / "layer2.py"
    if not path.is_file():
        raise Stop(f"{option}: layer 2 runs only in the internal repository, and this tree has no "
                   f"{LAYER2_DIR}/layer2.py")
    spec = importlib.util.spec_from_file_location(LAYER2_MODULE, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[LAYER2_MODULE] = module
    try:
        spec.loader.exec_module(module)
    except BaseException:
        del sys.modules[LAYER2_MODULE]
        raise
    return module


def command(args, repo):
    """The `groups` subcommand: 0, or 3 when a group is unread (the output is written).  With `--layer2-jobs`, it
    reads layer 2's verdict jobs from the build cluster's bucket (`layer2.read_verdicts`); with `--layer2-probes`, it
    writes what the operator submits to layer 2's jobs for the pairs layer 1 counts (`layer2.write_probes`).  Without
    either it runs layer 1 alone (`load_layer2`)."""
    kinds = read_kinds(args.kinds)
    table = read_cost_table(args.cost_table)
    routes = read_routes(args.routes) if args.routes else {}
    verdicts = read_verdicts(args.verdicts) if args.verdicts else None
    option = "--layer2-jobs" if args.layer2_jobs else "--layer2-probes" if args.layer2_probes else None
    layer2 = load_layer2(option) if option else None
    jobs = layer2.read_jobs(args.layer2_jobs) if args.layer2_jobs else None
    if args.layer2_probes:
        layer2.empty_directory(args.layer2_probes)
    # one `git cat-file --batch` and the revisions' listings (`Git`), for layer 1 and for layer 2
    with Git(repo) as git:
        census = take(git, args.rev, kinds, verdicts, layer2 is not None)
        # the pairs layer 1 counts, in the groups' order, each a statement and a candidate that covers it
        counted = [pair for group in census.groups for premise in group.premises
                   for _, pair, _ in group.layer1.get(premise.name, ()) if pair is not None]
        # the kit job the probes give job A, read before the output is written: a census it stops writes none
        kit = layer2.probes_kit(counted, census.commit, git) if args.layer2_probes else None
        found = None if jobs is None else layer2.read_verdicts(jobs, counted, census.commit, git)
        decide(census, found, layer2)
        routes = apply_routes(census, routes, args.routes)
        rows = [] if found is None else layer2.rows(found, {pair.unit for pair in counted})
        line = write(census, args.out, table, routes, args, rows)
        if args.layer2_probes:
            nonce, units = layer2.write_probes(counted, args.layer2_probes,
                                               [f"budgetwit groups --layer2-probes\t{census.rev}\t{census.commit}",
                                                f"tool\t{census.tool}"], census.commit, git, kit)
            statements = len({pair.key[:2] for pair in counted})
            print(f"# layer2-probes\t{len(counted)} pairs of {statements} statements in {units} units\t"
                  f"{args.layer2_probes}\tnonce {nonce}")
    print(line)
    return 3 if any(g.status == "unread" for g in census.groups) else 0
