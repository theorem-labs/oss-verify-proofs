"""Address-only image twins, checked against corresponding released source code."""
from datetime import date
from pathlib import Path
import re

from .rocqparse import IDENT, QID, TOKEN_AFTER, TOKEN_BEFORE, Index, blank_text, header_blocks, parse_file
from .retarget import (HEX, Rewriter, checked_addresses, corresponding_module, referenced_modules, render_files,
                       reviewed_lines, reviewed_renames, write_files)

# Each image's twins live in one directory under BudgetWit; the twin of a twin
# moves to the target image's directory whatever the depth of its released sources.
TWIN_SUBDIRS = {"plain": (), "ubsan": ("U",), "asan": ("AW",), "asan_ubsan": ("BW",)}
# Released lanes that rename their files: the asan_ubsan lane's YB13 is the asan
# lane's AB13 (in B, AU, ReusableB, Reusable or R/B), a flat ubsan lane's UH04 is
# the plain lane's YH04. A counterpart can also keep the basename.
RENAMED_LANES = {("asan", "asan_ubsan"): ("A", "Y"), ("plain", "ubsan"): ("Y", "U")}
# Released lanes that name each of their own files X_u: jsoncons/fuzz_json_cursor's
# ubsan lane has U/Pm10Exit_u.v for the plain lane's Pm10Exit.v. A lane file is paired
# by that name only where no target lane file has its basename or renamed basename:
# another lane's X_u can be a file of its own (simdjson/fuzz_ondemand's U/Od_pstr_u.v
# is P/Od_pstr_u.v's counterpart, and U/Od_pstr.v is P/Od_pstr.v's).
SUFFIXED_LANES = {("plain", "ubsan"): "_u"}
# The provenance line of an image twin: the lib-relative released file it is made from.
OWNER = re.compile(r"made from\s+((?:" + IDENT + r"/)*" + IDENT + r")\.v\s+for\b")
# A released file whose only sentence re-exports one module (comments blanked).
WRAPPER = re.compile(r"\s*(?:From\s+(" + QID + r")\s+)?Require\s+Export\s+(" + QID + r")\s*\.\s*")


def counterpart_names(basename, source, target, lane_prefixes=()):
    """The basename and each renamed basename a target counterpart can have: by the lane's
    RENAMED_LANES prefix and by the caller's (FROM, TO) prefixes (`image --lane-prefix`:
    jsoncons/fuzz_ubjson_encoder's flat ubsan lane has Eu0Exit.v for the plain Es0Exit.v)."""
    prefixes = [RENAMED_LANES[source, target]] if (source, target) in RENAMED_LANES else []
    names = [basename] + [new + basename[len(old):] for old, new in prefixes + list(lane_prefixes)
                          if basename.startswith(old) and len(basename) > len(old)]
    return tuple(dict.fromkeys(names))


def twin_parts(unit, image):
    if image not in TWIN_SUBDIRS:
        raise ValueError(f"{unit.name}: no twin directory for image {image!r}; known: {', '.join(TWIN_SUBDIRS)}")
    return (unit.twin_dir,) + TWIN_SUBDIRS[image]


def twin_namespace(unit, image):
    return ".".join((unit.package,) + twin_parts(unit, image))


def twin_directory(unit, image):
    return unit.lib_dir.joinpath(*twin_parts(unit, image))


def derived_image_names(unit, source, target):
    """`Images.<source>_x` -> `Images.<target>_x` for each such pair the Images module defines."""
    path = unit.directory / "Images.v"
    defined = {item.name for item in parse_file(str(path), "Images").decls()} if path.exists() else set()
    return {"Images." + name: "Images." + target + name[len(source):] for name in sorted(defined)
            if name.startswith(source + "_") and target + name[len(source):] in defined}


# Words that make a capitalised image name ("ASan build") name the image, not the runtime.
IMAGE_WORDS = r"(?:images?|builds?|binar(?:y|ies)|runs?|trees?|tops?|twins?|ELF|lanes?)"


def names_image(comment, source, target):
    """Whether a comment names the source image: the image's name as the unit writes it
    (lowercase: Images.asan, fuzz_fnmatch.asan, "knock asan ofl_head"), or a capitalised
    one next to an image word ("the ASan build"). The runtime is not the image: a symbol
    (asan.module_dtor), "ASan's fprintf" and "the ASan target limit" are true of both
    builds, and the target's own name (asan-ubsan, ASan+UBSan) is the target."""
    def spelled(image):
        return r"[-_ +]?".join(map(re.escape, image.split("_")))
    target_name = re.compile(spelled(target) + r"(?![A-Za-z0-9_])", re.I)
    for match in re.finditer(r"(?<![A-Za-z0-9_])(" + spelled(source) + r")(?![A-Za-z0-9_])", comment, re.I):
        if target_name.match(comment, match.start()) or re.match(r"\.[A-Za-z_]", comment[match.end():]):
            continue
        if match[1] == match[1].lower():
            return True
        if (re.match(r"(?:['\u2019]s)?\s+" + IMAGE_WORDS + r"\b", comment[match.end():], re.I)
                or re.search(r"\b" + IMAGE_WORDS + r"\s+$", comment[:match.start()], re.I)):
            return True
    return False


def unmapped_comments(text, source, target, addresses, source_files, twin_dir, ignore=()):
    """(line, comment, reasons) for each line of a rendered twin whose comment still
    carries the source image: its name, its twin directory (lib/BudgetWit/AW), a
    relocated address or a paired source file. Comments are not proof: the twin
    keeps the source twin's, for a person to fix."""
    files = re.compile(TOKEN_BEFORE + r"(?:" + "|".join(map(re.escape, sorted(source_files))) + r")" + TOKEN_AFTER
                       ) if source_files else None
    # The plain set is BudgetWit itself: its path names no image.
    directory = re.compile(r"(?<![A-Za-z0-9_])" + r"[/.]".join(map(re.escape, twin_dir)) + r"(?![A-Za-z0-9_])"
                           ) if len(twin_dir) > 1 else None
    found = []
    for number, (line, code) in enumerate(zip(text.splitlines(), blank_text(text, strings=False).splitlines()), 1):
        if line in ignore:
            continue
        comment = " ".join("".join(c if k == " " else " " for c, k in zip(line, code)).split())
        reasons = [reason for reason, hit in (
            (f"names {source}", names_image(comment, source, target)),
            (f"names {'/'.join(twin_dir)}", directory and directory.search(comment)),
            ("a source address", any(addresses.get(h, h) != h for h in HEX.findall(comment))),
            ("a source file", files and files.search(comment))) if hit]
        if reasons:
            found.append((number, comment, reasons))
    return found


# Leading header lines that are licence and provenance records, kept before the twin's own line.
LICENCE = ("(* Copyright", "(* SPDX", "(* Modified by", "(* Ported to", "(* Machine-generated", "(* This file states")


def twin_header(rendered, source_twin, owner_text, target_text, line):
    """The rendered twin with the header of what it now is, or None when the source twin
    has no one-line made-from header block to say what it was made from.

    The paired target released file's leading comments word for word (its licence and
    data lines describe the numbers the twin now holds), the source twin's own added
    Modified lines, LINE, the target file's other leading comments, then the source
    twin's other added comments. A twin of a file both images share (TARGET_TEXT None)
    keeps its header, LINE in place of its made-from line."""
    blocks, rest = header_blocks(rendered)
    source_blocks, _ = header_blocks(source_twin)
    made = [k for k, block in enumerate(source_blocks) if len(block) == 1 and OWNER.search(block[0])]
    if len(made) != 1 or len(source_blocks) != len(blocks):
        return None
    if target_text is None:
        new = [block if k != made[0] else [line] for k, block in enumerate(blocks)]
    else:
        owned = ["\n".join(block) for block in header_blocks(owner_text)[0]]
        added = [k for k, block in enumerate(source_blocks) if k != made[0] and "\n".join(block) not in owned]
        target_blocks, _ = header_blocks(target_text)
        # A released header line the source twin restates with its twins' names
        # (YA0e.lv as YA0e_w.lv) keeps that restatement in the target line's place.
        restated, target_texts = {}, {"\n".join(block) for block in target_blocks}
        for k in list(added):
            text = "\n".join(source_blocks[k])
            plain = re.sub(r"\b(\w+?)_w\b", r"\1", text)
            if plain != text and plain in owned and plain in target_texts:
                restated[plain] = blocks[k]
                added.remove(k)
        target_blocks = [restated.get("\n".join(block), block) for block in target_blocks]
        n = 0
        while n < len(target_blocks) and target_blocks[n][0].lstrip().startswith(LICENCE):
            n += 1
        modified = [blocks[k] for k in added if blocks[k][0].lstrip().startswith("(* Modified by")]
        new = (target_blocks[:n] + modified + [[line]] + target_blocks[n:]
               + [blocks[k] for k in added if not blocks[k][0].lstrip().startswith("(* Modified by")])
    return "\n".join([text for block in new for text in block] + rest)


def other_witness_files(unit, source, source_dir, files):
    """The files of the source set that belong to another image's witness: they import that
    image's twins (BudgetWit/AsanWitness.v imports BudgetWit.AW), or import such a file."""
    others = tuple(twin_namespace(unit, name) + "." for name, parts in TWIN_SUBDIRS.items() if name != source and parts)
    requires = {}
    for path in files:
        module = ".".join((twin_namespace(unit, source),) + path.relative_to(source_dir).with_suffix("").parts)
        requires[module] = (path, [name for _, name in parse_file(str(path), module).requires])
    found, changed = {}, True
    while changed:
        changed = False
        for module, (path, names) in requires.items():
            if module not in found and any(name.startswith(others) or name in found for name in names):
                found[module] = path
                changed = True
    return sorted(found.values())


def substitute(unit, source, target, out_dir, source_dir=None, renames=None, lane_prefixes=()):
    source, source_module = unit.image(source)
    target, target_module = unit.image(target)
    if source == target:
        raise ValueError("--from and --to must name different images")
    source_dir = Path(source_dir) if source_dir else twin_directory(unit, source)
    output = Path(out_dir)
    # BudgetWit holds the plain twins and, below it, the other images' twin directories.
    others = [twin_directory(unit, name).resolve() for name, parts in TWIN_SUBDIRS.items() if name != source and parts]
    files = sorted(path for path in source_dir.rglob("*.v")
                   if not any(path.resolve().is_relative_to(other) for other in others))
    left_out = other_witness_files(unit, source, source_dir, files)
    files = [path for path in files if path not in left_out]
    if not files:
        raise ValueError(f"{source_dir}: no already-written witness .v files")
    if output.resolve() == source_dir.resolve():
        raise ValueError("image output must differ from the source witness directory")
    ix = Index(unit.lib_dir, unit.package, twin_dir=unit.twin_dir)
    images = {}
    for module, vf in ix.files.items():
        images[module] = {name for name, image_module in unit.image_modules.items()
                          if any(required.endswith(".images." + image_module) for _, required in vf.requires)}
    lane_cache = {}

    def lane(module, seen=None):
        if module in lane_cache:
            return lane_cache[module]
        if images[module]:
            return images[module]
        seen = set() if seen is None else seen
        if module in seen:
            return set()
        seen.add(module)
        found = set()
        for _, required in ix.files[module].requires:
            resolved = ix._full_module(required, module)
            # A module that itself imports several images (YImgTop's one file for
            # the asan and asan_ubsan images) is shared by them: it gives an
            # importer none of its images.
            if resolved and len(images[resolved]) < 2:
                found.update(lane(resolved, seen))
        lane_cache[module] = found
        return found

    def exported(module):
        """The module a one-line `Require Export` wrapper stands for, through wrappers; else the module."""
        seen = set()
        while module not in seen:
            seen.add(module)
            match = WRAPPER.fullmatch(blank_text(ix.files[module].src))
            resolved = match and ix._full_module(".".join(filter(None, (match[1], match[2]))), module)
            if not resolved:
                return module
            module = resolved
        return module

    lists_cache, requires_cache = {}, {}

    def import_list(module):
        """A module's imports in textual order, each (kind, module) resolved where the library has it."""
        if module not in lists_cache:
            lists_cache[module] = [(kind, ix._full_module(required, module) or required)
                                   for kind, required in ix.files[module].requires]
        return lists_cache[module]

    def requires(module):
        if module not in requires_cache:
            requires_cache[module] = {name for _, name in import_list(module) if name in ix.files}
        return requires_cache[module]

    by_stem = {}
    for module in ix.files:
        by_stem.setdefault(module.rsplit(".", 1)[1], []).append(module)

    def lane_candidates(module, names):
        return [(m, ix.files[m]) for name in names for m in by_stem.get(name, ()) if m != module and lane(m) == {target}]

    def lane_names(module):
        """The names a source-lane module's target-lane counterpart can have, and the target-lane
        modules by them: its basename or renamed basename or, where no target-lane module has
        either, its suffixed basename."""
        basename = module.rsplit(".", 1)[1]
        names = counterpart_names(basename, source, target, lane_prefixes)
        candidates = lane_candidates(module, names)
        if not candidates and (source, target) in SUFFIXED_LANES:
            names += (basename + SUFFIXED_LANES[source, target],)
            candidates = lane_candidates(module, names[-1:])
        return names, candidates

    # The released trees' correspondence, read for the whole library so that a run
    # over one twin pairs as a run over all of them would: each source-lane module's
    # one counterpart in the target lane, then each module whose counterpart the
    # released import lists name (A/AB01.v imports Reusable.YK09 where B/YB01.v
    # imports B.YK09), to a fixpoint. A missing or ambiguous one is left out here.
    known, unnamed = {}, set()
    for module in sorted(ix.files):
        if lane(module) == {source}:
            names, candidates = lane_names(module)
            if not candidates:
                unnamed.add(module)
                continue
            try:
                known[module] = corresponding_module(ix.files[module], unit.lib_dir, unit.lib_dir, candidates, target, names)
            except ValueError:
                pass

    def same_import(x, y):
        """Whether a source module's import x is its counterpart's import y."""
        return known.get(x, x) == y or (x.endswith(".images." + source_module)
                                        and y == x[:-len(source_module)] + target_module)

    def listed(a, b):
        """For each module a imports that no file is named for and that has no counterpart yet:
        (b's import at its place, None) where the import lists of a and b agree at every other
        place, else (None, how the lists differ)."""
        xs, ys = import_list(a), import_list(b)
        open_modules = [x for _, x in xs if x in unnamed and x not in known]
        if not open_modules:
            return {}
        if len(xs) != len(ys):
            return dict.fromkeys(open_modules, (None, f"{len(xs)} imports against {len(ys)}"))
        differ = [k for k, ((u, x), (v, y)) in enumerate(zip(xs, ys)) if u != v or not same_import(x, y)]
        found = dict.fromkeys(open_modules, (None, "1 place differs" if len(differ) == 1 else f"{len(differ)} places differ"))
        if len(differ) == 1 and xs[differ[0]][1] in found:
            found[xs[differ[0]][1]] = (ys[differ[0]][1], None)
        return found

    # Code-range files are named by addresses that move between builds: jsoncons/
    # fuzz_ubjson_encoder's Es0Exit.v imports Es0_code_r1ff24_20000 where Eu0Exit.v
    # imports Eu0_code_r20174_21000. A source-lane module no target-lane file is named
    # for is paired with the target-lane module that the import lists of every known
    # pair importing it name at its place, in lists that agree at every other place,
    # when no list names that module for another and it is no other's counterpart.
    verdicts, claims = {}, {}

    def by_lists():
        verdicts.clear()
        claims.clear()
        for a, b in sorted(known.items()):
            for module, (counterpart, how) in listed(a, b).items():
                verdicts.setdefault(module, []).append((a, b, counterpart, how))
                if counterpart:
                    claims.setdefault(counterpart, set()).add(module)
        taken = set(known.values())
        found = {}
        for module, said in verdicts.items():
            named = {counterpart for _, _, counterpart, _ in said}
            counterpart = next(iter(named))
            if (named == {counterpart} and counterpart in ix.files and lane(counterpart) == {target}
                    and counterpart not in taken and claims[counterpart] == {module}):
                found[module] = counterpart
        return sorted(found.items())

    evidence, todo = {}, sorted(known.items())
    while todo:
        taken = set(known.values())
        for a, b in todo:
            for module in requires(a) - requires(b):
                if lane(module) == {source} or module in known:
                    continue
                names = counterpart_names(module.rsplit(".", 1)[1], source, target, lane_prefixes)
                evidence.setdefault(module, set()).update(
                    c for c in requires(b) - requires(a)
                    if c.rsplit(".", 1)[1] in names and c not in taken and not lane(c) - {target})
        todo = [(module, known.setdefault(module, next(iter(found)))) for module, found in sorted(evidence.items())
                if module not in known and len(found) == 1]
        if not todo:
            todo = by_lists()
            known.update(todo)

    def relative(module):
        return Path(ix.files[module].path).relative_to(unit.lib_dir).as_posix() if module in ix.files else module

    def lane_counterpart(module):
        """The one target-lane counterpart of a source-lane module: by name, else by the released import lists."""
        if module in known:
            return known[module]
        names, candidates = lane_names(module)
        if candidates:
            return corresponding_module(ix.files[module], unit.lib_dir, unit.lib_dir, candidates, target, names)
        message = (f"{ix.files[module].path}: expected one corresponding {target} source; found 0: no {target} lane "
                   f"module is named " + (", ".join(names[:-1]) + " or " if len(names) > 1 else "") + names[-1] + ", and ")
        said = verdicts.get(module)
        if not said:
            raise ValueError(message + "no pair of released files imports it")
        message += "the released import lists of the pairs that import it name none: " + "; ".join(
            f"{relative(a)} against {relative(b)}" + (f" names {relative(counterpart)}" if counterpart else f": {how}")
            for a, b, counterpart, how in said)
        named = {counterpart for _, _, counterpart, _ in said}
        if len(named) == 1 and None not in named:
            counterpart = next(iter(named))
            owners = [a for a, b in known.items() if b == counterpart]
            if counterpart not in ix.files or lane(counterpart) != {target}:
                message += f", which is no {target} lane module"
            elif owners:
                message += f", which is {relative(owners[0])}'s counterpart"
            else:
                message += ", which they name for " + ", ".join(map(relative, sorted(claims[counterpart] - {module}))) + " too"
        raise ValueError(message)

    folder_map, taken = {}, {}
    for a, b in known.items():
        folder_map.setdefault(a.rsplit(".", 1)[0], set()).add(b.rsplit(".", 1)[0])
        taken[b] = a

    def counterparts(module):
        """The target counterparts of a module of no single image: by the released import
        lists, and by name in the folder the module's folder corresponds to."""
        found = set(evidence.get(module, ()))
        folder, basename = module.rsplit(".", 1)
        prefix = max((p for p in folder_map if folder == p or folder.startswith(p + ".")), key=len, default=None)
        for target_folder in sorted(folder_map.get(prefix, ())):
            for name in counterpart_names(basename, source, target, lane_prefixes):
                candidate = target_folder + folder[len(prefix):] + "." + name
                if (candidate != module and candidate in ix.files and not lane(candidate) - {target}
                        and taken.get(candidate, module) == module):
                    found.add(candidate)
        return sorted(found)

    pairs = {}
    referenced = referenced_modules(files, ix, unit)
    # An image twin names the released file it copies ("made from A/AB01.v for the
    # ASan run ...") without importing it; that file is checked like an import.
    for path in files:
        for match in OWNER.finditer(path.read_text(encoding="utf8")):
            owner = unit.qualify(match[1].replace("/", "."))
            if owner in ix.files:
                referenced.add(owner)
    queue = sorted(referenced, reverse=True)
    while queue:
        module = queue.pop()
        if module in pairs:
            continue
        original = ix.files[module]
        if lane(module) != {source}:
            # Aggregators importing multiple lanes and image-independent algebra
            # are shared modules, not an image-specific released walk.
            if len(lane(module)) == 1 and source not in lane(module):
                raise ValueError(f"{original.path}:1: referenced source module belongs to images {sorted(lane(module))}, not {source}")
            # One that needs the source image and not the target is no shared module:
            # kept as it is, the target's twin would import the source image.
            if source in lane(module) and target not in lane(module):
                raise ValueError(f"{original.path}:1: referenced source module depends on images {sorted(lane(module))}: "
                                 f"{source} and another, not {target}; neither the {source} lane's nor shared")
            pairs[module] = module
            continue
        pairs[module] = lane_counterpart(module)
        for _, required in original.requires:
            resolved = ix._full_module(required, module)
            if resolved:
                queue.append(resolved)

    # A module of no single image that has a target counterpart (A/AE2k.v's B/YE2k.v,
    # Reusable/YA0c.v's B/YA0c.v) is paired and checked like a lane module; one with
    # two counterparts, or a module of several images that has one, is refused: kept
    # as it is, the twin would keep the source image's text.
    changed = True
    while changed:
        changed = False
        for before, after in list(pairs.items()):
            if before != after:
                continue
            found = counterparts(before)
            if not found:
                continue
            if len(found) > 1:
                raise ValueError(f"{ix.files[before].path}: expected one corresponding {target} source; "
                                 f"found {len(found)}: " + ", ".join(found))
            if len(lane(before)) > 1:
                raise ValueError(f"{ix.files[before].path}: a module of images {sorted(lane(before))} has the "
                                 f"corresponding {target} source {found[0]}; refusing rather than keep it")
            pairs[before] = found[0]
            changed = True
            for dependency in requires(before):
                if dependency not in pairs:
                    pairs[dependency] = dependency

    replacements = {source_module: target_module, "Images." + source: "Images." + target}
    replacements.update(derived_image_names(unit, source, target))
    replacements.update(pairs)
    alias_re = re.compile(r"\b" + re.escape(source_module) + r"_[A-Za-z0-9_']+\b")
    for before, after in pairs.items():
        if before != after:
            target_text = ix.files[after].src
            for name in alias_re.findall(ix.files[before].src):
                replacement = target_module + name[len(source_module):]
                if re.search(r"\b" + re.escape(replacement) + r"\b", target_text):
                    replacements[name] = replacement
    # Directory imports are renamed only when the whole discovered directory map
    # has one target directory. Conflicting mappings are refused.
    directories = {}
    for a, b in pairs.items():
        if a == b:
            continue
        before, after = a.rsplit(".", 1)[0], b.rsplit(".", 1)[0]
        if before in directories and directories[before] != after:
            raise ValueError(f"{before}: corresponding sources require conflicting target directories")
        directories[before] = after
    replacements.update({a: b for a, b in directories.items() if a != unit.package})
    replacements[twin_namespace(unit, source)] = twin_namespace(unit, target)
    # A counterpart with another basename renames the short module name of
    # qualified references in code (AB13.t -> YB13.t); comments keep theirs.
    basenames = {}
    for before, after in pairs.items():
        basenames.setdefault(before.rsplit(".", 1)[1], set()).add(after.rsplit(".", 1)[1])
    short = {old: next(iter(new)) for old, new in basenames.items() if new != {old}}
    conflicting = sorted(old for old in short if len(basenames[old]) > 1)
    if conflicting:
        raise ValueError("corresponding sources give one short module name several counterparts: "
                         + ", ".join(f"{old} -> {sorted(basenames[old])}" for old in conflicting))
    replacements.update(short)
    # A one-line `Require Export` wrapper stands for the module it exports, on both
    # sides: the pair compares what the two export, and nothing when that is one
    # module. Its names stay that module's, so a qualified reference is not renamed.
    followed = {a: (exported(a), exported(b)) for a, b in pairs.items() if a != b}
    replacements.update({a: a for a, (x, y) in followed.items() if x == y == a})
    source_pairs = [(ix.files[x], ix.files[y]) for x, y in followed.values() if x != y]
    unused, declared = [], {}
    if renames:
        # A decimal is never an address by itself, and a lineage's own names (cgif's
        # src2segs for ubs2segs) are no image name: each such change is a reviewed
        # rename, checked to occur in the paired source/target code as sibling's are.
        # A unit's full file on a run over some twins names tokens these pairs do not
        # hold: those are listed as unused, never applied.
        source_text = "\n".join([vf.src for vf, _ in source_pairs] + [path.read_text(encoding="utf8") for path in files])
        declared, metadata = reviewed_renames(renames, source_text, "\n".join(vf.src for _, vf in source_pairs),
                                              unused=unused)
        if metadata.get("manual_patches"):
            raise ValueError(f"{renames}: image applies no manual patches; found " + ", ".join(metadata["manual_patches"]))
        replacements.update(declared)
    # Short module names and declared renames are renamed in code only: a comment
    # keeps its text ("136503 words" in a licence line is no address).
    code_only = set(short) | set(declared)
    rewrite = Rewriter(replacements, pairs, code_only=code_only)
    addresses, _, failures = checked_addresses(source_pairs, rewrite)
    if failures:
        first = failures[0]
        raise ValueError(f"{first['path']}:{first['line']}: {first['message']}")
    rendered, address_count, module_count, _ = render_files(files, source_dir, output, rewrite, addresses)
    kept = render_files(files, source_dir, output, rewrite.keeping(declared), addresses)[0] if declared else rendered
    # A twin made from one released file ("made from A/AB01.v for ...") gets the header
    # of what it now is (the rule of the fnmatch pilot's fixhdr.py); others keep theirs.
    # Its own line and the released header lines it copies word for word are true of
    # the target build, so they are not listed as unmapped comments.
    true_lines, headed, reviewed = {}, [], []
    for (out_path, text), (_, unrenamed), path in zip(rendered, kept, files):
        source_twin = path.read_text(encoding="utf8")
        owners = list(dict.fromkeys(unit.qualify(m[1].replace("/", ".")) for m in OWNER.finditer(source_twin)))
        if len(owners) == 1 and owners[0] in pairs:
            owner, counterpart = owners[0], pairs[owners[0]]
            line = (f"(* Modified by Theorem Labs, {date.today():%Y-%m}: made from "
                    f"{relative(counterpart)} for the {target} build, "
                    "by tools/budgetwit image from "
                    + "/".join(twin_parts(unit, source) + path.relative_to(source_dir).parts) + ". *)")
            counterpart_src = ix.files[counterpart].src if counterpart != owner else None
            headed_text = twin_header(text, source_twin, ix.files[owner].src, counterpart_src, line)
            if headed_text is not None:
                # twin_header moves whole lines, chosen by the source twin's and the released
                # files' headers: the twin without the renames gets the same header, line for line.
                unrenamed = twin_header(unrenamed, source_twin, ix.files[owner].src, counterpart_src, line)
                text = headed_text
                true_lines[out_path] = {line} | {copied for block in header_blocks(ix.files[counterpart].src)[0]
                                                 for copied in block}
        headed.append((out_path, text))
        reviewed += [(out_path, number, changes) for number, changes in reviewed_lines(text, unrenamed, declared)]
    rendered = headed
    write_files(rendered)
    source_files = {relative(a) for a, b in pairs.items() if a != b}
    comments = [(path, line, comment, reasons) for path, text in rendered
                for line, comment, reasons in unmapped_comments(text, source, target, addresses, source_files,
                                                                twin_parts(unit, source), true_lines.get(path, ()))]
    return (len(rendered), address_count, module_count, comments, [path.relative_to(source_dir) for path in left_out],
            [(row["from"], row["to"]) for row in unused], reviewed)
