"""Checked relocations shared by image and sibling-harness witness ports.

Correspondence is textual, not a proof of equivalence. Every copied source file
must agree after namespace changes, profile consequences, reviewed renames and
hex-literal pairs. Other changes are diagnostics for a manual patch, never edits
silently carried into the witness.
"""
from dataclasses import asdict, dataclass
import difflib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from . import carriers
from .rocqparse import IDENT, Index, QID, TOKEN_AFTER, TOKEN_BEFORE, blank_text, token_re
from .units import ImageReferences

HEX = re.compile(TOKEN_BEFORE + r"0[xX][0-9A-Fa-f]+" + TOKEN_AFTER)
TOKEN = re.compile(r"(?:" + QID + r"|[0-9]+)\Z")
PROVENANCE = re.compile(r"made from\s+([^:\n]+\.v)\s*:")
SOURCE_FILE = re.compile(r"(?:" + IDENT + r"/)*" + IDENT + r"\.v")
REQUIRE = re.compile(r"(\bFrom\s+)(" + QID + r")(\s+Require(?:\s+(?:Import|Export))?\s+)([^.]*)(\.)")
DOTTED = re.compile(TOKEN_BEFORE + QID)
CHUNK = re.compile(r'(?:"(?:[^"]|"")*"|[^\s"])+')
NUMBER = re.compile(TOKEN_BEFORE + r"(?:0[xX][0-9A-Fa-f]+|[0-9]+)" + TOKEN_AFTER)


@dataclass
class Rewritten:
    text: str
    count: int
    lines: list[int]
    contexts: list[dict]


class Rewriter:
    def __init__(self, replacements, pairs, drop_context=None, code_only=()):
        self.replacements = dict(replacements)
        self.pairs = pairs
        self.drop_context = drop_context
        # Names replaced in code only, never in a comment or string (short module names).
        self.code_only = frozenset(code_only)
        self.pattern = re.compile(TOKEN_BEFORE + r"((?:" + "|".join(
            re.escape(n) for n in sorted(replacements, key=len, reverse=True)) + r"))" + TOKEN_AFTER) if replacements else None
        binder = IDENT + r"\s*:\s*(?:" + IDENT + r"\.)*"
        self.context = re.compile(r"\s*Context\s+(?:\{" + binder + re.escape(drop_context) + r"\}|\(" + binder
                                  + re.escape(drop_context) + r"\))\.\s*\Z") if drop_context else None

    def keeping(self, names):
        """This rewriter, every option the same, with each of NAMES (names it replaces) kept as it
        is. Image and sibling render their twins again with it to list what a reviewed rename
        changed: the same names match at the same places, so a line where the two renderings
        differ is one that a rename of NAMES changed."""
        return Rewriter({**self.replacements, **dict(zip(names, names))}, self.pairs, self.drop_context, self.code_only)

    def __call__(self, text, context):
        lines, kept, removed = [], [], []
        code_lines = blank_text(text).splitlines(keepends=True) if self.context else ()
        for number, line in enumerate(text.splitlines(keepends=True), 1):
            if self.context and self.context.fullmatch(line) and self.context.fullmatch(code_lines[number - 1]):
                removed.append({'line': number, 'text': line.rstrip('\r\n')})
            else:
                lines.append(number)
                kept.append(line)
        text = ''.join(kept)
        code = blank_text(text) if self.code_only else None
        count = 0

        def module(match, offset):
            nonlocal count
            if match[1] in self.code_only and code[offset + match.start(1)] == ' ':
                return match[1]
            replacement = self.replacements[match[1]]
            count += int(replacement != match[1])
            return replacement

        def replace(value, offset):
            return self.pattern.sub(lambda match: module(match, offset), value) if self.pattern else value

        out, cursor = [], 0
        for match in REQUIRE.finditer(text):
            out.append(replace(text[cursor:match.start()], cursor))
            prefix = match[2]
            words = match[4].split()
            if any(prefix + '.' + name in self.pairs for name in words):
                # Each module goes to its counterpart's directory, and one with none (a shared
                # module) stays where it was. A run of modules going to one directory is one
                # command, in the order they were imported: jsoncons/fuzz_json_cursor's plain
                # Pm10Exit.v imports Frame and Pm10StdioDefs in one command, and U/Pm10Exit_u.v
                # has `From lib Require Import ... Frame. From lib.U Require Import Pm10StdioDefs_u ...`.
                runs = []
                pieces = re.split(r'(\s+)', match[4])
                for word, space in zip(pieces[0::2], pieces[1::2] + ['']):
                    after = self.pairs.get(prefix + '.' + word)
                    here = after.rsplit('.', 1)[0] if after else (runs[-1][0] if runs and not word else prefix)
                    if not runs or runs[-1][0] != here:
                        runs.append((here, []))
                    runs[-1][1].append((word, space, after))
                names, offset = [], match.start(4)
                keyword = ' '.join(match[3].split())
                for n, (here, run) in enumerate(runs):
                    count += int(here != prefix)
                    names.append(match[1] + here + match[3] if n == 0 else f'From {here} {keyword} ')
                    for k, (word, space, after) in enumerate(run):
                        # A counterpart can have another basename (A/AB13 -> AU/YB13): name it as the pair does.
                        names.append(after.rsplit('.', 1)[1] if after else replace(word, offset))
                        count += int(bool(after) and after.rsplit('.', 1)[1] != word)
                        names.append('.' + space if k == len(run) - 1 and n < len(runs) - 1 else space)
                        offset += len(word) + len(space)
                out.append(''.join(names) + match[5])
            else:
                out.append(match[1] + replace(prefix, match.start(2)) + match[3] + replace(match[4], match.start(4)) + match[5])
            cursor = match.end()
        out.append(replace(text[cursor:], cursor))
        return Rewritten(''.join(out), count, lines, removed)


def provenance_modules(text, unit, strict=True):
    """Expand a made-from list in order, inheriting its explicit directory.

    Not strict, a made-from sentence that is not a file list (an image twin's
    "made from this unit's Reusable/YK15.v as ...") still gives the files it names."""
    found = {}
    for match in PROVENANCE.finditer(text):
        residue = SOURCE_FILE.sub('', match[1])
        if strict and re.sub(r"\band\b|[, \t]+", '', residue):
            raise ValueError(f'unrecognized released-source provenance list: {match[1]!r}')
        directory = Path()
        for name in SOURCE_FILE.findall(match[1]):
            path = Path(name)
            if len(path.parts) > 1:
                directory = path.parent
            else:
                path = directory / path
            found[unit.qualify(str(path.with_suffix('')).replace('/', '.'))] = None
    return tuple(found)


def referenced_modules(files, index, unit):
    # Every module name begins with the package, so a name occurs exactly when a
    # dotted name of the text has it as a run of components starting at the
    # package's first component; one scan per file, not one search per module.
    found = set()
    first = index.pkg.split('.', 1)[0]
    for path in files:
        text = path.read_text(encoding='utf8')
        for dotted in DOTTED.findall(text):
            parts = dotted.split('.')
            for start in (n for n, part in enumerate(parts) if part == first):
                found.update(name for end in range(start + 1, len(parts) + 1)
                             if (name := '.'.join(parts[start:end])) in index.files)
        # Provenance only adds released files to check here; a sibling's walk owners are read strictly.
        found.update(name for name in provenance_modules(text, unit, strict=False) if name in index.files)
        for match in REQUIRE.finditer(blank_text(text)):
            found.update(match[2] + '.' + short for short in match[4].split()
                         if match[2] + '.' + short in index.files)
    return found


def corresponding_module(original, source_root, target_root, candidates, label, names=None):
    """The one candidate named `names` (default: the original's basename), nearest by folder suffix."""
    relative = Path(original.path).relative_to(source_root)
    names = {relative.stem} if names is None else set(names)
    candidates = [(name, vf) for name, vf in candidates if Path(vf.path).stem in names]
    exact = [(name, vf) for name, vf in candidates if Path(vf.path).relative_to(target_root) == relative]
    if exact:
        candidates = exact

    def score(candidate):
        parts = Path(candidate[1].path).relative_to(target_root).parent.parts
        count = 0
        for a, b in zip(reversed(relative.parent.parts), reversed(parts)):
            if a != b:
                break
            count += 1
        return count

    if candidates:
        best = max(map(score, candidates))
        candidates = [candidate for candidate in candidates if score(candidate) == best]
    if len(candidates) != 1:
        raise ValueError(f'{original.path}: expected one corresponding {label} source; found {len(candidates)}: '
                         + ', '.join(name for name, _ in candidates))
    return candidates[0][0]


def _code_hex_sub(replace, text, code):
    return HEX.sub(lambda m: replace(m) if code[m.start():m.end()] == m[0] else m[0], text)


def code_chunks(text):
    """The code of `text` as (0-based line, chunk) in order: whitespace-separated
    runs, a string literal kept whole. Comments are not code, and neither is how
    much whitespace, or which line break, separates two chunks."""
    code = blank_text(text, strings=False)
    chunks, line, cursor = [], 0, 0
    for match in CHUNK.finditer(code):
        line += code.count('\n', cursor, match.start())
        cursor = match.start()
        chunks.append((line, match[0]))
    return chunks


def _numbers(chunk):
    """The number literals in a chunk's code (not in a string), with the chunk skeleton around them."""
    code = blank_text(chunk)
    found = [m for m in NUMBER.finditer(chunk) if code[m.start():m.end()] == m[0]]
    skeleton, cursor = [], 0
    for m in found:
        skeleton.append(chunk[cursor:m.start()])
        cursor = m.end()
    skeleton.append(chunk[cursor:])
    return [m[0] for m in found], skeleton


def _address_pairs(x, y):
    """(source, target) hex literal pairs of two code chunks that differ only in addresses, else None.
    A hex literal against a decimal of the same value is one number spelled two ways, not moved."""
    (xs, x_skeleton), (ys, y_skeleton) = _numbers(x), _numbers(y)
    if len(xs) != len(ys) or x_skeleton != y_skeleton:
        return None
    found = []
    for u, v in zip(xs, ys):
        u_hex, v_hex = u[:2] in ('0x', '0X'), v[:2] in ('0x', '0X')
        if u_hex and v_hex:
            found.append((u, v))
        elif u_hex != v_hex:
            if int(u, 16 if u_hex else 10) != int(v, 16 if v_hex else 10):
                return None
            if u_hex:
                found.append((u, u))
        elif u != v:
            return None
    return found


def checked_addresses(pairs, rewrite):
    """Account for all source differences in code; retain full hunks for every bad file."""
    addresses, evidence, failures = {}, {}, []
    for left, right in pairs:
        prepared = rewrite(left.src, left.path)
        a, b = prepared.text.splitlines(), right.src.splitlines()
        a_chunks, b_chunks = code_chunks(prepared.text), code_chunks(right.src)
        problem = None
        for (m, x), (n, y) in zip(a_chunks, b_chunks):
            line = prepared.lines[m]
            moved = _address_pairs(x, y)
            if moved is None:
                problem = problem or (line, f'difference is not address-only against {right.path}:{n + 1}\n'
                                            f'  source: {a[m]}\n  target: {b[n]}')
                if len(a_chunks) != len(b_chunks):
                    break  # past an insertion the chunks no longer correspond
                continue
            for before, after in moved:
                if before in addresses and addresses[before] != after:
                    problem = problem or (line, f'address {before} has inconsistent targets {addresses[before]} '
                                           f'({evidence[before]}) and {after}')
                else:
                    addresses[before] = after
                    evidence.setdefault(before, f'{left.path}:{line}')
        if not problem and len(a_chunks) != len(b_chunks):
            k = min(len(a_chunks), len(b_chunks))
            line = prepared.lines[a_chunks[k][0]] if k < len(a_chunks) else len(left.src.splitlines()) + 1
            problem = (line, f'code continues differently from {right.path} after {k} matching code tokens '
                             f'({len(a_chunks)} against {len(b_chunks)}); not address-only')
        if problem:
            diff = ''.join(difflib.unified_diff([s + '\n' for s in a], [s + '\n' for s in b],
                                                str(left.path) + ' (after declared/profile rewrites)', str(right.path)))
            failures.append({'path': str(left.path), 'line': problem[0], 'target': str(right.path),
                             'message': problem[1], 'diff': diff})
    return addresses, evidence, failures


def render_files(files, source_dir, output, rewrite, addresses):
    rendered, changes = [], []
    address_count = rename_count = 0
    for path in files:
        prepared = rewrite(path.read_text(encoding='utf8'), path)
        count = 0

        def address(match):
            nonlocal count
            value = match[0]
            if value in addresses and addresses[value] != value:
                count += 1
                return addresses[value]
            return value

        text = _code_hex_sub(address, prepared.text, blank_text(prepared.text))
        rendered.append((output / path.relative_to(source_dir), text))
        changes.append({'file': str(path.relative_to(source_dir)), 'addresses': count,
                        'renames': prepared.count, 'removed_contexts': prepared.contexts})
        address_count += count
        rename_count += prepared.count
    return rendered, address_count, rename_count, changes


def reviewed_lines(text, unrenamed, declared, strings=True):
    """(line, [(from, to)]) for each line of a rendered twin whose code a reviewed rename changed:
    each line whose code in TEXT differs from that in UNRENAMED, the twin rendered with every
    reviewed rename keeping its token (Rewriter.keeping), with each rename whose `from` the line's
    code holds in UNRENAMED and whose `to` it holds in TEXT. A comment is not code: a line where
    only a comment changed (sibling renames in comments too) is not listed. STRINGS is
    blank_text's. Sibling renames in strings, and in Rocq a string in code is code (an expected
    output line, say), so it passes False. Image renames in code only: a string keeps its `from`,
    and with the default it is not read as a place the rename changed."""
    if text == unrenamed:
        return []
    after_code = blank_text(text, strings=strings).splitlines()
    before_code = blank_text(unrenamed, strings=strings).splitlines()
    numbers = [number for number, (after, before) in enumerate(zip(after_code, before_code), 1) if after != before]
    if not numbers:
        return []
    token = {name: token_re(name) for pair in declared.items() for name in pair}
    return [(number, [(a, b) for a, b in declared.items()
                      if token[a].search(before_code[number - 1]) and token[b].search(after_code[number - 1])])
            for number in numbers]


def write_files(rendered):
    for path, text in rendered:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf8')


def profile_adaptations(source, target):
    if source.family != target.family:
        raise ValueError(f'incompatible carrier families: {source.family} -> {target.family}; needs a manual proof port')
    a, b = source.node_step, target.node_step
    renames, drop, reasons = {}, None, []
    if a and b and a.soundness_mode == 'MayFail' and b.soundness_mode == 'fixed':
        renames = {name: name.replace('grant_ok', 'budget_ok', 1)
                   for name in ('grant_ok', 'grant_ok_instr', 'grant_ok_no', 'grant_ok_exit')}
        if 'AllocMode' in source.index_arguments and 'AllocMode' not in target.index_arguments:
            drop = 'AllocMode'
        reasons.append({'reason': 'MayFail node grants become fixed-configuration budget obligations with transparency',
                        'source_node_step': asdict(a), 'target_node_step': asdict(b),
                        'renames': renames, 'drop_context': drop})
    elif a and b and a.soundness_mode != b.soundness_mode:
        raise ValueError(f'node-step transition {a.soundness_mode} -> {b.soundness_mode} needs a manual proof port')
    return renames, drop, reasons


def reviewed_renames(path, source_text, target_text, automatic=None, derived=None, unused=None):
    """The reviewed renames of PATH, each checked to occur in the source and the target code.

    A rename of a carrier-profile name (grant_ok..., budget_ok..., AllocMode) must be the one
    sibling's carrier profiles give (AUTOMATIC, DERIVED); image mode reads no carrier profile,
    passes neither, and such a rename is refused.
    With a list for `unused`, a rename that occurs on neither side (a full unit's file on a run
    over some twins) is appended to it and not declared; one that occurs on one side only is refused."""
    metadata = json.loads(Path(path).read_text(encoding='utf8'))
    if not isinstance(metadata, dict) or set(metadata) - {'renames', 'manual_patches'} or not isinstance(metadata.get('renames'), list):
        raise ValueError(f'{path}: expected an object with renames list and optional manual_patches list')
    declared, seen = {}, set()
    source_code, target_code = blank_text(source_text), blank_text(target_text)
    for row in metadata['renames']:
        if (not isinstance(row, dict) or set(row) != {'from', 'to', 'reason', 'reviewed_by'}
                or any(not isinstance(row.get(key), str) or not row[key].strip()
                       for key in ('from', 'to', 'reason', 'reviewed_by'))):
            raise ValueError(f'{path}: every rename needs exactly from, to, reason, reviewed_by (nonempty strings)')
        before, after = row['from'], row['to']
        if not TOKEN.fullmatch(before) or not TOKEN.fullmatch(after) or before == after:
            raise ValueError(f'{path}: rename is not a changed identifier/decimal token: {before!r} -> {after!r}')
        if before in seen:
            raise ValueError(f'{path}: duplicate rename for {before}')
        seen.add(before)
        short = before.rsplit('.', 1)[-1]
        if short.startswith(('grant_ok', 'budget_ok')) or short == 'AllocMode':
            if automatic is None:
                raise ValueError(f'{path}: {before} -> {after} renames a carrier-profile name; image mode reads '
                                 'no carrier profile and takes no carrier-profile rename')
            expected = automatic(before, path).text
            if short not in derived or after != expected:
                raise ValueError(f'{path}: {before} -> {after} disagrees with the carrier profiles (expected {expected})')
        else:
            old, new = token_re(before), token_re(after)
            in_source, in_target = bool(old.search(source_code)), bool(new.search(target_code))
            if unused is not None and not in_source and not in_target:
                unused.append(row)
                continue
            if not in_source or not in_target:
                raise ValueError(f'{path}: reviewed rename {before} -> {after} is not present in the corresponding source/target text')
        declared[before] = after
    patches = metadata.get('manual_patches', [])
    if not isinstance(patches, list) or any(not isinstance(p, str) or not p.strip() for p in patches):
        raise ValueError(f'{path}: manual_patches must be a list of nonempty patch names; they are recorded, never applied')
    return declared, metadata


def merge_twin(ours, base, theirs):
    """Return Git's diff3 candidate and exit status; never modify an input."""
    with TemporaryDirectory(prefix='budgetwit-merge-') as directory:
        root = Path(directory)
        paths = [root / name for name in ('witness.v', 'source.v', 'target.v')]
        for path, text in zip(paths, (ours, base, theirs)):
            path.write_text(text, encoding='utf8')
        result = subprocess.run(
            ['git', 'merge-file', '--diff3', '-p', '-L', 'witness', '-L', 'source release', '-L', 'target release',
             *(str(path) for path in paths)], cwd=root, encoding='utf8', capture_output=True, check=False)
    if not 0 <= result.returncode <= 127:
        raise ValueError(f'git merge-file failed ({result.returncode}): {result.stderr.strip()}')
    return result.stdout, result.returncode


def sibling(source_unit, target_unit, source, target, out_dir, renames, source_dir=None, selected=(), report_path=None,
            three_way=False):
    source, source_module = source_unit.image(source)
    target, target_module = target_unit.image(target)
    if source_unit.lib_dir.resolve() == target_unit.lib_dir.resolve():
        raise ValueError('sibling requires two different harness trees; use image for one harness')
    source_dir = Path(source_dir) if source_dir else source_unit.lib_dir / source_unit.twin_dir
    output = Path(out_dir)
    if output.resolve() == source_dir.resolve():
        raise ValueError('sibling output must differ from the source witness directory')
    files = sorted(source_dir.rglob('*.v'))
    if selected:
        requested = {name if name.endswith('.v') else name + '.v' for name in selected}
        found = {p.relative_to(source_dir).as_posix(): p for p in files}
        if requested - found.keys():
            raise ValueError(f'{source_dir}: selected witness files not found: {sorted(requested - found.keys())}')
        files = [found[name] for name in sorted(requested)]
    if not files:
        raise ValueError(f'{source_dir}: no already-written witness .v files')
    a = Index(source_unit.lib_dir, source_unit.package, twin_dir=source_unit.twin_dir)
    b = Index(target_unit.lib_dir, target_unit.package, twin_dir=target_unit.twin_dir)
    a_lanes, b_lanes = ImageReferences(source_unit, a), ImageReferences(target_unit, b)
    owners = {}
    for path in files:
        matches = provenance_modules(path.read_text(encoding='utf8'), source_unit)
        if not matches or not set(matches) <= a.files.keys():
            raise ValueError(f'{path}:1: expected existing released-source provenance; select walk twins with --files; tops are manual')
        owners[path] = matches
    references = referenced_modules(files, a, source_unit)
    pairs = {}
    for module in sorted(references):
        lanes = a_lanes.module_images[module]
        if lanes - {source}:
            raise ValueError(f'{a.files[module].path}:1: source imports images {sorted(lanes)}, not just {source}')
        candidates = [(name, vf) for name, vf in b.files.items()
                      if not b_lanes.module_images[name] - {target}]
        pairs[module] = corresponding_module(a.files[module], source_unit.lib_dir, target_unit.lib_dir,
                                             candidates, target_unit.name + '/' + target)
    source_profile, target_profile = carriers.detect(source_unit.lib_dir), carriers.detect(target_unit.lib_dir)
    derived, drop, profile_changes = profile_adaptations(source_profile, target_profile)
    replacements = {source_unit.package: target_unit.package, source_module: target_module,
                    'Images.' + source: 'Images.' + target}
    for unit, index, image_module, side in ((source_unit, a, source_module, 'source'),
                                           (target_unit, b, target_module, 'target')):
        roots = {required.rsplit('.images.', 1)[0] for vf in index.files.values() for _, required in vf.requires
                 if required.endswith('.images.' + image_module)}
        if len(roots) != 1:
            raise ValueError(f'{unit.name}: expected one {side} image namespace, found {sorted(roots)}')
        if side == 'source':
            source_root = next(iter(roots))
        else:
            replacements[source_root] = next(iter(roots))
    replacements.update(pairs)
    directories = {}
    for before, after in pairs.items():
        old, new = before.rsplit('.', 1)[0], after.rsplit('.', 1)[0]
        if old in directories and directories[old] != new:
            raise ValueError(f'{old}: corresponding sources require conflicting target directories')
        directories[old] = new
    replacements.update(directories)
    replacements.update(derived)
    automatic = Rewriter(replacements, pairs, drop_context=drop)
    checked_pairs = [(a.files[name], b.files[pairs[name]])
                     for name in sorted({name for modules in owners.values() for name in modules})]
    source_text = '\n'.join(vf.src for vf, _ in checked_pairs) + '\n' + '\n'.join(p.read_text(encoding='utf8') for p in files)
    target_text = '\n'.join(vf.src for _, vf in checked_pairs)
    declared, metadata = reviewed_renames(renames, source_text, target_text, automatic, derived)
    replacements.update(declared)
    rewrite = Rewriter(replacements, pairs, drop_context=drop)
    addresses, evidence, failures = checked_addresses(checked_pairs, rewrite)
    report_path = Path(report_path) if report_path else output / 'budgetwit-retarget.json'
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report = {'source_unit': source_unit.name, 'target_unit': target_unit.name, 'source_image': source,
              'target_image': target, 'source_dir': str(source_dir), 'output': str(output),
              'profile_changes': profile_changes, 'declared_renames': metadata['renames'],
              'walk_owners': {str(path.relative_to(source_dir)): list(modules) for path, modules in owners.items()},
              'manual_patches': metadata.get('manual_patches', []), 'module_pairs': pairs,
              'checked_sources': [{'source': x.path, 'target': y.path} for x, y in checked_pairs],
              'address_pairs': {old: {'target': new, 'source': evidence[old]} for old, new in addresses.items() if old != new},
              'unaccounted': failures, 'method': 'three-way' if three_way else 'tokens',
              'merge_candidates': [], 'written': False}
    if not failures:
        rendered, count, renamed, changes = render_files(files, source_dir, output, rewrite, addresses)
        canonical = {path.relative_to(output).as_posix(): text for path, text in rendered}
    if three_way:
        for path in files:
            relative = path.relative_to(source_dir)
            modules = owners[path]
            base = '\n'.join(rewrite(a.files[name].src, a.files[name].path).text for name in modules)
            theirs = '\n'.join(b.files[pairs[name]].src for name in modules)
            ours = rewrite(path.read_text(encoding='utf8'), path).text
            candidate, status = merge_twin(ours, base, theirs)
            destination = report_path.parent / 'merge' / relative.with_suffix('.merge')
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_text(candidate, encoding='utf8')
            entry = {'file': relative.as_posix(), 'candidate': str(destination), 'git_exit_code': status,
                     'source_owners': list(modules)}
            if not failures and not status and candidate != canonical[relative.as_posix()]:
                entry['unaccounted_changes'] = ''.join(difflib.unified_diff(
                    canonical[relative.as_posix()].splitlines(keepends=True), candidate.splitlines(keepends=True),
                    'declared-change result', 'three-way candidate'))
            report['merge_candidates'].append(entry)
    merge_conflicts = [entry for entry in report['merge_candidates']
                       if entry['git_exit_code'] or entry.get('unaccounted_changes')]
    if failures or merge_conflicts:
        for failure in failures:
            relative = Path(failure['path']).relative_to(source_unit.lib_dir)
            patch = report_path.parent / 'manual' / relative.with_suffix('.patch')
            patch.parent.mkdir(parents=True, exist_ok=True)
            patch.write_text(failure['diff'], encoding='utf8')
            failure['manual_patch_required'] = str(patch)
        report_path.write_text(json.dumps(report, indent=2, default=str) + '\n', encoding='utf8')
        if failures:
            first = failures[0]
            raise ValueError(f"{first['path']}:{first['line']}: {first['message']}\n"
                             f'{len(failures)} source files need manual patches; no witness files written; report {report_path}')
        raise ValueError(f"{merge_conflicts[0]['candidate']}: three-way result has conflicts or unaccounted changes; "
                         f'no witness files written; report {report_path}')
    # The lines are the written twin's (in three-way mode, the canonical result), and a string is
    # code: sibling renames in strings too.
    kept = render_files(files, source_dir, output, rewrite.keeping(declared), addresses)[0] if declared else rendered
    reviewed = [(path, number, found) for (path, text), (_, unrenamed) in zip(rendered, kept)
                for number, found in reviewed_lines(text, unrenamed, declared, strings=False)]
    write_files(rendered)
    report.update(written=True, files=changes, substituted_addresses=count, renames=renamed,
                  reviewed_rename_lines=[{'file': path.relative_to(output).as_posix(), 'line': number,
                                          'renames': [[a, b] for a, b in found]} for path, number, found in reviewed])
    report_path.write_text(json.dumps(report, indent=2, default=str) + '\n', encoding='utf8')
    return len(rendered), count, renamed, report_path, reviewed
