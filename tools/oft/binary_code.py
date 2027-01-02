"""The tool check of a `live: code` trap check's binary evidence: that the check's code is in the binary of each build
without UBSan (plain and asan), as the build's line fact and its published stripped binary show.

projects/<project>/<harness>/lines/<build>.tsv, the line fact of a build without UBSan (`oft lines` writes it), is
text, each line ending in a newline, the last one too:

    # oss-fuzz-theorems/lines/1 sha256=<the sha256 of the stripped binary, which harness.yaml pins for the build>
    __asan_handle_no_return TAB <address>      line 2 of an asan fact, and no other line of any fact
    <address> TAB source/<file> TAB <line>     a row of one of the fuzz target's own files, whose DWARF checksum is
                                               the md5 of source/<file>; <line> may be 0
    <address> TAB - TAB -                      a row of any other file
    <address> TAB end                          the end of a sequence: the address after its last instruction

It holds each sequence of the build's line table (`llvm-dwarfdump --debug-line` of the unstripped binary) that has a
row of an own file: one or more rows, in the table's order, then its end.  Sequences come in the order of their first
address and do not overlap.  An address is 0x and lowercase hex digits with no leading zero, a line a decimal with
none.  parse reads this format and refuses any other text, naming the line.

The tool check (check_harness), for each live: code check and each build without UBSan the harness publishes, reads
the build's published stripped binary, which must be the one harness.yaml pins, and its line fact, whose header names
that pin.  It requires (structure) that the binary is ELF64, little-endian, RISC-V without compressed instructions
(read_elf); that every row lies in .text and the rows of a sequence never go back; that each sequence starts and
ends where one and the same frame record of the binary's .eh_frame starts and ends (frame_records); and that an asan
fact gives the address of __asan_handle_no_return and a plain one gives none.  It then requires (branch_found) a
conditional branch whose row in effect names the file of the check's where and a line of its range, and whose target
or fall-through reaches unimp or ebreak, directly or through jumps and calls of __asan_handle_no_return.  Every
input it cannot read is Refused, with a sentence, never another exception.  `python3 -m oft.binary_code` runs it on
one harness.

This module is part of the checker (keys.NOT_THE_CHECKER does not leave it out): a change to it checks every unit
again.  It imports the standard library and checker modules only, and never symbols.py or elf.py, which are not the
checker; `oft lines` (symbols.py), which writes the line fact, imports from it."""
import argparse
import collections
import hashlib
import os
import re
import struct
import sys

from . import facts, layout, yamlio

HEADER = "# oss-fuzz-theorems/lines/1 sha256=%s"
# the most bytes a line fact may hold: facts.MAX_BYTES, which facts.file_cap gives its path (no row of facts.CAPS
# names it); test_binary_code holds the two equal
CAP = 5 << 20
# the name of the row that gives an asan fact's address of __asan_handle_no_return, on its line 2
ASAN = "__asan_handle_no_return"
_HEADER = re.compile(r"# oss-fuzz-theorems/lines/1 sha256=([0-9a-f]{64})")
# an address of a 64-bit binary: 0x, then at most 16 lowercase hex digits with no leading zero
_ADDRESS = re.compile(r"0x(?:0|[1-9a-f][0-9a-f]{0,15})")
# the file of a row of an own file: source/ and a relative path, no part of which is empty, `.` or `..`, with no
# control character (a TAB ends the field)
_FILE = re.compile(r"source(?:/(?!\.\.?(?:/|$))[^/\x00-\x1f\x7f]+)+")
# a line of a source file, at most the ten digits of the line table's 32-bit register, with no leading zero
_LINE = re.compile(r"0|[1-9][0-9]{0,9}")


class Refused(Exception):
    """What the tool check refuses, in one sentence that names the line or the rule, which a caller prints as it is,
    with no traceback."""


class Row(collections.namedtuple("Row", "address file line")):
    """One row of a sequence: its address, and the file (source/<file>) and line it names when the file is one of the
    fuzz target's own, else None and None."""


class Sequence(collections.namedtuple("Sequence", "rows end")):
    """One sequence of the line table: rows, [Row] in the table's order, one at least, and end, the address after its
    last instruction."""


class Fact(collections.namedtuple("Fact", "sha256 asan sequences")):
    """A line fact as parse reads it: sha256, its header's, the sha256 of the stripped binary it is of; asan, the
    address of __asan_handle_no_return its line 2 gives, or None when it has no such row; sequences, [Sequence] in
    the order of their first address, none overlapping another."""


def _address(text, no):
    if not _ADDRESS.fullmatch(text):
        raise Refused("line %d: %.40r is no address: 0x, then at most 16 lowercase hex digits with no leading zero"
                      % (no, text))
    return int(text, 16)


def parse(text):
    """The Fact of the text of a line fact.  Refused, naming the line, for any other text: a header that is not
    HEADER's, a line that is no row, a last line with no newline, an address that is not lowercase hex after 0x with
    no leading zero, an __asan_handle_no_return row on any line but line 2, an end with no row of its sequence before
    it, rows with no end after them, and a sequence that starts below the start of the one before it or before its
    end.  Whether the fact has the __asan_handle_no_return row it must have (an asan fact) or none (a plain one) is
    the caller's to judge, since the text does not name its build."""
    if not text.endswith("\n"):
        raise Refused("line %d: it does not end with a newline" % (text.count("\n") + 1))
    lines = text[:-1].split("\n")
    header = _HEADER.fullmatch(lines[0])
    if not header:
        raise Refused("line 1: not %r" % (HEADER % "<sha256>"))
    asan, sequences, rows, first = None, [], [], None
    for no, line in enumerate(lines[1:], 2):
        fields = line.split("\t")
        if fields[0] == ASAN:
            if no != 2:
                raise Refused("line %d: the %s row is line 2 of an asan fact, and no other line" % (no, ASAN))
            if len(fields) != 2:
                raise Refused("line %d: not %s TAB <address>" % (no, ASAN))
            asan = _address(fields[1], no)
        elif len(fields) == 2 and fields[1] == "end":
            end = _address(fields[0], no)
            if not rows:
                raise Refused("line %d: an end with no row of its sequence before it" % no)
            sequences.append(Sequence(rows, end))
            rows = []
        elif len(fields) == 3:
            address = _address(fields[0], no)
            if fields[1:] == ["-", "-"]:
                row = Row(address, None, None)
            elif _FILE.fullmatch(fields[1]) and _LINE.fullmatch(fields[2]):
                row = Row(address, fields[1], int(fields[2]))
            else:
                raise Refused("line %d: neither source/<file> TAB <line>, the line a decimal with no leading zero, nor "
                              "- TAB -" % no)
            if not rows:
                first = no
                before = sequences[-1] if sequences else None
                if before is not None and address < before.rows[0].address:
                    raise Refused("line %d: a sequence that starts at %#x, below %#x where the sequence before it "
                                  "starts: sequences come in the order of their first address"
                                  % (no, address, before.rows[0].address))
                if before is not None and address < before.end:
                    raise Refused("line %d: a sequence that starts at %#x, before %#x where the sequence before it "
                                  "ends: sequences do not overlap" % (no, address, before.end))
            rows.append(row)
        else:
            raise Refused("line %d: not a row: a row is <address> TAB source/<file> TAB <line>, <address> TAB - TAB - "
                          "or <address> TAB end" % no)
    if rows:
        raise Refused("line %d: a sequence with no end after its rows" % first)
    return Fact(header.group(1), asan, sequences)


# ------------------------------------------------------------------------------------------- the stripped binary

EM_RISCV = 243
EF_RISCV_RVC = 0x1   # e_flags: the binary may hold compressed (16-bit) instructions
SHT_PROGBITS = 1


class Section(collections.namedtuple("Section", "address data")):
    """A section of the binary: its address and its bytes."""

    @property
    def end(self):
        return self.address + len(self.data)


def read_elf(data):
    """(.text, .eh_frame) of the binary's bytes, each a Section.  Refused unless the bytes are an ELF64 little-endian
    RISC-V file whose e_flags do not allow compressed instructions (EF_RISCV_RVC), so every instruction is a 32-bit
    word at a 4-aligned address, with one .text section, 4-aligned, and one .eh_frame section, both of PROGBITS and
    inside the file."""
    try:
        if data[:4] != b"\x7fELF":
            raise Refused("the binary is no ELF file")
        if data[4] != 2 or data[5] != 1:
            raise Refused("the binary is not ELF64 little-endian")
        machine, = struct.unpack_from("<H", data, 18)
        shoff, flags = struct.unpack_from("<QI", data, 40)
        shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 58)
        if machine != EM_RISCV:
            raise Refused("the binary is for machine %d, not RISC-V (%d)" % (machine, EM_RISCV))
        if flags & EF_RISCV_RVC:
            raise Refused("the binary's e_flags %#x allow compressed instructions (EF_RISCV_RVC), which this check "
                          "does not read" % flags)
        if shentsize != 64 or shstrndx >= shnum:
            raise Refused("the binary's section headers cannot be read")
        if shoff + 64 * shnum > len(data):
            raise Refused("the binary's section headers run past the end of the file")
        headers = [struct.unpack_from("<IIQQQQ", data, shoff + 64 * i) for i in range(shnum)]

        def contents(i):
            """The bytes of section i, which must lie inside the file."""
            _, _, _, _, offset, size = headers[i]
            if offset + size > len(data):
                raise Refused("section %d of the binary runs past the end of the file" % i)
            return bytes(data[offset:offset + size])
        strings = contents(shstrndx)
        found = {}
        for i, (name, kind, _, address, _, _) in enumerate(headers):
            section = strings[name:strings.index(b"\0", name)].decode("ascii")
            if section in (".text", ".eh_frame"):
                if section in found:
                    raise Refused("the binary has two %s sections" % section)
                if kind != SHT_PROGBITS:
                    raise Refused("the binary's %s section holds no bytes of the file" % section)
                found[section] = Section(address, contents(i))
    except (struct.error, IndexError, ValueError, UnicodeDecodeError, OverflowError) as e:
        raise Refused("the binary cannot be read as an ELF file (%s)" % e)
    for section in (".text", ".eh_frame"):
        if section not in found:
            raise Refused("the binary has no %s section" % section)
    if found[".text"].address % 4:
        raise Refused("the binary's .text starts at %#x, which is not 4-aligned" % found[".text"].address)
    return found[".text"], found[".eh_frame"]


# the pointer encodings (DW_EH_PE_*) a CIE's R may give: absptr, udata4, sdata4, udata8 and sdata8, each alone or
# pcrel; any other is refused
_FORMS = {0x00: "<Q", 0x03: "<I", 0x0b: "<i", 0x04: "<Q", 0x0c: "<q"}
PCREL = 0x10
FDE_ENCODINGS = frozenset(form | rel for form in _FORMS for rel in (0, PCREL))
# the bytes of a pointer that P (the personality routine) gives, by the low 4 bits of its encoding, which this
# check skips: pcrel (0x10) and indirect (0x80) change its value, not its size; aligned (0x50) pads it to an 8-byte
# boundary first, which the skip does not follow, so a P of that application (APPLICATION) is refused
_SIZES = {0x00: 8, 0x02: 2, 0x03: 4, 0x04: 8, 0x0a: 2, 0x0b: 4, 0x0c: 8}
APPLICATION = 0x70
ALIGNED = 0x50


def _uleb(data, p, end):
    value = shift = 0
    while True:
        if p >= end:
            raise Refused("a LEB128 number runs past its record")
        b = data[p]
        p += 1
        value |= (b & 0x7f) << shift
        shift += 7
        if not b & 0x80:
            return value, p


def _pointer(data, p, encoding, base, end):
    """(value, next offset) of the pointer of encoding at offset p of the section at address base."""
    form = _FORMS[encoding & 0x0f]
    size = struct.calcsize(form)
    if p + size > end:
        raise Refused("a pointer runs past its record")
    value, = struct.unpack_from(form, data, p)
    if encoding & PCREL:
        value += base + p
    return value & ((1 << 64) - 1), p + size


def _cie(data, p, end):
    """The encoding of the pointers of the FDEs of the CIE whose body (after its CIE id) starts at offset p."""
    version = data[p]
    if version not in (1, 3):
        raise Refused("a CIE of version %d, which this check does not read" % version)
    q = data.index(b"\0", p + 1, end)
    augmentation = data[p + 1:q].decode("ascii")
    if not augmentation.startswith("z") or not set(augmentation[1:]) <= set("RPL") \
            or len(set(augmentation[1:])) != len(augmentation) - 1:
        raise Refused("a CIE with augmentation %r, not z with R, P or L" % augmentation)
    _, q = _uleb(data, q + 1, end)                          # code alignment factor
    _, q = _uleb(data, q, end)                              # data alignment factor, read as unsigned: only skipped
    q = q + 1 if version == 1 else _uleb(data, q, end)[1]   # return address register
    length, q = _uleb(data, q, end)
    stop = q + length
    if stop > end:
        raise Refused("a CIE's augmentation data runs past its record")
    encoding = None
    for letter in augmentation[1:]:
        if q >= stop:
            raise Refused("a CIE's augmentation data is shorter than its augmentation %r" % augmentation)
        value = data[q]
        q += 1
        if letter == "R":
            if value not in FDE_ENCODINGS:
                raise Refused("a CIE whose R encoding is %#04x, which this check does not read (it reads 0x00, "
                              "0x03, 0x04, 0x0b and 0x0c, each alone or with pcrel 0x10)" % value)
            encoding = value
        elif letter == "P":
            if value & 0x0f not in _SIZES or value & APPLICATION == ALIGNED:
                raise Refused("a CIE whose P encoding is %#04x, whose pointer's size this check cannot tell" % value)
            q += _SIZES[value & 0x0f]
        # L gives the encoding of each FDE's LSDA pointer, which is in the FDE's own augmentation data
    if q > stop:
        raise Refused("a CIE's augmentation data is shorter than its augmentation %r" % augmentation)
    if encoding is None:
        raise Refused("a CIE with no R augmentation, so the encoding of its FDEs' addresses is not given")
    return encoding


def frame_records(data, base):
    """[(start, end)] of each FDE of the .eh_frame bytes data at address base, in their order.  Refused for a record
    of a 64-bit length, a record that runs past the section, a CIE this check does not read (_cie) and an FDE whose
    CIE pointer names no CIE of the section.  A record of length 0 ends the section."""
    entries, p = [], 0
    try:
        while p < len(data):
            if p + 4 > len(data):
                raise Refused("the record at offset %#x runs past the section" % p)
            length, = struct.unpack_from("<I", data, p)
            if length == 0:
                break
            if length == 0xffffffff:
                raise Refused("the record at offset %#x has a 64-bit length, which this check does not read" % p)
            end = p + 4 + length
            if end > len(data) or length < 4:
                raise Refused("the record at offset %#x runs past the section" % p)
            cie_id, = struct.unpack_from("<I", data, p + 4)
            entries.append((p, end, cie_id))
            p = end
        cies = {at: _cie(data, at + 8, end) for at, end, cie_id in entries if cie_id == 0}
        records = []
        for at, end, cie_id in entries:
            if cie_id == 0:
                continue
            cie = at + 4 - cie_id
            if cie not in cies:
                raise Refused("the FDE at offset %#x names no CIE (pointer %#x)" % (at, cie_id))
            start, q = _pointer(data, at + 8, cies[cie], base, end)
            size, _ = _pointer(data, q, cies[cie] & 0x0f, base, end)
            records.append((start, start + size))
    except Refused as e:
        raise Refused(".eh_frame: %s" % e)
    except (struct.error, LookupError, ValueError, UnicodeDecodeError) as e:
        raise Refused(".eh_frame cannot be read (%s)" % e)
    return records


def structure(fact, text, records, build):
    """Refused unless the fact fits the binary: every row and the __asan_handle_no_return row lie in .text, every end
    in (.text start, .text end], and no address of a sequence is below the one before it, its end included; each
    sequence starts at a 4-aligned address, and its first row and its end are the start and the end of one and the
    same frame record (records, frame_records); an asan fact has the __asan_handle_no_return row and a plain one has
    none.  That sequences come in order and do not overlap, parse has checked."""
    if build == "asan" and fact.asan is None:
        raise Refused("the asan line fact gives no address of %s (its line 2)" % ASAN)
    if build != "asan" and fact.asan is not None:
        raise Refused("the %s line fact gives an address of %s, which only an asan fact gives" % (build, ASAN))
    if fact.asan is not None and not text.address <= fact.asan < text.end:
        raise Refused("the %s row's address %#x is outside .text [%#x, %#x)" % (ASAN, fact.asan, text.address, text.end))
    starts = set(records)
    for s in fact.sequences:
        for r in s.rows:
            if not text.address <= r.address < text.end:
                raise Refused("a row at %#x is outside .text [%#x, %#x)" % (r.address, text.address, text.end))
        if not text.address < s.end <= text.end:
            raise Refused("the sequence that starts at %#x ends at %#x, outside .text (%#x, %#x]"
                          % (s.rows[0].address, s.end, text.address, text.end))
        for before, after in zip(s.rows, s.rows[1:] + [None]):
            at = after.address if after is not None else s.end
            if at < before.address:
                raise Refused("in the sequence that starts at %#x, %#x comes after %#x: its addresses go back"
                              % (s.rows[0].address, at, before.address))
        first = s.rows[0].address
        if first % 4:
            raise Refused("the sequence that starts at %#x does not start at a 4-aligned address" % first)
        if (first, s.end) not in starts:
            raise Refused("the sequence [%#x, %#x) is not one frame record of the binary's .eh_frame" % (first, s.end))


# ------------------------------------------------------------------------------------------------- the branch

UNIMP = 0xc0001073    # csrrw x0, cycle, x0
EBREAK = 0x00100073
STEPS = 8             # how many instructions a path to a trap may take
_BRANCHES = frozenset((0, 1, 4, 5, 6, 7))   # funct3 of beq, bne, blt, bge, bltu, bgeu


def sx(v, bits):
    """v, a bits-wide two's complement number, as a Python int."""
    return v - (1 << bits) if v & (1 << (bits - 1)) else v


def jal_imm(w):
    """The displacement of a jal (J-type)."""
    return sx((w >> 31 & 1) << 20 | (w >> 12 & 0xff) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 0x3ff) << 1, 21)


def b_imm(w):
    """The displacement of a conditional branch (B-type)."""
    return sx((w >> 31 & 1) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 0x3f) << 5 | (w >> 8 & 0xf) << 1, 13)


def _word(text, a):
    """The 32-bit word at the 4-aligned address a of .text, else None."""
    if a % 4 or not text.address <= a <= text.end - 4:
        return None
    return struct.unpack_from("<I", text.data, a - text.address)[0]


def reaches_trap(text, a, asan):
    """Whether the path from a reaches unimp or ebreak within STEPS instructions, through jal x0 (a jump) and jal ra
    to asan, the address of __asan_handle_no_return (None in a plain build), which returns to the next instruction.
    Nothing else is followed."""
    for _ in range(STEPS):
        w = _word(text, a)
        if w is None:
            return False
        if w in (UNIMP, EBREAK):
            return True
        if w & 0x7f != 0x6f:     # jal
            return False
        rd, target = w >> 7 & 0x1f, a + jal_imm(w)
        if rd == 0:
            a = target
        elif rd == 1 and asan is not None and target == asan:
            a += 4
        else:
            return False
    return False


def branch_found(fact, text, where_file, first, last):
    """The address of a conditional branch of a sequence of the fact whose row in effect names where_file and a line
    of first..last, and whose target or fall-through reaches a trap (reaches_trap); else None.  The row in effect at
    an address is the last row, of any file, at or below it in its sequence's table order, so a row of another file
    (an inlined header's) after the check's own row makes the code after it no code of the check.  A row of line 0
    names no line (LLVM gives it to code merged from several lines), so it is a row of no check, whatever its
    range."""
    for s in fact.sequences:
        rows, i = s.rows, 0
        start = rows[0].address
        for a in range(start + -start % 4, s.end, 4):
            while i + 1 < len(rows) and rows[i + 1].address <= a:
                i += 1
            row = rows[i]
            if row.file != where_file or row.line == 0 or not first <= row.line <= last:
                continue
            w = _word(text, a)
            if w is None or w & 0x7f != 0x63 or w >> 12 & 7 not in _BRANCHES:
                continue
            if reaches_trap(text, a + b_imm(w), fact.asan) or reaches_trap(text, a + 4, fact.asan):
                return a
    return None


# ------------------------------------------------------------------------------------------------ the harness

def _read(root, rel, cap, missing):
    """The bytes of the regular file rel under root, of at most cap bytes; Refused with the sentence missing when it
    does not exist, and naming it when it cannot be read whole (facts.read_bounded follows no symbolic link)."""
    path = os.path.join(root, rel)
    if not os.path.lexists(path):
        raise Refused(missing)
    try:
        return facts.read_bounded(path, cap)
    except (OSError, facts.BoundedFileError) as e:
        raise Refused("%s cannot be read: %s" % (rel, e))


def _decode(data):
    """The Fact of the bytes of a line fact; Refused, naming the line, for bytes that are not UTF-8 or a text that
    parse refuses."""
    try:
        return parse(data.decode("utf-8"))
    except UnicodeDecodeError as e:
        raise Refused("line %d: not UTF-8" % (data.count(b"\n", 0, e.start) + 1))


def load(path):
    """The Fact of the line fact at path, read whole (facts.read_bounded: facts.BoundedFileError for a symbolic link,
    a special file or a file over CAP, which it does not read); Refused, naming the line, as _decode refuses."""
    return _decode(facts.read_bounded(path, CAP))


def _build(root, project, harness, build, rec):
    """(.text, the Fact) of the build, after the reads and checks of the binary and its line fact."""
    rel = os.path.join("projects", project, "bin", harness, rec["file"])
    binary = _read(root, rel, rec["bytes"], "no binary %s: run ./oft fetch %s" % (rel, project))
    if hashlib.sha256(binary).hexdigest() != rec["sha256"]:
        raise Refused("%s is not the binary harness.yaml pins (builds.%s.sha256 %s)" % (rel, build, rec["sha256"]))
    fact_rel = layout.line_fact(project, harness, build)
    data = _read(root, fact_rel, CAP, "no line fact for build %s (%s): run oft lines for it" % (build, fact_rel))
    try:
        fact = _decode(data)
    except Refused as e:
        raise Refused("%s: %s" % (fact_rel, e))
    if fact.sha256 != rec["sha256"]:
        raise Refused("%s is of the binary with sha256 %s, but harness.yaml pins builds.%s.sha256 %s"
                      % (fact_rel, fact.sha256, build, rec["sha256"]))
    text, eh_frame = read_elf(binary)
    structure(fact, text, frame_records(eh_frame.data, eh_frame.address), build)
    return text, fact


# One verdict of the tool check (check_harness): the index of the live: code check in harness.yaml's checks, the build
# (None when the harness publishes no build without UBSan), whether the tool check accepts the check in that build,
# and the sentence that says why
Verdict = collections.namedtuple("Verdict", "check build accepted sentence")


def check_harness(root, hdir, data):
    """[Verdict]: the tool check of each live: code check of the harness at hdir (projects/<project>/<harness>, whose
    harness.yaml holds data) under root, for each build without UBSan it publishes (facts.builds_without_ubsan), in
    the order of the checks and then of the builds, or one verdict with build None for each check when it publishes
    none.  The checks are facts.live_code_checks: a check whose stops_with is not trap is rules.py's finding, and is
    left out.  A check whose where facts.where_range refuses (a where that is not <file>:<first>[-<last>], or a range
    that names no line, which rules.py reports too) is refused in every build with where_range's sentence.  A build
    whose binary or line fact fails a read or a check (_build) refuses every check for that build, with the sentence
    of the refusal."""
    project, harness = hdir.replace(os.sep, "/").split("/")[-2:]
    checks = facts.live_code_checks(data)
    if not checks:
        return []
    published = facts.builds_without_ubsan(data)
    if not published:
        return [Verdict(i, None, False, "%s/%s publishes no build without UBSan, so no binary shows its code"
                        % (project, harness)) for i, _ in checks]
    built = {}   # each build's (.text, the Fact), or the Refused of its reads and checks
    for b, rec in published:
        try:
            built[b] = _build(root, project, harness, b, rec)
        except Refused as e:
            built[b] = e
    out = []
    for i, c in checks:
        try:
            f, first, last = facts.where_range(c.get("where") or "")
        except ValueError as e:
            out += [Verdict(i, b, False, str(e)) for b, _ in published]
            continue
        for b, _ in published:
            if isinstance(built[b], Refused):
                out.append(Verdict(i, b, False, str(built[b])))
                continue
            text, fact = built[b]
            a = branch_found(fact, text, f, first, last)
            out.append(Verdict(i, b, a is not None,
                               "a branch at %#x reaches a trap" % a if a is not None else
                               "no conditional branch whose row names %s:%s reaches unimp or ebreak" % (
                                   f, first if first == last else "%d-%d" % (first, last))))
    return out


def verdict_line(data, v):
    """The line of the Verdict v of a check of the harness.yaml data: checks[<i>] <where> <build>: accepted, or:
    refused: <sentence>."""
    return "checks[%d] %s %s: %s" % (v.check, (data.get("checks") or [])[v.check].get("where"),
                                     v.build or "(no build without UBSan)",
                                     "accepted" if v.accepted else "refused: " + v.sentence)


def main(argv=None, out=sys.stdout):
    ap = argparse.ArgumentParser(prog="python3 -m oft.binary_code",
                                 description="The tool check of each live: code check of one harness: its branch to "
                                             "a trap in each published binary without UBSan.  Exit 1 when it refuses "
                                             "one.")
    ap.add_argument("--root", default=".", help="the root of the tree (default: .)")
    ap.add_argument("unit", metavar="PROJECT/HARNESS")
    a = ap.parse_args(argv)
    try:
        p, h = layout.split_unit(a.unit)
    except ValueError as e:
        ap.error(str(e))
    hdir = layout.statement_dir(p, h)
    yml = os.path.join(a.root, hdir, "harness.yaml")
    if not os.path.isfile(yml):
        ap.error("%s has no harness.yaml" % hdir)
    data = yamlio.load_file(yml) or {}
    verdicts = check_harness(a.root, hdir, data)
    for line in [verdict_line(data, v) for v in verdicts] or ["%s: no live: code check" % a.unit]:
        print(line, file=out)
    return 1 if any(not v.accepted for v in verdicts) else 0


if __name__ == "__main__":
    sys.exit(main())
