"""binary_code.py, the tool check of a live: code check's binary evidence: parse reads a build's line fact,
lines/<build>.tsv, and refuses any other text, naming the line; facts list the line facts of the builds without UBSan,
beside harness.yaml; the tool check reads a stripped binary and its line fact (Reference E of OSSV-537's plan), on
binaries these tests write."""
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

from oft import binary_code, facts, keys, layout
from oft.tests.helpers import tree

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
)
TEST_FOLDERS = ("fixtures/tree",)
TEST_NAMED = ("/tools/oft/binary_code.py",)

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(binary_code.__file__)))
SHA = "5bfde43310ed9ace655eed147acc43fc7553d2ed0e0058ccb7f569cc98f2dfb9"
SOURCE = "source/checksum_fuzzer.c"
# Two sequences of a line table, lines 2 to 7 of a plain fact: the first with a row of another file and a row of line 0
# in it, the second starting where the first ends.
ROWS = ["0x11270\t%s\t12" % SOURCE, "0x11280\t-\t-", "0x11290\t%s\t0" % SOURCE, "0x112a0\tend",
        "0x112a0\t%s\t17" % SOURCE, "0x11304\tend"]
SEQUENCES = [binary_code.Sequence([binary_code.Row(0x11270, SOURCE, 12), binary_code.Row(0x11280, None, None),
                                   binary_code.Row(0x11290, SOURCE, 0)], 0x112a0),
             binary_code.Sequence([binary_code.Row(0x112a0, SOURCE, 17)], 0x11304)]
# line 2 of an asan fact
ASAN_ROW = "__asan_handle_no_return\t0x11500"


def fact(*lines, sha=SHA):
    """The text of a line fact of the binary with sha256 sha, whose lines after the header are lines."""
    return "".join(line + "\n" for line in (binary_code.HEADER % sha,) + lines)


class Parse(unittest.TestCase):
    """binary_code.parse: the format of the line fact, and each text it refuses, naming the line."""

    def refused(self, text, no):
        """Assert that parse refuses text with a message that names line no; the message."""
        with self.assertRaises(binary_code.Refused) as e:
            binary_code.parse(text)
        msg = str(e.exception)
        self.assertTrue(msg.startswith("line %d: " % no), msg)
        return msg

    def test_a_plain_fact(self):
        self.assertEqual(binary_code.parse(fact(*ROWS)), binary_code.Fact(SHA, None, SEQUENCES))

    def test_an_asan_fact(self):
        """Its line 2 gives the address of __asan_handle_no_return."""
        self.assertEqual(binary_code.parse(fact(ASAN_ROW, *ROWS)), binary_code.Fact(SHA, 0x11500, SEQUENCES))

    def test_a_fact_with_no_sequence(self):
        """A line table may have no sequence with a row of an own file."""
        self.assertEqual(binary_code.parse(fact()), binary_code.Fact(SHA, None, []))
        self.assertEqual(binary_code.parse(fact(ASAN_ROW)), binary_code.Fact(SHA, 0x11500, []))

    def test_a_bad_header(self):
        for header in ("# oss-fuzz-theorems/lines/2 sha256=" + SHA, "# oss-fuzz-theorems/symbols/2 sha256=" + SHA,
                       binary_code.HEADER % SHA.upper(), binary_code.HEADER % SHA[1:],
                       binary_code.HEADER % SHA + " ", binary_code.HEADER % SHA + "\r",
                       "# oss-fuzz-theorems/lines/1", ROWS[0], ""):
            with self.subTest(header=header):
                self.refused("".join(line + "\n" for line in [header] + ROWS), 1)

    def test_a_line_that_is_no_row(self):
        """A malformed line of each kind: a row of an own file, a row of another file, an end and the
        __asan_handle_no_return row, and an empty line."""
        own = ["0x11280\t%s" % SOURCE, "0x11280\t%s\t" % SOURCE, "0x11280\t%s\t012" % SOURCE,
               "0x11280\t%s\t-1" % SOURCE, "0x11280\t%s\t12345678901" % SOURCE, "0x11280\t%s\t12\t-" % SOURCE,
               "0x11280\t%s\t12\r" % SOURCE, "0x11280 %s 12" % SOURCE, "0x11280\tchecksum_fuzzer.c\t12",
               "0x11280\t/source/checksum_fuzzer.c\t12", "0x11280\tsource/\t12", "0x11280\tsource\t12",
               "0x11280\tsource//checksum_fuzzer.c\t12", "0x11280\tsource/../checksum_fuzzer.c\t12",
               "0x11280\tsource/./checksum_fuzzer.c\t12", "0x11280\tsource/a/..\t12",
               "0x11280\tsource/checksum\x01fuzzer.c\t12"]
        other = ["0x11280\t-", "0x11280\t-\t5", "0x11280\t5\t-", "0x11280\t-\t-\t-", "0x11280\t-\t-\r"]
        end = ["0x112a0\tEnd", "0x112a0\tend\t-", "0x112a0\tend ", "0x112a0\tend\r", "end\t0x112a0", "0x112a0"]
        for line in own + other + end + [""]:
            with self.subTest(line=line):
                self.refused(fact(ROWS[0], line, *ROWS[1:]), 3)
        for line in ("__asan_handle_no_return", "__asan_handle_no_return\t0x11500\t-",
                     "__asan_handle_no_return 0x11500", "__asan_handle_no_return\t"):
            with self.subTest(line=line):
                self.refused(fact(line, *ROWS), 2)

    def test_no_newline_at_the_end(self):
        self.assertIn("newline", self.refused(fact(*ROWS)[:-1], 7))
        self.refused(binary_code.HEADER % SHA, 1)
        self.refused("", 1)

    def test_an_address_in_another_form(self):
        """An address is 0x and at most 16 lowercase hex digits with no leading zero, in a row, an end and the
        __asan_handle_no_return row."""
        for bad in ("0x1129A", "0X11290", "11290", "0x011290", "0x00", "0x", "-0x11290", "0x 11290",
                    "0x1" + "0" * 16, "0x11290 "):
            with self.subTest(address=bad):
                self.refused(fact(ROWS[0], "%s\t-\t-" % bad, *ROWS[2:]), 3)
                self.refused(fact(ROWS[0], "%s\t%s\t3" % (bad, SOURCE), *ROWS[2:]), 3)
                self.refused(fact(*ROWS[:3], "%s\tend" % bad), 5)
                self.refused(fact("__asan_handle_no_return\t%s" % bad, *ROWS), 2)
        self.assertEqual(binary_code.parse(fact("0x0\t-\t-", "0xffffffffffffffff\tend")),
                         binary_code.Fact(SHA, None, [binary_code.Sequence([binary_code.Row(0, None, None)],
                                                                           (1 << 64) - 1)]))

    def test_an_asan_row_anywhere_but_line_2(self):
        for text, no in ((fact(ROWS[0], ASAN_ROW, *ROWS[1:]), 3), (fact(*ROWS, ASAN_ROW), 8),
                         (fact(ASAN_ROW, ASAN_ROW, *ROWS), 3), (fact(*ROWS[:4], ASAN_ROW, *ROWS[4:]), 6)):
            with self.subTest(text=text):
                self.assertIn("__asan_handle_no_return", self.refused(text, no))

    def test_an_end_with_no_row_before_it(self):
        for text, no in ((fact("0x11270\tend"), 2), (fact(ASAN_ROW, "0x11270\tend", *ROWS), 3),
                         (fact(*ROWS[:4], "0x112a0\tend", *ROWS[4:]), 6)):
            with self.subTest(text=text):
                self.refused(text, no)

    def test_rows_after_the_last_end(self):
        """The line named is the first row of the sequence that has no end."""
        self.refused(fact(*ROWS, "0x11400\t-\t-", "0x11404\t%s\t3" % SOURCE), 8)
        self.refused(fact(ROWS[0]), 2)

    def test_sequences_out_of_the_order_of_their_first_address(self):
        msg = self.refused(fact(*ROWS[4:], *ROWS[:4]), 4)
        self.assertIn("order", msg)

    def test_overlapping_sequences(self):
        """A sequence that starts inside the one before it, or where it starts; one that starts where it ends does
        not overlap it (test_a_plain_fact)."""
        for start in (0x11290, 0x11274, 0x11270):
            with self.subTest(start=start):
                msg = self.refused(fact(*ROWS[:4], "%#x\t-\t-" % start, "0x112b0\tend"), 6)
                self.assertIn("overlap", msg)

    def test_the_cap_is_the_cap_of_the_path(self):
        """A line fact may hold at most facts.MAX_BYTES, the cap facts.file_cap gives its path (no row of facts.CAPS
        names it)."""
        self.assertEqual(binary_code.CAP, facts.MAX_BYTES)
        self.assertEqual(facts.file_cap(layout.line_fact("zlib", "checksum_fuzzer", "plain")), binary_code.CAP)

    def test_it_is_part_of_the_checker_and_imports_no_module_that_is_not(self):
        """A change to binary_code.py checks every unit again, and importing it opens no module of tools/oft that
        keys.NOT_THE_CHECKER leaves out (symbols.py, elf.py)."""
        self.assertFalse(keys.not_the_checker("tools/oft/binary_code.py"))
        done = subprocess.run([sys.executable, "-c", "import sys, oft.binary_code; print('\\n'.join(sorted("
                               "m.__file__ for n, m in sys.modules.items() if n.startswith('oft.'))))"],
                              capture_output=True, text=True,
                              env=dict(os.environ, PYTHONPATH=TOOLS + os.pathsep + os.environ.get("PYTHONPATH", "")))
        self.assertEqual((done.returncode, done.stderr), (0, ""))
        opened = [os.path.relpath(p, os.path.dirname(TOOLS)) for p in done.stdout.split()]
        self.assertIn("tools/oft/binary_code.py", opened)
        self.assertEqual([p for p in opened if keys.not_the_checker(p)], [])


class LineFacts(unittest.TestCase):
    """facts.Harness.line_facts: the line fact beside harness.yaml (layout.line_fact) of each build without UBSan that
    harness.yaml publishes (facts.builds_without_ubsan)."""

    def test_the_line_facts_of_the_builds_without_ubsan(self):
        with tree(render=False) as t:
            for build in ("plain", "ubsan", "asan", "asan-ubsan"):
                t.write(layout.line_fact("zlib", "checksum_fuzzer", build), fact(*ROWS))
            self.assertEqual(layout.line_fact("zlib", "checksum_fuzzer", "plain"),
                             "projects/zlib/checksum_fuzzer/lines/plain.tsv")
            h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
            builds = h.data["builds"]
            self.assertEqual(h.line_facts(),
                             [("plain", builds["plain"], "projects/zlib/checksum_fuzzer/lines/plain.tsv"),
                              ("asan", builds["asan"], "projects/zlib/checksum_fuzzer/lines/asan.tsv")])
            os.remove(t.path(layout.line_fact("zlib", "checksum_fuzzer", "plain")))
            self.assertEqual(h.line_facts(),
                             [("asan", builds["asan"], "projects/zlib/checksum_fuzzer/lines/asan.tsv")])

    def test_a_build_whose_deviation_says_ubsan_is_left_out(self):
        """A plain or asan build whose deviation.sanitizer holds undefined (undefined, or address+undefined) has
        UBSan: the recipe gives -fsanitize-trap=all only with -fsanitize=undefined, so UBSan's own checks branch to
        trap instructions in it too.  facts.builds_without_ubsan leaves it out, and so line_facts lists no fact of
        it, though one is there; a sanitizer of none or address leaves the build in."""
        with tree(render=False) as t:
            for build in ("plain", "asan"):
                t.write(layout.line_fact("zlib", "checksum_fuzzer", build), fact(*ROWS))
            h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
            for plain, asan, kept in (("none", "address", ["plain", "asan"]), ("undefined", "address", ["asan"]),
                                      ("none", "address+undefined", ["plain"]),
                                      ("undefined", "address+undefined", [])):
                with self.subTest(plain=plain, asan=asan):
                    h.data["deviation"] = {"sanitizer": {"plain": plain, "ubsan": "undefined", "asan": asan,
                                                         "asan-ubsan": "address+undefined"}}
                    self.assertEqual([b for b, _ in facts.builds_without_ubsan(h.data)], kept)
                    self.assertEqual([b for b, _, _ in h.line_facts()], kept)


class WhereRange(unittest.TestCase):
    """facts.where_range, the one parser of a check's or reject's where, which binary_code.check_harness, rules.py and
    lint read it with: (file, first, last), else ValueError, and NoLine for a range that names no line."""

    def test_a_line_and_a_range(self):
        self.assertEqual(facts.where_range("source/a.c:5"), ("source/a.c", 5, 5))
        self.assertEqual(facts.where_range("source/a.c:3-7"), ("source/a.c", 3, 7))
        self.assertEqual(facts.where_range("source/a.c:12-12"), ("source/a.c", 12, 12))
        # the file is the text before the last colon
        self.assertEqual(facts.where_range("source/a:b.c:2"), ("source/a:b.c", 2, 2))

    def test_a_range_that_starts_at_line_0_or_after_its_last_line_names_no_line(self):
        for where, rng in (("source/a.c:0", "0"), ("source/a.c:0-2", "0-2"), ("source/a.c:7-6", "7-6")):
            with self.subTest(where=where):
                with self.assertRaises(facts.NoLine) as e:
                    facts.where_range(where)
                self.assertIsInstance(e.exception, ValueError)
                self.assertEqual(e.exception.range, rng)
                self.assertEqual(str(e.exception), "the where %r names no line range: it starts at line 0 or after "
                                                   "its last line" % where)

    def test_a_where_of_another_form(self):
        # a where whose line number int() refuses (one of more than 4,300 digits, sys.get_int_max_str_digits()) is one
        # too, with where_range's own sentence, not int()'s, which rules.py would report as its finding
        long = "1" * 4301
        for where in ("source/a.c", "source/a.c:x", "source/a.c:1-", "source/a.c:-1", "source/a.c:1-2-3", ":5", 5,
                      None, "source/a.c:" + long, "source/a.c:1-" + long, "source/a.c:%s-1" % long):
            with self.subTest(where=where.replace(long, "<4,301 digits>") if isinstance(where, str) else where):
                with self.assertRaises(ValueError) as e:
                    facts.where_range(where)
                self.assertNotIsInstance(e.exception, facts.NoLine)
                self.assertEqual(str(e.exception), "the where %r names no line range" % (where,))


# ------------------------------------------------------------------------- a stripped binary, written here

TEXT = 0x10000          # where .text starts in the binaries these tests write
NOP = 0x00000013        # addi x0, x0, 0
RET = 0x00008067        # jalr x0, 0(ra)
WHERE = "source/f.c"    # the file of the check's where in these tests


def beq(offset, rs1=10, rs2=11, funct3=0):
    """beq rs1, rs2, offset (B-type, opcode 0x63, funct3 0), or the conditional branch of funct3 (1 bne, 4 blt, 5 bge,
    6 bltu, 7 bgeu)."""
    i = offset & 0x1fff
    return (i >> 12 & 1) << 31 | (i >> 5 & 0x3f) << 25 | rs2 << 20 | rs1 << 15 | funct3 << 12 | (i >> 1 & 0xf) << 8 \
        | (i >> 11 & 1) << 7 | 0x63


def jal(rd, offset):
    """jal rd, offset (J-type, opcode 0x6f): rd 0 is a jump, rd 1 (ra) a call."""
    i = offset & 0x1fffff
    return (i >> 20 & 1) << 31 | (i >> 1 & 0x3ff) << 21 | (i >> 11 & 1) << 20 | (i >> 12 & 0xff) << 12 | rd << 7 | 0x6f


def eh_frame(base, fdes, augmentation=b"zR", data=b"\x1b"):
    """The bytes of an .eh_frame at base: one CIE of augmentation with augmentation data data (by default "zR" with
    pcrel sdata4 pointers, 0x1b), then an FDE of each (start, size) of fdes in pcrel sdata4 fields, then the
    terminator (as test_symbols.py's eh_frame writes them)."""
    def entry(body):
        body += b"\0" * (-(len(body) + 4) % 4)   # DW_CFA_nop
        return struct.pack("<I", len(body)) + body
    out = entry(struct.pack("<IB", 0, 1) + augmentation + b"\0" + bytes([1, 0x78, 1, len(data)]) + data)
    for start, size in fdes:
        here = len(out)   # the CIE pointer, at here + 4, is the distance back to the CIE at 0
        out += entry(struct.pack("<Iii", here + 4, start - (base + here + 8), size) + b"\0")
    return out + struct.pack("<I", 0)


def elf(words, fdes, flags=0x4, frame=None):
    """The bytes of a riscv64 ELF64 file whose .text at TEXT holds the 32-bit words and whose .eh_frame (frame, by
    default eh_frame of fdes) follows it, with the e_flags flags (0x4: the double-float ABI, no compressed
    instructions), as test_deviation.write_elf writes one."""
    text = b"".join(struct.pack("<I", w) for w in words)
    at = TEXT + len(text) + (-len(text) % 8)
    frame = eh_frame(at, fdes) if frame is None else frame
    shstrtab = b"\0.text\0.eh_frame\0.shstrtab\0"
    offsets, end = [], 64
    for blob in (text, frame, shstrtab):
        offsets.append(end)
        end += len(blob)
    shoff = (end + 7) & ~7
    sections = [struct.pack("<IIQQQQIIQQ", 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
                struct.pack("<IIQQQQIIQQ", 1, 1, 0x6, TEXT, offsets[0], len(text), 0, 0, 4, 0),
                struct.pack("<IIQQQQIIQQ", 7, 1, 0x2, at, offsets[1], len(frame), 0, 0, 8, 0),
                struct.pack("<IIQQQQIIQQ", 17, 3, 0, 0, offsets[2], len(shstrtab), 0, 0, 1, 0)]
    header = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, binary_code.EM_RISCV, 1, TEXT, 0, shoff,
                         flags, 64, 0, 0, 64, len(sections), 3)
    return header + text + frame + shstrtab + b"\0" * (shoff - end) + b"".join(sections)


def line_fact(sha, sequences, asan=None, where=WHERE):
    """The text of a line fact of the binary with sha256 sha: sequences, [([(address, line or None)], end)], each row
    of the file where at that line or, with None, a row of another file."""
    lines = ["%s\t%#x" % (binary_code.ASAN, asan)] if asan is not None else []
    for rows, end in sequences:
        lines += ["%#x\t%s\t%d" % (a, where, n) if n is not None else "%#x\t-\t-" % a for a, n in rows]
        lines.append("%#x\tend" % end)
    return fact(*lines, sha=sha)


# a beq at TEXT whose target, TEXT + 8, is unimp: the check's branch to its trap, in one function of 16 bytes
TRAP = [beq(8), NOP, binary_code.UNIMP, RET]
ONE = [((TEXT, 5),), TEXT + 16]   # one sequence of the whole function, with a row of line 5 of WHERE


def judged(words, fdes, sequences, build="plain", asan=None, where=(WHERE, 5, 5), flags=0x4, frame=None):
    """The address branch_found gives for the binary and the line fact, after structure has accepted them."""
    data = elf(words, fdes, flags, frame)
    text, frame = binary_code.read_elf(data)
    found = binary_code.parse(line_fact(SHA, sequences, asan))
    binary_code.structure(found, text, binary_code.frame_records(frame.data, frame.address), build)
    return binary_code.branch_found(found, text, *where)


class ToolCheck(unittest.TestCase):
    """The tool check's parts on binaries and line facts made here (Reference E of OSSV-537's plan): structure ties
    each sequence to one frame record and .text, and branch_found needs a branch from the check's line to a trap."""

    def refused(self, *args, **kw):
        with self.assertRaises(binary_code.Refused) as e:
            judged(*args, **kw)
        return str(e.exception)

    def test_a_branch_to_unimp_from_the_check_s_line(self):
        """The control: a beq whose row names the check's line and whose target is unimp.  ebreak traps too, and so
        does a fall-through into a trap."""
        self.assertEqual(judged(TRAP, [(TEXT, 16)], [ONE]), TEXT)
        self.assertEqual(judged([beq(8), NOP, binary_code.EBREAK, RET], [(TEXT, 16)], [ONE]), TEXT)
        self.assertEqual(judged([beq(12), binary_code.UNIMP, NOP, RET], [(TEXT, 16)], [ONE]), TEXT)

    def test_no_branch_to_a_trap(self):
        """The same with the target an addi: code that never traps (as for if (0) CHECK(a)) is no evidence; nor is a
        branch of another line or file, nor a trap with no branch to it."""
        self.assertIsNone(judged([beq(8), NOP, NOP, RET], [(TEXT, 16)], [ONE]))
        self.assertIsNone(judged(TRAP, [(TEXT, 16)], [ONE], where=(WHERE, 6, 9)))
        self.assertIsNone(judged(TRAP, [(TEXT, 16)], [ONE], where=("source/g.c", 5, 5)))
        self.assertIsNone(judged([NOP, NOP, binary_code.UNIMP, RET], [(TEXT, 16)], [ONE]))

    def test_a_jump_to_the_trap_is_followed(self):
        """jal x0 (a jump) to a trap is followed, within STEPS instructions; jal ra to anything but
        __asan_handle_no_return is not, nor is a jump that never reaches a trap."""
        self.assertEqual(judged([beq(8), NOP, jal(0, 4), binary_code.UNIMP], [(TEXT, 16)], [ONE]), TEXT)
        self.assertIsNone(judged([beq(8), NOP, jal(1, 4), binary_code.UNIMP], [(TEXT, 16)], [ONE]))
        self.assertIsNone(judged([beq(8), NOP, jal(0, 0), RET], [(TEXT, 16)], [ONE]))

    def test_a_sequence_that_matches_no_frame_record(self):
        """The first row moved by 4: the sequence no longer starts where a frame record starts."""
        msg = self.refused(TRAP, [(TEXT, 16)], [[((TEXT + 4, 5),), TEXT + 16]])
        self.assertIn("is not one frame record", msg)

    def test_rows_going_back(self):
        msg = self.refused(TRAP, [(TEXT, 16)], [[((TEXT, 5), (TEXT + 8, None), (TEXT + 4, 5)), TEXT + 16]])
        self.assertIn("go back", msg)

    def test_a_row_outside_text(self):
        """A row below .text, in a sequence whose frame record and end fit: refused for that row alone; and an end
        past .text's end."""
        msg = self.refused(TRAP, [(TEXT - 16, 32)], [[((TEXT - 16, None), (TEXT, 5)), TEXT + 16]])
        self.assertIn("a row at %#x is outside .text" % (TEXT - 16), msg)
        msg = self.refused(TRAP, [(TEXT, 32)], [[((TEXT, 5),), TEXT + 32]])
        self.assertIn("outside .text", msg)

    def test_a_row_of_another_file_between_the_check_s_row_and_the_branch(self):
        """The row in effect at the branch is the last row of any file before it: an inlined header's row after the
        check's own row makes the branch no branch of the check."""
        words = [NOP, NOP, beq(8), NOP, binary_code.UNIMP, RET]
        self.assertEqual(judged(words, [(TEXT, 24)], [[((TEXT, 5),), TEXT + 24]]), TEXT + 8)
        self.assertIsNone(judged(words, [(TEXT, 24)], [[((TEXT, 5), (TEXT + 4, None)), TEXT + 24]]))

    def test_start_and_end_at_two_frame_records(self):
        msg = self.refused(TRAP, [(TEXT, 8), (TEXT + 8, 8)], [ONE])
        self.assertIn("is not one frame record", msg)

    def test_a_call_of_asan_handle_no_return_then_unimp(self):
        """In an asan build, jal ra to __asan_handle_no_return returns to the next instruction, which is followed; in
        a plain build (no such row) it is not, nor is a call of another address."""
        words = [beq(8), NOP, jal(1, 8), binary_code.UNIMP, RET]
        asan = [((TEXT, 5), (TEXT + 16, None)), TEXT + 20]
        self.assertEqual(judged(words, [(TEXT, 20)], [asan], "asan", asan=TEXT + 16), TEXT)
        self.assertIsNone(judged(words, [(TEXT, 20)], [asan]))
        self.assertIsNone(judged(words, [(TEXT, 20)], [asan], "asan", asan=TEXT + 12))

    def test_the_asan_row_goes_with_an_asan_fact_alone(self):
        self.assertIn("gives no address of __asan_handle_no_return", self.refused(TRAP, [(TEXT, 16)], [ONE], "asan"))
        self.assertIn("which only an asan fact gives", self.refused(TRAP, [(TEXT, 16)], [ONE], asan=TEXT + 12))
        self.assertIn("outside .text", self.refused(TRAP, [(TEXT, 16)], [ONE], "asan", asan=TEXT + 64))

    def test_the_rvc_flag(self):
        """A binary that may hold 16-bit instructions is not read: a word at a 4-aligned address may then be two."""
        self.assertIn("compressed instructions", self.refused(TRAP, [(TEXT, 16)], [ONE], flags=0x5))

    def test_an_encoding_the_reader_does_not_name(self):
        """R 0x9b (indirect, pcrel, sdata4) with the same sdata4 fields, and R 0x1a (pcrel, sdata2), are refused by
        name; P 0x9b, the usual encoding of a personality pointer, is skipped by its size beside R 0x1b, and so is L;
        an augmentation letter the reader does not know and a 64-bit length are refused."""
        base = TEXT + 16
        for r in (0x9b, 0x1a):
            with self.subTest(r=r):
                msg = self.refused(TRAP, [], [ONE], frame=eh_frame(base, [(TEXT, 16)], data=bytes([r])))
                self.assertIn("R encoding is %#04x" % r, msg)
        personality = bytes([0x9b]) + struct.pack("<i", 0x100) + bytes([0x1b])
        self.assertEqual(judged(TRAP, [], [ONE], frame=eh_frame(base, [(TEXT, 16)], b"zPR", personality)), TEXT)
        self.assertEqual(judged(TRAP, [], [ONE], frame=eh_frame(base, [(TEXT, 16)], b"zLR", b"\x1b\x1b")), TEXT)
        for augmentation, data in ((b"zRX", b"\x1b\0"), (b"zP", personality[:5]), (b"R", b"\x1b")):
            with self.subTest(augmentation=augmentation):
                self.refused(TRAP, [], [ONE], frame=eh_frame(base, [(TEXT, 16)], augmentation, data))
        wide = struct.pack("<IQ", 0xffffffff, 0) + eh_frame(base, [(TEXT, 16)])
        self.assertIn("64-bit length", self.refused(TRAP, [], [ONE], frame=wide))

    def test_malformed_input_is_refused_with_a_sentence(self):
        """A truncated ELF, an ELF whose section headers would start past any file (e_shoff 2^64 - 1), a truncated
        .eh_frame, an FDE that names no CIE and a line fact with a bad line each give Refused, never another
        exception."""
        data = elf(TRAP, [(TEXT, 16)])
        for cut in (3, 20, 63, len(data) - 70, len(data) - 30):   # the last cuts the fields of the last section header
            with self.subTest(cut=cut), self.assertRaises(binary_code.Refused):
                binary_code.read_elf(data[:cut])
        far = bytearray(64)
        far[:6] = b"\x7fELF\x02\x01"
        struct.pack_into("<H", far, 18, binary_code.EM_RISCV)
        struct.pack_into("<Q", far, 40, (1 << 64) - 1)        # e_shoff
        struct.pack_into("<HHH", far, 58, 64, 1, 0)           # e_shentsize, e_shnum, e_shstrndx
        with self.assertRaises(binary_code.Refused) as e:
            binary_code.read_elf(bytes(far))
        self.assertIn("section headers run past the end of the file", str(e.exception))
        frame = eh_frame(TEXT + 16, [(TEXT, 16)])
        for cut in (2, 6, 12, 30, len(frame) - 6):
            with self.subTest(frame=cut), self.assertRaises(binary_code.Refused):
                binary_code.frame_records(frame[:cut], TEXT + 16)
        fde = struct.unpack_from("<I", frame)[0] + 4     # the CIE is at offset 0, and the FDE follows it
        with self.assertRaises(binary_code.Refused) as e:
            binary_code.frame_records(frame[:fde + 4] + b"\x05\0\0\0" + frame[fde + 8:], TEXT + 16)
        self.assertEqual(str(e.exception), ".eh_frame: the FDE at offset %#x names no CIE (pointer 0x5)" % fde)
        with self.assertRaises(binary_code.Refused):
            binary_code.parse(line_fact(SHA, [ONE]).replace("\tend", "\tthe end"))

    def test_the_frame_records_in_their_order(self):
        frame = eh_frame(0x20000, [(TEXT, 16), (TEXT + 16, 8)])
        self.assertEqual(binary_code.frame_records(frame, 0x20000), [(TEXT, TEXT + 16), (TEXT + 16, TEXT + 24)])

    def test_a_udata4_pointer_is_unsigned(self):
        """An R of 0x03 gives each FDE's start as an absolute udata4: 0x80010000 is that address, not one read as a
        negative number."""
        def entry(body):
            body += b"\0" * (-(len(body) + 4) % 4)
            return struct.pack("<I", len(body)) + body
        frame = entry(struct.pack("<IB", 0, 1) + b"zR\0" + bytes([1, 0x78, 1, 1, 0x03]))
        frame += entry(struct.pack("<III", len(frame) + 4, 0x80010000, 16) + b"\0") + struct.pack("<I", 0)
        self.assertEqual(binary_code.frame_records(frame, 0x20000), [(0x80010000, 0x80010010)])

    def test_a_cie_of_another_version(self):
        """CIE versions 1 and 3 are read (3 gives its return address register as a LEB128, here one byte); any other
        version is refused."""
        frame = eh_frame(TEXT + 16, [(TEXT, 16)])
        for version, read in ((1, True), (3, True), (2, False), (4, False)):
            with self.subTest(version=version):
                changed = frame[:8] + bytes([version]) + frame[9:]
                if read:
                    self.assertEqual(judged(TRAP, [], [ONE], frame=changed), TEXT)
                else:
                    self.assertIn("a CIE of version %d" % version, self.refused(TRAP, [], [ONE], frame=changed))

    def test_a_personality_pointer_padded_to_its_alignment_is_refused(self):
        """P 0x50 (aligned) pads the pointer to an 8-byte boundary, which skipping it by its size does not follow."""
        personality = bytes([0x50]) + b"\0" * 8 + bytes([0x1b])
        msg = self.refused(TRAP, [], [ONE], frame=eh_frame(TEXT + 16, [(TEXT, 16)], b"zPR", personality))
        self.assertIn("P encoding is 0x50", msg)

    @staticmethod
    def changed_header(data, section, offset, fmt, value):
        """data with field offset (struct format fmt) of section header section set to value."""
        shoff, = struct.unpack_from("<Q", data, 40)
        out = bytearray(data)
        struct.pack_into(fmt, out, shoff + 64 * section + offset, value)
        return bytes(out)

    def test_the_sections_read_elf_refuses(self):
        """.text at an address that is not 4-aligned, a second .text or .eh_frame (section 2 named .text, then
        section 1 named .eh_frame), and a .text or .eh_frame with no bytes in the file (SHT_NOBITS) are refused."""
        data = elf(TRAP, [(TEXT, 16)])
        for name, changed, why in (
                ("unaligned", self.changed_header(data, 1, 16, "<Q", TEXT + 2), "which is not 4-aligned"),
                ("two .text", self.changed_header(data, 2, 0, "<I", 1), "two .text sections"),
                ("two .eh_frame", self.changed_header(data, 1, 0, "<I", 7), "two .eh_frame sections"),
                ("NOBITS .text", self.changed_header(data, 1, 4, "<I", 8), "the binary's .text section holds no bytes"),
                ("NOBITS .eh_frame", self.changed_header(data, 2, 4, "<I", 8),
                 "the binary's .eh_frame section holds no bytes")):
            with self.subTest(name=name):
                with self.assertRaises(binary_code.Refused) as e:
                    binary_code.read_elf(changed)
                self.assertIn(why, str(e.exception))
        self.assertEqual(binary_code.read_elf(data)[0].address, TEXT)   # the control

    def test_every_conditional_branch_kind(self):
        """bne, blt, bge, bltu and bgeu reach a trap as beq does; a word of opcode 0x63 with funct3 2 or 3 is no
        branch."""
        for funct3 in (0, 1, 4, 5, 6, 7):
            with self.subTest(funct3=funct3):
                self.assertEqual(judged([beq(8, funct3=funct3), NOP, binary_code.UNIMP, RET], [(TEXT, 16)], [ONE]),
                                 TEXT)
        for funct3 in (2, 3):
            with self.subTest(funct3=funct3):
                self.assertIsNone(judged([beq(8, funct3=funct3), NOP, binary_code.UNIMP, RET], [(TEXT, 16)], [ONE]))

    def test_a_row_past_the_range_s_last_line(self):
        """Range 3-4 with the branch's row at line 5: the line after the range's last is no line of it."""
        self.assertIsNone(judged(TRAP, [(TEXT, 16)], [ONE], where=(WHERE, 3, 4)))
        self.assertEqual(judged(TRAP, [(TEXT, 16)], [ONE], where=(WHERE, 3, 5)), TEXT)   # the control

    def test_a_row_of_line_0_is_a_row_of_no_check(self):
        """LLVM gives line 0 to code merged from several lines (another check's branch to the same trap among them):
        such a row names no line, whatever the range, a range that starts at 0 included."""
        zero = [((TEXT, 0),), TEXT + 16]
        for first in (0, 1):
            with self.subTest(first=first):
                self.assertIsNone(judged(TRAP, [(TEXT, 16)], [zero], where=(WHERE, first, 5)))

    def test_a_jump_instruction_other_than_jal_is_not_followed(self):
        """jalr x0, 4(x0) in the target's place: Reference D follows jal x0, and jal ra to __asan_handle_no_return,
        and nothing else, so the unimp after it is not reached (a jal of the same bits 31:12 would reach it)."""
        jalr = 0x00400067                                     # jalr x0, 4(x0)
        self.assertEqual(binary_code.jal_imm(jalr), 4)
        self.assertIsNone(judged([beq(8), NOP, jalr, binary_code.UNIMP, RET], [(TEXT, 20)], [[((TEXT, 5),), TEXT + 20]]))

    def test_the_sequence_starts_at_a_4_aligned_address(self):
        """A sequence and a frame record of the same start and end at an address 2 mod 4 are refused, naming the
        start: an instruction of a binary without compressed instructions is 4-aligned."""
        msg = self.refused(TRAP, [(TEXT + 2, 14)], [[((TEXT + 2, 5),), TEXT + 16]])
        self.assertIn("the sequence that starts at %#x does not start at a 4-aligned address" % (TEXT + 2), msg)

    def test_backward_and_far_displacements(self):
        """A backward beq and a backward jal x0 reach the unimp before them; a beq of at least 2048 bytes (imm[11]) and
        a jal of at least 4096 bytes (imm[19:12]) reach the unimp that far ahead."""
        one = lambda words: [[((TEXT, 5),), TEXT + 4 * len(words)]]   # noqa: E731
        for name, words in (
                ("beq -8", [NOP, binary_code.UNIMP, NOP, beq(-8), RET]),
                ("jal x0 -12", [NOP, binary_code.UNIMP, beq(8), NOP, jal(0, -12), RET]),
                ("beq 2056", [beq(2056)] + [NOP] * 513 + [binary_code.UNIMP, RET]),
                ("jal x0 4096", [beq(8), NOP, jal(0, 4096)] + [NOP] * 1023 + [binary_code.UNIMP, RET])):
            with self.subTest(name=name):
                self.assertIsNotNone(judged(words, [(TEXT, 4 * len(words))], one(words)))

    def test_a_path_of_at_most_eight_instructions(self):
        """A path of 7 jal x0 then unimp (8 instructions) reaches the trap; 8 jal x0 then unimp (9) does not."""
        for jumps, found in ((7, True), (8, False)):
            with self.subTest(jumps=jumps):
                words = [beq(8), NOP] + [jal(0, 4)] * jumps + [binary_code.UNIMP, RET]
                got = judged(words, [(TEXT, 4 * len(words))], [[((TEXT, 5),), TEXT + 4 * len(words)]])
                self.assertEqual(got is not None, found)

    def test_a_target_that_is_not_4_aligned(self):
        """beq 6 lands at TEXT + 6, whose 4 bytes read as unimp (the high half of one word and the low half of the
        next): no instruction stands there, so the branch reaches no trap."""
        words = [beq(6), 0x10730000, 0x0000c000, RET]
        data = b"".join(struct.pack("<I", w) for w in words)
        self.assertEqual(struct.unpack_from("<I", data, 6)[0], binary_code.UNIMP)
        self.assertIsNone(judged(words, [(TEXT, 16)], [ONE]))


# ------------------------------------------------------------------------------------------ check_harness

def write_unit(root, builds=("plain", "asan"), words=TRAP, sequences=(ONE,), live="code", facts_of=None):
    """A harness p/h under root, whose one check is stops_with: trap with live and where WHERE:5, and which publishes
    builds, each a binary at projects/p/bin/h/h.<build> of words with one frame record over them, pinned in the
    data, and the line fact of sequences (an asan one with __asan_handle_no_return at TEXT + 8) for each build of
    facts_of (by default the builds without UBSan).  Its harness.yaml, written as JSON, holds the data it returns."""
    data = {"builds": {}, "checks": [{"kind": "invariant", "stops_with": "trap", "live": live, "where": WHERE + ":5"}]}
    blob = elf(words, [(TEXT, 4 * len(words))])
    sha = hashlib.sha256(blob).hexdigest()
    os.makedirs(os.path.join(root, "projects/p/bin/h"), exist_ok=True)
    os.makedirs(os.path.join(root, "projects/p/h/lines"), exist_ok=True)
    for b in builds:
        with open(os.path.join(root, "projects/p/bin/h/h." + b), "wb") as f:
            f.write(blob)
        data["builds"][b] = {"file": "h." + b, "bytes": len(blob), "sha256": sha}
    for b in [b for b in builds if b in facts.WITHOUT_UBSAN] if facts_of is None else facts_of:
        with open(os.path.join(root, layout.line_fact("p", "h", b)), "w") as f:
            f.write(line_fact(sha, list(sequences), asan=TEXT + 8 if b == "asan" else None))
    with open(os.path.join(root, "projects/p/h/harness.yaml"), "w") as f:
        json.dump(data, f)
    return data


class CheckHarness(unittest.TestCase):
    """check_harness: one verdict for each live: code check and each build without UBSan the harness publishes, from
    the files under the root; and `python3 -m oft.binary_code`, which prints them."""

    def setUp(self):
        self.root = tempfile.mkdtemp(prefix="binary-code-")
        self.addCleanup(shutil.rmtree, self.root)

    def verdicts(self, data):
        return binary_code.check_harness(self.root, "projects/p/h", data)

    def test_accepted(self):
        self.assertEqual([v[:3] for v in self.verdicts(write_unit(self.root))], [(0, "plain", True), (0, "asan", True)])

    def test_each_verdict_is_a_verdict_and_has_its_line(self):
        """check_harness gives Verdict records, read by name, and verdict_line is the line of one of them."""
        data = write_unit(self.root, facts_of=("plain",))
        plain, asan = self.verdicts(data)
        self.assertEqual(plain, binary_code.Verdict(check=0, build="plain", accepted=True,
                                                    sentence="a branch at %#x reaches a trap" % TEXT))
        self.assertEqual((asan.check, asan.build, asan.accepted), (0, "asan", False))
        self.assertEqual(binary_code.verdict_line(data, asan),
                         "checks[0] %s:5 asan: refused: %s" % (WHERE, asan.sentence))

    def test_no_branch_to_a_trap_is_refused_naming_the_check_and_the_build(self):
        data = write_unit(self.root, words=[beq(8), NOP, NOP, RET])
        self.assertEqual([binary_code.verdict_line(data, v) for v in self.verdicts(data)],
                         ["checks[0] %s:5 %s: refused: no conditional branch whose row names %s:5 reaches unimp or "
                          "ebreak" % (WHERE, b, WHERE) for b in ("plain", "asan")])

    def test_a_missing_line_fact(self):
        data = write_unit(self.root, facts_of=("plain",))
        (_, plain, ok, _), (i, build, refused, msg) = self.verdicts(data)
        self.assertEqual((plain, ok, i, build, refused), ("plain", True, 0, "asan", False))
        self.assertIn("no line fact for build asan", msg)

    def test_a_binary_that_is_not_the_pin(self):
        data = write_unit(self.root)
        data["builds"]["plain"]["sha256"] = SHA
        v = self.verdicts(data)[0]
        self.assertEqual((v.build, v.accepted), ("plain", False))
        self.assertIn("is not the binary harness.yaml pins", v.sentence)

    def test_a_line_fact_of_another_binary(self):
        data = write_unit(self.root)
        path = os.path.join(self.root, layout.line_fact("p", "h", "plain"))
        with open(path) as f:
            text = f.read()
        with open(path, "w") as f:
            f.write(text.replace(data["builds"]["plain"]["sha256"], SHA))
        v = self.verdicts(data)[0]
        self.assertEqual((v.build, v.accepted), ("plain", False))
        self.assertIn("is of the binary with sha256 %s" % SHA, v.sentence)

    def test_no_build_without_ubsan(self):
        data = write_unit(self.root, builds=("ubsan", "asan-ubsan"))
        self.assertEqual(self.verdicts(data), [(0, None, False, "p/h publishes no build without UBSan, so no binary "
                                                                  "shows its code")])

    def test_a_build_whose_deviation_says_ubsan_has_no_verdict(self):
        """The tool check reads the builds of facts.builds_without_ubsan: a plain build whose deviation.sanitizer
        says undefined gets no verdict, though its binary and line fact would pass; with asan's address+undefined too,
        the harness publishes no build without UBSan."""
        data = write_unit(self.root)
        data["deviation"] = {"sanitizer": {"plain": "undefined", "asan": "address"}}
        self.assertEqual([v[:3] for v in self.verdicts(data)], [(0, "asan", True)])
        data["deviation"]["sanitizer"]["asan"] = "address+undefined"
        self.assertEqual(self.verdicts(data), [(0, None, False, "p/h publishes no build without UBSan, so no binary "
                                                                  "shows its code")])

    def test_only_live_code_trap_checks_are_judged(self):
        """facts.live_code_checks: a check is judged only when it is live: code and stops with a trap; a live: code
        check that stops otherwise is rules.py's finding, and has no verdict here."""
        for live in (True, "unknown"):
            with self.subTest(live=live):
                self.assertEqual(self.verdicts(write_unit(self.root, live=live)), [])
        data = write_unit(self.root)
        data["checks"][0]["stops_with"] = "assert"
        self.assertEqual(self.verdicts(data), [])

    def test_the_verdicts_come_by_check_then_by_build(self):
        """Two live: code checks: each one's plain and asan verdicts, in the order of the checks."""
        data = write_unit(self.root)
        data["checks"].append(dict(data["checks"][0], where=WHERE + ":5-6"))
        self.assertEqual([v[:3] for v in self.verdicts(data)],
                         [(0, "plain", True), (0, "asan", True), (1, "plain", True), (1, "asan", True)])

    def test_a_where_that_names_no_line(self):
        """A range that starts at line 0, or after its last line, names no line: each build refuses it."""
        for rng in ("0-5", "6-5"):
            with self.subTest(rng=rng):
                data = write_unit(self.root)
                data["checks"][0]["where"] = "%s:%s" % (WHERE, rng)
                verdicts = self.verdicts(data)
                self.assertEqual([(v.check, v.build, v.accepted) for v in verdicts],
                                 [(0, "plain", False), (0, "asan", False)])
                self.assertIn("starts at line 0 or after its last line", verdicts[0].sentence)

    def run_main(self, *args):
        return subprocess.run([sys.executable, "-m", "oft.binary_code", *args], capture_output=True, text=True,
                              env=dict(os.environ, PYTHONPATH=TOOLS + os.pathsep + os.environ.get("PYTHONPATH", "")))

    def test_the_command(self):
        """It prints a line per verdict and exits 0 when it accepts each, 1 when it refuses one, 2 on a usage
        error."""
        write_unit(self.root)
        done = self.run_main("--root", self.root, "p/h")
        self.assertEqual((done.returncode, done.stdout, done.stderr),
                         (0, "checks[0] %s:5 plain: accepted\nchecks[0] %s:5 asan: accepted\n" % (WHERE, WHERE), ""))
        os.remove(os.path.join(self.root, layout.line_fact("p", "h", "asan")))
        done = self.run_main("--root", self.root, "p/h")
        self.assertEqual(done.returncode, 1)
        self.assertIn("checks[0] %s:5 asan: refused: no line fact for build asan" % WHERE, done.stdout)
        for args in ((), ("--root", self.root, "p"), ("--root", self.root, "p/x")):
            with self.subTest(args=args):
                self.assertEqual(self.run_main(*args).returncode, 2)


if __name__ == "__main__":
    unittest.main()
