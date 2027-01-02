"""elf.py and symbols.py (oft symbols): a build's symbol fact is read from its unstripped twin, is of the binary
harness.yaml pins, lists every function and alias with the SHA-256 of its bytes, exact and with its address
immediates masked, and its source lines, and every data object with the SHA-256 of its bytes when it has any, and
reads back as it was written."""
import contextlib
import hashlib
import io
import os
import shutil
import struct
import tempfile
import unittest

from oft import __main__ as cli
from oft import binary_code, elf, facts, symbols
from oft.tests.helpers import HERE, PROGRAM, PROGRAM_FACT, PROGRAM_UNIT, program_binary, program_tree, tree

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/counterexample.yaml",
    "/tools/oft/schemas/harness.yaml",
    "/tools/oft/schemas/project.yaml",
    "/tools/oft/schemas/release.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
    "fixtures/program/NOTICE",
    "fixtures/program/harness.yaml",
    "fixtures/program/project.yaml",
    "fixtures/program/symbols/plain.tsv",
    "fixtures/program/toy.map",
    "fixtures/program/toy.stripped.hex.txt",
    "fixtures/program/toy.unstripped.hex.txt",
)
TEST_FOLDERS = (
    "/tools/oft/templates",
    "fixtures/elf",
    "fixtures/tree",
)
TEST_NAMED = (
    "/projects",
    "/tools/oft/elf.py",
    "/tools/oft/symbols.py",
    "data",
    "fixtures",
)

ELF = os.path.join(HERE, "fixtures", "elf")
UNSTRIPPED = os.path.join(ELF, "two.unstripped")
STRIPPED = os.path.join(ELF, "two.stripped")
LINES = os.path.join(ELF, "two.lines.txt")
# sha256sum two.stripped (fixtures/elf/README.md)
STRIPPED_SHA = "5bfde43310ed9ace655eed147acc43fc7553d2ed0e0058ccb7f569cc98f2dfb9"
UNIT = "zlib/checksum_fuzzer"
# the fixture tree's stand-in pin of that fuzz target's plain build (harness.yaml builds.plain.sha256)
PLAIN_PIN = "64e0aab9f6e65f69a654dcebbc0ee2553fcd665b258f6e6d6bebf3e7bc019543"
FACT = "projects/zlib/checksum_fuzzer/symbols/plain.tsv"


def words(*ws):
    return struct.pack("<%dI" % len(ws), *ws)


def lines_text():
    with open(LINES, encoding="utf-8") as f:
        return f.read()


def fixture(lines=None):
    """symbols.read of the fixture, pinned at its own sha256: {name: Sym}."""
    return {s.name: s for s in symbols.read(UNSTRIPPED, STRIPPED, lines_text() if lines is None else lines,
                                            STRIPPED_SHA)}


# the toy whole program (fixtures/program/README.md): its lld 18 map, the map of its sources linked again by lld 20, the
# sha256 of toy.stripped, which the unit's plain build pins, and its fact as the fixture holds it
TOY_MAP = os.path.join(PROGRAM, "toy.map")
TOY_SHA = "98c116a12f9a5cc7527b346c404d13d118b867b8a03e30bec27681392bc8bf36"
TOY_FACT = os.path.join(PROGRAM, "symbols", "plain.tsv")
# the object file of each function of the toy, (name, address): object, as readelf's FILE symbols and the map give it
# (fixtures/program/README.md)
TOY_OBJECTS = {("_start", 0x11160): "start.o", ("dup", 0x11174): "a.o", ("shared", 0x11194): "a.o",
               ("b_entry", 0x111a4): "b.o", ("dup", 0x111c4): "b.o", ("shared", 0x111e4): "b.o",
               ("c_entry", 0x11200): "libtoy.a(c.o)", ("shared", 0x11254): "libtoy.a(c.o)"}


def without(text, part):
    """text less each line that holds part."""
    return "".join(line for line in text.splitlines(True) if part not in line)


@contextlib.contextmanager
def toy_files():
    """(unstripped, stripped): the toy's two ELF files, decoded from their hex text into a new folder."""
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for name in ("toy.unstripped", "toy.stripped"):
            paths.append(os.path.join(d, name))
            with open(paths[-1], "wb") as f:
                f.write(program_binary(name))
        yield tuple(paths)


def toy(map_text=None, lines=None):
    """symbols.read of the toy, pinned at the sha256 of toy.stripped, with the map map_text and the line table lines
    (none by default: the toy has none)."""
    with toy_files() as (unstripped, stripped):
        return symbols.read(unstripped, stripped, lines, TOY_SHA, map_text)


def written(syms, sha256):
    """The text symbols.write writes of syms."""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "plain.tsv")
        symbols.write(path, syms, sha256)
        return facts.read(path)


def oft_symbols(root, unit, unstripped, stripped, *flags):
    """`oft symbols` of unit's plain build in the tree at root, with flags: (exit status, what it printed)."""
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        rc = cli.main(["--root", root, "symbols", "--unstripped", unstripped, "--stripped", stripped, "--harness", unit,
                       "--build", "plain"] + list(flags))
    return rc, out.getvalue()


class Symbols(unittest.TestCase):
    """The symbol fact of the fixture build: what it lists, what refuses it, and how its bytes are masked."""

    def test_every_function_and_alias_is_read(self):
        """f, g, h and _start are the functions of the symbol table; h is an alias of g, kept under its own name at
        g's address."""
        syms = fixture()
        self.assertEqual({n for n, s in syms.items() if s.kind == "func"}, {"f", "g", "h", "_start"})
        self.assertEqual(syms["g"].address, syms["h"].address)
        self.assertEqual((syms["f"].address, syms["f"].size, syms["g"].address, syms["g"].size),
                         (0x112a8, 108, 0x11314, 40))

    def test_each_data_object_is_read(self):
        """seed (0x5eed, in .data) and counter (zero, in .bss) are the data objects: exact is the SHA-256 of an
        object's bytes in the stripped binary, or - for one in a section with no file contents; neither has masked
        bytes or source lines."""
        syms, seed = fixture(), (0x5eed).to_bytes(4, "little")
        self.assertEqual({n for n, s in syms.items() if s.kind == "object"}, {"seed", "counter"})
        self.assertEqual(elf.Elf(STRIPPED).contents(0x1233c, 4), seed)
        self.assertIsNone(elf.Elf(STRIPPED).contents(0x12340, 4))
        self.assertEqual(syms["seed"],
                         symbols.Sym("seed", "object", 0x1233c, 4, hashlib.sha256(seed).hexdigest(), "-", "-", "-"))
        self.assertEqual(syms["counter"], symbols.Sym("counter", "object", 0x12340, 4, "-", "-", "-", "-"))
        self.assertRaisesRegex(ValueError, "no allocated section", elf.Elf(STRIPPED).contents, 0x20000, 4)

    def test_each_allocated_section_is_read(self):
        """Every allocated section of the stripped binary is a row of kind section (llvm-readelf -S two.stripped), so
        that data no symbol names, a GOT slot among it, is its section's address and an offset: exact is the SHA-256 of
        its bytes, or - for .bss, which has none in the file.  The twins are two links, and each hashes its own output
        into its build-id note, so the notes differ and the fact takes the stripped one's."""
        bare, seed = elf.Elf(STRIPPED), (0x5eed).to_bytes(4, "little")
        sections = {n: s for n, s in fixture().items() if s.kind == "section"}
        self.assertEqual({n: (s.address, s.size) for n, s in sections.items()},
                         {".note.gnu.build-id": (0x10200, 0x24), ".eh_frame_hdr": (0x10224, 0x1c),
                          ".eh_frame": (0x10240, 0x5c), ".text": (0x1129c, 0xa0), ".data": (0x1233c, 4),
                          ".bss": (0x12340, 4)})
        self.assertEqual(sections[".data"],
                         symbols.Sym(".data", "section", 0x1233c, 4, hashlib.sha256(seed).hexdigest(), "-", "-", "-"))
        self.assertEqual(sections[".bss"], symbols.Sym(".bss", "section", 0x12340, 4, "-", "-", "-", "-"))
        self.assertEqual(sections[".text"].exact, hashlib.sha256(bare.text).hexdigest())
        note = bare.data[0x200:0x224]
        self.assertNotEqual(elf.Elf(UNSTRIPPED).data[0x200:0x224], note)
        self.assertEqual(sections[".note.gnu.build-id"].exact, hashlib.sha256(note).hexdigest())

    def test_a_stripped_twin_with_other_bytes_is_refused(self):
        """A stripped file that is not the binary harness.yaml pins is refused, naming both SHA-256 values."""
        other = hashlib.sha256(b"another build").hexdigest()
        with self.assertRaises(ValueError) as e:
            symbols.read(UNSTRIPPED, STRIPPED, lines_text(), other)
        self.assertIn(STRIPPED_SHA, str(e.exception))
        self.assertIn(other, str(e.exception))

    def test_a_pair_whose_text_differs_is_refused(self):
        """The addresses come from the unstripped file and the bytes from the stripped one: two files whose .text
        differs are no twins, and are refused even when the stripped one is the pinned binary."""
        text = elf.Elf(STRIPPED)
        with tempfile.TemporaryDirectory() as d:
            changed = os.path.join(d, "two.stripped")
            shutil.copy(STRIPPED, changed)
            offset = text.data.index(text.text) + 8
            with open(changed, "r+b") as f:
                f.seek(offset)
                f.write(bytes([text.data[offset] ^ 0xFF]))
            with self.assertRaisesRegex(ValueError, r"\.text"):
                symbols.read(UNSTRIPPED, changed, lines_text(), elf.Elf(changed).sha256)

    def test_a_pair_whose_object_bytes_differ_is_refused(self):
        """An object's bytes come from the stripped file too: a pair whose .text agrees but whose seed differs is no
        twin either.  seed is at file offset 0x33c of two.stripped (llvm-readelf -S: .data at 0x1233c, offset
        0x33c)."""
        bare = elf.Elf(STRIPPED)
        self.assertEqual(bare.data[0x33c:0x340], bare.contents(0x1233c, 4))
        with tempfile.TemporaryDirectory() as d:
            changed = os.path.join(d, "two.stripped")
            shutil.copy(STRIPPED, changed)
            with open(changed, "r+b") as f:
                f.seek(0x33c)
                f.write(b"\x00")
            self.assertEqual(elf.Elf(changed).text, bare.text)
            with self.assertRaisesRegex(ValueError, "seed"):
                symbols.read(UNSTRIPPED, changed, lines_text(), elf.Elf(changed).sha256)

    def test_a_pair_whose_sections_differ_is_refused(self):
        """A section's bytes come from the stripped file too: a pair whose .text and objects agree but whose .eh_frame
        differs (file offset 0x240 of two.stripped, llvm-readelf -S) is no twin either."""
        bare = elf.Elf(STRIPPED)
        with tempfile.TemporaryDirectory() as d:
            changed = os.path.join(d, "two.stripped")
            shutil.copy(STRIPPED, changed)
            with open(changed, "r+b") as f:
                f.seek(0x240)
                f.write(bytes([bare.data[0x240] ^ 0xFF]))
            self.assertEqual(elf.Elf(changed).text, bare.text)
            with self.assertRaisesRegex(ValueError, r"\.eh_frame"):
                symbols.read(UNSTRIPPED, changed, lines_text(), elf.Elf(changed).sha256)

    def test_a_row_of_another_shape_for_its_kind_is_refused(self):
        """A function has two SHA-256s and targets, or - for all three and for its lines when its size is 0; an
        object has a size, its bytes' SHA-256 or -, no masked bytes, no targets and no lines; a section has its
        bytes' SHA-256 or -, and no masked bytes, no targets and no lines; and no row has another kind."""
        sha = "1f" * 32
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "plain.tsv")
            for row in ("f\tfunc\t0x112a8\t108\t-\t%s\t-\t-" % sha,
                        "f\tfunc\t0x112a8\t108\t%s\t%s\tsome\t-" % (sha, sha),
                        "seed\tobject\t0x1233c\t4\t%s\t%s\t-\t-" % (sha, sha),
                        "seed\tobject\t0x1233c\t4\t%s\t-\t%s\t-" % (sha, sha),
                        "seed\tobject\t0x1233c\t4\t%s\t-\t-\ttwo.c:6-6" % sha,
                        "seed\tdata\t0x1233c\t4\t-\t-\t-\t-",
                        "_start\tfunc\t0x1129c\t0\t%s\t%s\t-\t-" % (sha, sha),
                        "_start\tfunc\t0x1129c\t0\t-\t-\t?\t-", "_start\tfunc\t0x1129c\t0\t-\t-\t-\ttwo.c:1-1",
                        "seed\tobject\t0x1233c\t0\t-\t-\t-\t-",
                        ".got\tsection\t0x1d8e0\t152\t%s\t%s\t-\t-" % (sha, sha),
                        ".got\tsection\t0x1d8e0\t152\t-\t-\t-\ttwo.c:1-1"):
                with self.subTest(row=row):
                    with open(path, "w", encoding="utf-8") as f:
                        f.write("# oss-fuzz-theorems/symbols/2 sha256=%s\n%s\n" % (STRIPPED_SHA, row))
                    self.assertRaisesRegex(ValueError, "^line 2: ", symbols.load, path)

    def test_masking_zeroes_address_immediates_only(self):
        """auipc a0,0x12; jal ra,0x40; addi a1,a1,5: the auipc's and the jal's immediates (the jal leaves the
        function) are zeroed, and the 5 of addi, which takes no address, is kept."""
        masked = symbols.mask(words(0x00012517, 0x040000EF, 0x00558593), 0x10000)
        self.assertEqual(masked, words(0x00000517, 0x000000EF, 0x00558593))
        auipc, jal, addi = struct.unpack("<3I", masked)
        self.assertEqual((symbols.u_imm(auipc), symbols.jal_imm(jal), symbols.i_imm(addi)), (0, 0, 5))

    # auipc a1,0x45; ld a1,lo(a1); ld t1,0(a1); mv a1,zero; jr t1: a tail call to a function whose address a global
    # holds (__asan_set_shadow_00 of the asan runtime, which tail-calls internal_memset)
    def tail_call(self, lo, before=()):
        return words(*before + (0x00045597, 0x0005B583 | lo << 20, 0x0005B303, 0x00000593, 0x00030067))

    def test_a_function_whose_label_the_program_takes_keeps_its_jump_conservative(self):
        """tail_call when the program may take the address of one of its instructions but the entry, so that the jump
        through t1 may be a computed goto: the build stores 0x10008 as data; or auipc a2,0; addi a2,a2,12 before it
        forms 0x1000c; or auipc a2,0; addi a2,a2,0x7ec forms 0x107ec, whose 32-bit word -0x7e0 leads to 0x1000c (a
        relative jump table).  The jump may go to every instruction, so the 0x50 is kept.  A word at 0x107ec that leads
        outside the function (0x100000) takes no label, and the 0x50 is masked."""
        table = {0x107EC: struct.pack("<i", -0x7E0)}
        relative = symbols.NO_IMAGE._replace(stored=(), data=lambda address, size: table.get(address))
        outside = symbols.NO_IMAGE._replace(stored=(), data=lambda address, size: struct.pack("<i", 0x100000))
        for code, image, low in ((self.tail_call(0x50), symbols.NO_IMAGE._replace(stored=(0x10008,)), 0x0505B583),
                                 (self.tail_call(0x50, (0x00000617, 0x00C60613)), symbols.NO_IMAGE._replace(stored=()),
                                  0x0505B583),
                                 (self.tail_call(0x50, (0x00000617, 0x7EC60613)), relative, 0x0505B583),
                                 (self.tail_call(0x50, (0x00000617, 0x7EC60613)), outside, 0x0005B583)):
            with self.subTest(code=code.hex(), stored=image.stored):
                got = struct.unpack("<%dI" % (len(code) // 4), symbols.mask(code, 0x10000, image))
                self.assertEqual(got[-4], low)

    @staticmethod
    def eh_frame(base, fdes):
        """The bytes of an .eh_frame at base with a CIE of augmentation "zLR" (an LSDA, pointers pcrel sdata4), a CIE
        of "zR", and an FDE of each (code start, size, with an LSDA) of fdes, then a terminator."""
        def entry(body):
            body += b"\0" * (-(len(body) + 4) % 4)   # DW_CFA_nop
            return struct.pack("<I", len(body)) + body
        data = entry(struct.pack("<IB", 0, 1) + b"zLR\0" + bytes([1, 0x78, 1, 2, 0x1B, 0x1B]))
        plain = len(data)   # the offset of the "zR" CIE; the "zLR" one is at 0
        data += entry(struct.pack("<IB", 0, 1) + b"zR\0" + bytes([1, 0x78, 1, 1, 0x1B]))
        for start, size, lsda in fdes:
            here = len(data)   # the CIE pointer, at here + 4, is the distance back to its CIE
            body = struct.pack("<Iii", here + 4 - (0 if lsda else plain), start - (base + here + 8), size)
            data += entry(body + (bytes([4]) + struct.pack("<i", 0x100) if lsda else bytes([0])))
        return data + struct.pack("<I", 0)

    # ld s0,0(a1); bnez a3,+40; then LLVM's jump table code: li a5,1; bltu a5,a0,+44; slli a0,a0,2; auipc a2,0;
    # addi a2,a2,0x7ec; add a0,a0,a2; lw a0,0(a0); add a0,a0,a2; jr a0; then the bnez's target auipc s0,0x19 and
    # ld a4,16(s0) at 0x30; ret at 0x34 and 0x38.  The table is at 0x10014 + 0x7ec = 0x10800, two entries.
    TABLE_CODE = (0x0005B403, 0x02069463, 0x00100793, 0x02A7E663, 0x00251513, 0x00000617, 0x7EC60613, 0x00C50533,
                  0x00052503, 0x00C50533, 0x00050067, 0x00019417, 0x01043703, 0x00008067, 0x00008067)

    def table_mask(self, entries):
        """symbols.mask of TABLE_CODE at 0x10000 with the table's entries (offsets from 0x10800) in bytes the program
        cannot write, or, for None, in bytes it can (Elf.constant gives None)."""
        table = {} if entries is None else {0x10800 + 4 * k: struct.pack("<i", e) for k, e in enumerate(entries)}
        return symbols.mask(words(*self.TABLE_CODE), 0x10000,
                            symbols.NO_IMAGE._replace(constant=lambda address, size: table.get(address)))

    def test_a_proven_jump_table_goes_only_to_its_entries(self):
        """TABLE_CODE with both entries leading to the ret at 0x34 (0x10834 - 0x10800 = -0x7cc), or one to an address
        outside the function: the jump goes to no other instruction, so ld a4,16(s0), which only the path through
        auipc s0 reaches, is masked."""
        want = words(0x0005B403, 0x02069463, 0x00100793, 0x02A7E663, 0x00251513, 0x00000617, 0x00060613, 0x00C50533,
                     0x00052503, 0x00C50533, 0x00050067, 0x00000417, 0x00043703, 0x00008067, 0x00008067)
        for entries in ((-0x7CC, -0x7CC), (-0x7CC, 0x1000)):
            with self.subTest(entries=entries):
                self.assertEqual(self.table_mask(entries), want)

    def test_the_fact_round_trips(self):
        """load(write(...)) gives back the stripped binary's sha256 and every row as read."""
        syms = symbols.read(UNSTRIPPED, STRIPPED, lines_text(), STRIPPED_SHA)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "symbols", "plain.tsv")
            symbols.write(path, syms, STRIPPED_SHA)
            with open(path, encoding="utf-8") as f:
                self.assertEqual(f.readline(), "# oss-fuzz-theorems/symbols/2 sha256=%s\n" % STRIPPED_SHA)
            self.assertEqual(symbols.load(path), (STRIPPED_SHA, syms))

    def test_revisions_1_2_and_4_all_read(self):
        """parse reads revision 1 (no targets column), revision 2 (eight columns) and revision 4 (a ninth, the object
        file); a row of revision 1 or 2 has no object (None).  Revision 3 is a number another change took, which this
        tool does not read; a row of one revision's columns under another's header, an object on a section and an
        empty object are refused, each naming its line."""
        two = symbols.read(UNSTRIPPED, STRIPPED, lines_text(), STRIPPED_SHA)
        rev1 = "".join(["# oss-fuzz-theorems/symbols/1 sha256=%s\n" % STRIPPED_SHA] + [
            "\t".join((s.name, s.kind, "0x%x" % s.address, str(s.size), s.exact, s.masked, s.lines)) + "\n"
            for s in two])
        rev2, rev4 = written(two, STRIPPED_SHA), facts.read(TOY_FACT)
        self.assertTrue(rev2.startswith("# oss-fuzz-theorems/symbols/2 sha256="), rev2)
        self.assertTrue(rev4.startswith("# oss-fuzz-theorems/symbols/4 sha256="), rev4)
        sha1, old = symbols.parse(rev1)
        self.assertEqual((sha1, {s.object for s in old}), (STRIPPED_SHA, {None}))
        self.assertEqual(symbols.parse(rev2), (STRIPPED_SHA, two))
        self.assertEqual({s.object for s in two}, {None})
        sha4, toy_rows = symbols.parse(rev4)
        self.assertEqual((sha4, {(s.name, s.address): s.object for s in toy_rows if s.kind == "func"}),
                         (TOY_SHA, TOY_OBJECTS))
        self.assertEqual([(s.name, s.object) for s in toy_rows if s.kind != "func"], [(".text", "-")])
        text_row = next(line for line in rev4.splitlines(True) if line.startswith(".text\t"))
        for case, text, error in (
                ("revision 3", rev4.replace("/symbols/4 ", "/symbols/3 ", 1), "line 1: not "),
                ("eight columns under revision 4", rev2.replace("/symbols/2 ", "/symbols/4 ", 1),
                 "line 2: 8 fields, not 9"),
                ("nine columns under revision 2", rev4.replace("/symbols/4 ", "/symbols/2 ", 1),
                 "line 2: 9 fields, not 8"),
                ("an object on a section", rev4.replace(text_row, text_row[:-2] + "a.o\n"), "line 2: the section "),
                ("an empty object", rev4.replace("\ta.o\n", "\t\n", 1), "line 4: the object '' ")):
            with self.subTest(case=case):
                self.assertRaisesRegex(ValueError, "^" + error, symbols.parse, text)

    def test_a_function_in_no_input_section_is_refused_and_named(self):
        """With b.o's input section of dup taken out of the map, no input section holds 0x111c4 (b_entry's ends there,
        and the next starts at 0x111e4): symbols.read and `oft symbols` refuse the map and name the function, and
        `oft symbols` writes no fact."""
        cut = without(facts.read(TOY_MAP), "b.o:(.text.dup)")
        with self.assertRaises(ValueError) as e:
            toy(cut)
        self.assertIn("dup at 0x111c4", str(e.exception))
        with tree() as t, toy_files() as (unstripped, stripped), tempfile.TemporaryDirectory() as d:
            program_tree(t)
            before = t.read(PROGRAM_FACT)
            path = os.path.join(d, "toy.map")
            with open(path, "w", encoding="utf-8") as f:
                f.write(cut)
            rc, said = oft_symbols(t.root, PROGRAM_UNIT, unstripped, stripped, "--map", path)
            self.assertEqual(rc, 1, said)
            self.assertTrue(said.startswith("FAIL oft symbols: "), said)
            self.assertIn("dup at 0x111c4", said)
            self.assertEqual(t.read(PROGRAM_FACT), before)

    def test_two_functions_of_one_name_whose_object_files_have_one_name_are_refused_with_their_paths(self):
        """The fact keeps an object's base name, so b.o linked from another folder under the name a.o (other/a.o)
        would give the two dup and two of the shared one object each, which nothing could tell apart: read refuses
        the map and names each such function with the path the map gives its file."""
        with self.assertRaises(ValueError) as e:
            toy(facts.read(TOY_MAP).replace(" b.o:(", " other/a.o:("))
        self.assertEqual(str(e.exception), "functions of one name are told apart by their object files, but 2 functions "
                                           "named 'dup' have one object file, a.o: at 0x11174 in a.o and at 0x111c4 in "
                                           "other/a.o; 2 functions named 'shared' have one object file, a.o: at 0x11194 "
                                           "in a.o and at 0x111e4 in other/a.o")

    def test_a_fuzz_target_refuses_the_map_and_a_whole_program_needs_it(self):
        """`oft symbols` knows a whole program from its harness.yaml (whole_program: true): it needs --map, which gives
        each function its object file, and takes no --lines when the program has no line table.  A fuzz target
        refuses --map, since its fact stays revision 2, and still needs --lines.  A refusal writes no fact."""
        with tree() as t, toy_files() as (unstripped, stripped):
            program_tree(t)
            before = t.read(PROGRAM_FACT)
            rc, said = oft_symbols(t.root, PROGRAM_UNIT, unstripped, stripped)
            self.assertEqual((rc, said), (1, "FAIL oft symbols: projects/toy/prog is a whole program: its symbol fact "
                                             "needs the link map that gives each function its object file (--map)\n"))
            self.assertEqual(t.read(PROGRAM_FACT), before)
            rc, said = oft_symbols(t.root, PROGRAM_UNIT, unstripped, stripped, "--map", TOY_MAP)
            self.assertEqual(rc, 0, said)
            self.assertEqual(t.read(PROGRAM_FACT), facts.read(TOY_FACT))
        with tree(render=False) as t:
            rel = "projects/zlib/checksum_fuzzer/harness.yaml"
            t.write(rel, t.read(rel).replace(PLAIN_PIN, STRIPPED_SHA))
            before = t.read(FACT)
            for flags, why in ((["--lines", LINES, "--map", TOY_MAP], "takes no link map (--map): its symbol fact "
                                                                      "names no object file"),
                               ([], "needs the line table of its unstripped twin (--lines)")):
                with self.subTest(flags=flags):
                    rc, said = oft_symbols(t.root, UNIT, UNSTRIPPED, STRIPPED, *flags)
                    self.assertEqual((rc, said), (1, "FAIL oft symbols: projects/%s is a fuzz target: it %s\n"
                                                     % (UNIT, why)))
                    self.assertEqual(t.read(FACT), before)

    def test_a_file_that_is_no_64_bit_little_endian_elf_is_refused(self):
        with tempfile.TemporaryDirectory() as d:
            for name, data in (("text", b"not an ELF file at all, but long enough for a header" * 2),
                               ("elf32", b"\x7fELF\x01\x01\x01" + bytes(57)),
                               ("big-endian", b"\x7fELF\x02\x02\x01" + bytes(57))):
                with self.subTest(name=name):
                    path = os.path.join(d, name)
                    with open(path, "wb") as f:
                        f.write(data)
                    self.assertRaises(ValueError, elf.Elf, path)


# The code of a program whose replaced is in an executable section of its own, __lcxx_override, as libc++'s
# replaceable operator new and delete are (zlib's asan builds hold _Znwm there, where .text ends), as Debian 12's
# riscv64 cross GCC 12.2.0 compiles it with -O2 -march=rv64g -mabi=lp64d and binutils 2.40 links it at 0x10000:
#   __attribute__((noinline, section("__lcxx_override"))) int replaced(int n) { return n * 3 + 1; }
#   __attribute__((noinline)) int caller(int n) { return replaced(n) + 2; }
# and _start (li a0,7; call caller; j .), in assembly, of no size.  .text is _start and caller, __lcxx_override is
# replaced, right after it: caller calls replaced with auipc ra,0 (its word 2) and jalr 24(ra) (its word 3).
OVERRIDE_TEXT = words(0x00700513, 0x00000097, 0x00C080E7, 0x0000006F,                          # _start
                      0xFF010113, 0x00113423, 0x00000097, 0x018080E7, 0x00813083, 0x0025051B,  # caller
                      0x01010113, 0x00008067)
OVERRIDE_CODE = words(0x0015179B, 0x00A7853B, 0x0015051B, 0x00008067)                        # replaced

# Symbols.TABLE_CODE as a function switch in __lcxx_override, right after replaced: its table is at
# 0x10054 (its auipc) + 0x7ec = 0x10840, in .rodata
SWITCH, SWITCH_TABLE = 0x10040, 0x10840


def write_elf(path, stripped, sections, funcs):
    """A riscv64 ELF64 executable at path with sections, (name, flags, address, bytes) of each allocated section, and,
    but when stripped, .symtab with funcs, (name, section index, address, size) of each, global functions, and its
    .strtab."""
    names = b"\0" + b"".join(n + b"\0" for n, _shndx, _a, _s in funcs)
    symtab = b"\0" * 24 + b"".join(struct.pack("<IBBHQQ", names.index(b"\0" + n + b"\0") + 1, 0x12, 0, shndx, a, s)
                                   for n, shndx, a, s in funcs)
    # (name, type, flags, address, bytes, link, info, entsize), after the null section
    sections = [(name, 1, flags, address, data, 0, 0, 0) for name, flags, address, data in sections]
    if not stripped:
        sections += [(".symtab", elf.SHT_SYMTAB, 0, 0, symtab, len(sections) + 2, 1, 24),
                     (".strtab", 3, 0, 0, names, 0, 0, 0)]
    shstrtab = b"\0" + b"".join(s[0].encode() + b"\0" for s in sections) + b".shstrtab\0"
    sections.append((".shstrtab", 3, 0, 0, shstrtab, 0, 0, 0))
    body, headers = b"", [b"\0" * 64]
    for name, kind, flags, address, data, link, info, entsize in sections:
        body += b"\0" * (-len(body) % 8)
        headers.append(struct.pack("<IIQQQQIIQQ", shstrtab.index(name.encode() + b"\0"), kind, flags, address,
                                   64 + len(body), len(data), link, info, 4, entsize))
        body += data
    body += b"\0" * (-len(body) % 8)
    header = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 243, 1, 0x10000, 0, 64 + len(body), 0, 64,
                         0, 0, 64, len(headers), len(headers) - 1)
    with open(path, "wb") as f:
        f.write(header + body + b"".join(headers))


def write_override(path, stripped, flags=elf.SHF_ALLOC | elf.SHF_EXECINSTR, switch=False, data=()):
    """A riscv64 ELF64 executable at path of the code above: .text at 0x10000, __lcxx_override at 0x10030 with flags
    (replaced, then, with switch, the function switch), then data, (name, flags, address, bytes) of each further
    allocated section, and, but when stripped, .symtab with _start, caller, replaced (and switch), global functions,
    and its .strtab (write_elf)."""
    code = OVERRIDE_CODE + (words(*Symbols.TABLE_CODE) if switch else b"")
    funcs = ((b"_start", 1, 0x10000, 0), (b"caller", 1, 0x10010, 32), (b"replaced", 2, 0x10030, 16))
    funcs += ((b"switch", 2, SWITCH, 4 * len(Symbols.TABLE_CODE)),) if switch else ()
    write_elf(path, stripped, ((".text", elf.SHF_ALLOC | elf.SHF_EXECINSTR, 0x10000, OVERRIDE_TEXT),
                               ("__lcxx_override", flags, 0x10030, code)) + tuple(data), funcs)


class OtherCodeSection(unittest.TestCase):
    """libc++ puts its replaceable operator new and delete in an executable section of their own, __lcxx_override,
    beside .text: a function there is read from that section's bytes, its addresses kept as data are code addresses
    and its jump tables are offsets, and a function in a section that is not executable is still refused
    (write_override's twins)."""

    @staticmethod
    def read(flags=elf.SHF_ALLOC | elf.SHF_EXECINSTR, switch=False, data=()):
        """(the stripped twin's code(), its build_image as symbols.read makes it, {name: Sym} of symbols.read)."""
        with tempfile.TemporaryDirectory() as d:
            unstripped, stripped = os.path.join(d, "unstripped"), os.path.join(d, "stripped")
            write_override(unstripped, False, flags, switch, data)
            write_override(stripped, True, flags, switch, data)
            bare, functions = elf.Elf(stripped), elf.Elf(unstripped).symbols()
            image = symbols.build_image(bare, bare.sections(), symbols.noreturn_addresses(functions),
                                        functions=[(s.address, s.size) for s in functions if s.kind == "func"])
            return bare.code(), image, {s.name: s for s in symbols.read(unstripped, stripped, "", bare.sha256)}

    def test_a_function_in_another_executable_section_is_read(self):
        """replaced, which starts where .text ends, is read at its own address from __lcxx_override's bytes, and
        caller's call to it (its auipc, word 2, and jalr, word 3) lands in it."""
        code, _image, syms = self.read()
        self.assertEqual(code, [(0x10000, OVERRIDE_TEXT), (0x10030, OVERRIDE_CODE)])
        sha = hashlib.sha256(OVERRIDE_CODE).hexdigest()
        self.assertEqual(syms["replaced"], symbols.Sym("replaced", "func", 0x10030, 16, sha, sha, "-", "-"))
        self.assertEqual(syms["__lcxx_override"], symbols.Sym("__lcxx_override", "section", 0x10030, 16, sha, "-", "-",
                                                              "-"))
        self.assertEqual((syms["caller"].address, syms["caller"].size), (0x10010, 32))
        self.assertEqual(syms["caller"].exact, hashlib.sha256(OVERRIDE_TEXT[0x10:]).hexdigest())
        self.assertEqual(syms["caller"].targets, hashlib.sha256(b"3 2 replaced+0x0").hexdigest())

    def test_a_function_in_a_section_that_is_not_executable_is_refused(self):
        """The same twins with __lcxx_override allocated but not executable: replaced is refused, naming the
        executable sections there are."""
        with self.assertRaisesRegex(ValueError, r"function replaced at 0x10030 \(16 bytes\) is outside every "
                                                r"executable section \(0x10000 to 0x10030\)"):
            self.read(elf.SHF_ALLOC)

    def test_a_label_of_another_executable_section_kept_as_data_is_a_stored_code_address(self):
        """A .data that holds 0x10034, inside replaced but not its entry: the build keeps a label of replaced, so
        image.stored holds 0x10034, as it holds a label of .text (0x10014, inside caller)."""
        _code, image, _syms = self.read(data=((".data", elf.SHF_ALLOC | elf.SHF_WRITE, 0x11000,
                                               struct.pack("<II", 0x10034, 0x10014)),))
        self.assertEqual(image.stored, (0x10014, 0x10034))

    def test_a_jump_table_of_a_function_in_another_executable_section_is_no_stored_code_address(self):
        """switch, in __lcxx_override, with its table's entries -0x7cc (its ret at 0x10074) and 0x10014 (0x20854, it
        leaves) in a .rodata the program cannot write: the table is proven, so its 0x10014, which reads as an
        address inside caller, is an offset and no stored code address.  With the table in a writable .data, no
        proof holds and 0x10014 is stored."""
        table = struct.pack("<ii", -0x7CC, 0x10014)
        for name, flags, stored in ((".rodata", elf.SHF_ALLOC, ()),
                                    (".data", elf.SHF_ALLOC | elf.SHF_WRITE, (0x10014,))):
            with self.subTest(section=name):
                _code, image, syms = self.read(switch=True, data=((name, flags, SWITCH_TABLE, table),))
                self.assertEqual(image.stored, stored)
                self.assertEqual((syms["switch"].address, syms["switch"].size), (SWITCH, 60))

    def test_a_word_inside_executable_sections_that_overlap_is_a_stored_code_address(self):
        """A further executable section over caller's first 16 bytes, [0x10010, 0x10020) inside .text, and a .data
        that holds 0x10014, inside both, and 0x10024, inside .text past the end of the other: code_addresses reads
        its code ranges sorted and disjoint, so build_image joins those that overlap, and image.stored holds both
        words, 0x10024 too."""
        _code, image, _syms = self.read(data=((".text.hot", elf.SHF_ALLOC | elf.SHF_EXECINSTR, 0x10010,
                                               OVERRIDE_TEXT[0x10:0x20]),
                                              (".data", elf.SHF_ALLOC | elf.SHF_WRITE, 0x11000,
                                               struct.pack("<II", 0x10014, 0x10024))))
        self.assertEqual(image.stored, (0x10014, 0x10024))

    def test_stored_code_addresses_are_those_inside_any_executable_section(self):
        """Of the words 0x10004, 0x10014 and 0x10024, the one between the two code ranges is no code address."""
        data = struct.pack("<III", 0x10004, 0x10014, 0x10024)
        self.assertEqual(symbols.code_addresses([elf.Section(".data", 1, 0x20000, len(data), data)],
                                                ((0x10000, 0x10010), (0x10020, 0x10030))), (0x10004, 0x10024))


# A build whose .init, an executable section beside .text, holds no function, as a .init or a .plt holds none: .text
# at 0x10000 is tail, the words of Symbols.tail_call(0x50); .init at 0x10100 is nop; nop; ret; and .data at 0x11000
# holds 0x10104, an address inside .init past its start.
INIT_CODE = words(0x00000013, 0x00000013, 0x00008067)


def write_init(path, stripped):
    """write_elf of the build above, whose one function is tail, 20 bytes at 0x10000."""
    write_elf(path, stripped, ((".text", elf.SHF_ALLOC | elf.SHF_EXECINSTR, 0x10000, tail_call(())),
                               (".init", elf.SHF_ALLOC | elf.SHF_EXECINSTR, 0x10100, INIT_CODE),
                               (".data", elf.SHF_ALLOC | elf.SHF_WRITE, 0x11000, struct.pack("<I", 0x10104))),
              ((b"tail", 1, 0x10000, 20),))


class CodeOfNoFunction(unittest.TestCase):
    """A build may have an executable section other than .text that holds no function, as .init and .plt do: a word it
    keeps that points into one is a stored code address, and its fact is the one the code on main wrote, when .text was
    the only code read (write_init's twins)."""

    # symbols.write of write_init's twins with main's code from before the change that made symbols read every
    # executable section: the stripped twin's sha256, then tail's
    # row, its auipc and its 0x50 masked, and a row of each allocated section
    MAIN_FACT = (
        b"# oss-fuzz-theorems/symbols/2 sha256=1e32dbb1dfc2b3f9dba178f2e182fc35d200d1f693eb24c5d64c1dca7b3d0bfd\n"
        b".text\tsection\t0x10000\t20\t2390a9f4ea178d2838b36149ac477d6fe58e332f67408f56863532c80e798dfe\t-\t-\t-\n"
        b"tail\tfunc\t0x10000\t20\t2390a9f4ea178d2838b36149ac477d6fe58e332f67408f56863532c80e798dfe"
        b"\ta60fedd30b25768c5e44f028d7c29585422148f2a16854bb2e485dc293911780\t?\t-\n"
        b".init\tsection\t0x10100\t12\ta6a06f80c24704fc15654715a835359ff8105d6bb1a87ee28185b8be5d0a8935\t-\t-\t-\n"
        b".data\tsection\t0x11000\t4\t35ba39dbab54ef031c7bf6fe7db90c88a86e1c4f38ebf4dab2200bf76e033dc7\t-\t-\t-\n")

    def test_a_word_into_an_executable_section_of_no_function_leaves_the_fact_as_main_wrote_it(self):
        """.data holds 0x10104, inside .init and past its start: image.stored holds it, and since it is no label of
        tail, tail's 0x50 is still masked and the fact is byte for byte MAIN_FACT."""
        with tempfile.TemporaryDirectory() as d:
            unstripped, stripped, fact = (os.path.join(d, name) for name in ("unstripped", "stripped", "plain.tsv"))
            write_init(unstripped, False)
            write_init(stripped, True)
            bare, functions = elf.Elf(stripped), elf.Elf(unstripped).symbols()
            image = symbols.build_image(bare, bare.sections(), symbols.noreturn_addresses(functions),
                                        functions=[(s.address, s.size) for s in functions if s.kind == "func"])
            symbols.write(fact, symbols.read(unstripped, stripped, "", bare.sha256), bare.sha256)
            with open(fact, "rb") as f:
                self.assertEqual(f.read(), self.MAIN_FACT)
        self.assertEqual(image.stored, (0x10104,))


# auipc a1,0x45; ld a1,0x50(a1); ld t1,0(a1); li a1,0; jr t1 after the words of before: Symbols.tail_call
def tail_call(before):
    return words(*before + (0x00045597, 0x0505B583, 0x0005B303, 0x00000593, 0x00030067))


KEPT, MASKED = 0x0505B583, 0x0005B583


class JumpTableWords(unittest.TestCase):
    """The entries of a jump table a function's code proves (jump_table_words) are offsets, so code_addresses leaves
    them out of the stored code addresses, and a word of one that reads as an address of another function takes no
    label of it; a table no proof covers, or in bytes the program can write, stays in."""

    # Symbols.TABLE_CODE at 0x10000 (60 bytes, its table at 0x10800), then tail_call at 0x10040
    TEXT = words(*Symbols.TABLE_CODE) + tail_call(())

    def table(self, entries, writable=False):
        """The constant of the build: the entries at 0x10800, unless writable."""
        rows = {0x10800 + 4 * k: struct.pack("<i", e) for k, e in enumerate(entries)}
        return lambda address, size: None if writable else rows.get(address)

    def test_a_proven_table_is_left_out_of_the_stored_code_addresses(self):
        """TABLE_CODE's entries -0x7cc (its ret at 0x10034) and 0x10044 (0x20844, outside it: it leaves): read as an
        address, 0x10044 is the ld t1 of tail_call (at 0x1003c), so without the proof the build stores a label of
        tail_call and its 0x50 is kept; with it the 0x50 is masked.  With the table writable, or TABLE_CODE given no
        function, nothing is left out."""
        entries = (-0x7CC, 0x10044)
        rodata = [elf.Section(".rodata", 1, 0x10800, 8, struct.pack("<ii", *entries))]
        functions = [(0x10000, 60), (0x1003C, 20)]
        spans = symbols.jump_table_words(self.TEXT, 0x10000, functions, self.table(entries))
        self.assertEqual(spans, ((0x10800, 0x10808),))
        self.assertEqual(symbols.code_addresses(rodata, ((0x10000, 0x10050),), spans), ())
        self.assertEqual(symbols.code_addresses(rodata, ((0x10000, 0x10050),)), (0x10044,))
        self.assertEqual(symbols.jump_table_words(self.TEXT, 0x10000, functions, self.table(entries, True)), ())
        self.assertEqual(symbols.jump_table_words(self.TEXT, 0x10000, [(0x1003C, 20)], self.table(entries)), ())
        for stored, low in (((), MASKED), ((0x10044,), KEPT)):
            with self.subTest(stored=stored):
                masked = symbols.mask(tail_call(()), 0x1003C, symbols.NO_IMAGE._replace(stored=stored))
                self.assertEqual(struct.unpack("<5I", masked)[1], low)

    def test_a_function_with_a_jump_no_table_proves_leaves_its_words_in(self):
        """TABLE_CODE with its jump through a0 at 0x28 turned into jr a5 (a5 an argument): no proof, so its table's
        words stay stored code addresses."""
        code = list(Symbols.TABLE_CODE)
        code[10] = 0x00078067
        self.assertEqual(symbols.jump_table_words(words(*code), 0x10000, [(0x10000, 60)], self.table((-0x7CC, 0))), ())

    def test_overlapping_tables_give_one_range(self):
        """TABLE_CODE at 0x10000 (its table at 0x10800) and again at 0x1003c with addi a2,a2,0x7b4 (its table at
        0x10050 + 0x7b4 = 0x10804), every entry 0x100000 (outside both): [0x10800, 0x10808) and [0x10804, 0x1080c)
        make one range."""
        shifted = list(Symbols.TABLE_CODE)
        shifted[6] = 0x7B460613
        text = words(*Symbols.TABLE_CODE) + words(*shifted)
        got = symbols.jump_table_words(text, 0x10000, [(0x10000, 60), (0x1003C, 60)], self.table((0x100000,) * 3))
        self.assertEqual(got, ((0x10800, 0x1080C),))


class RuntimeNoreturn(unittest.TestCase):
    """A function of a sanitizer runtime that NORETURN_RUNTIME names never returns, local (a static link's) or not;
    a C name of the same words is a program's own function, which may."""

    def test_check_failed_never_returns_and_a_local_c_function_may(self):
        for name, binding, dead in (("_ZN11__sanitizer11CheckFailedEPKciS1_yy", "local", {0x10100}),
                                    ("_ZN11__sanitizer11CheckFailedEPKciS1_yy", "global", {0x10100}),
                                    ("CheckFailed", "local", set()), ("CheckFailed", "global", set())):
            with self.subTest(name=name, binding=binding):
                got = symbols.noreturn_addresses([elf.Symbol(name, "func", 0x10100, 16, binding)])
                self.assertEqual(got, dead)


class SymbolsModule(unittest.TestCase):
    """symbols.table, resolve, defines and reference: the one reading of what Symbols.v defines, which lint's
    contract-literals, contracts.py and prove.py share."""

    ROWS = [symbols.Sym("crc32_z.llvm.42", "func", 0x11300, 8, "1a" * 32, "2b" * 32, "-", "-"),
            symbols.Sym("dummy", "func", 0x11310, 4, "3c" * 32, "4d" * 32, "-", "-"),
            symbols.Sym("dummy", "func", 0x11320, 4, "5e" * 32, "6f" * 32, "-", "-"),
            symbols.Sym(".got", "section", 0x14000, 16, "70" * 32, "-", "-", "-")]

    def test_each_path_symbols_v_gives_a_row_resolves_to_it(self):
        tab = symbols.table(self.ROWS)
        crc, got = self.ROWS[0], self.ROWS[3]
        self.assertEqual(symbols.paths("s_crc32_z_llvm_42", False), ("s_crc32_z_llvm_42", "Size.s_crc32_z_llvm_42"))
        for path, want in (("s_crc32_z_llvm_42", (crc, False)), ("Size.s_crc32_z_llvm_42", (crc, True)),
                           ("Sec.s_got", (got, False)), ("Sec.Size.s_got", (got, True)),
                           # a name two rows share has no identifier; a path is never read as a name
                           ("s_dummy", (None, False)), ("crc32_z.llvm.42", (None, False)), ("s_got", (None, False)),
                           ("Size", (None, True)), ("", (None, False))):
            with self.subTest(path=path):
                self.assertEqual(symbols.resolve(tab, path), want)
        self.assertEqual(symbols.resolve(None, "s_crc32_z_llvm_42"), (None, False))

    def test_the_modules_a_build_defines(self):
        tab = symbols.table(self.ROWS)
        self.assertTrue(all(symbols.defines(tab, p) for p in ("Size", "Sec", "Sec.Size", "Sec.s_got")))
        self.assertFalse(symbols.defines(tab, "s_dummy"))
        no_sections = symbols.table(self.ROWS[:1])
        self.assertEqual([symbols.defines(no_sections, p) for p in ("Size", "Sec", "Sec.Size")], [True, False, False])

    def test_a_reference_is_read_as_rocq_reads_a_name(self):
        got = [symbols.reference(m.group()) for m in symbols.ROCQ_NAME.finditer(
            "Symbols .Plain\n  .Size.s_x Lib.Symbols.Ubsan.Sec.s_got Plain.M.loaded_segments Plain.s_y Symbols.Plain")]
        self.assertEqual(got, [("Plain", "Size.s_x"), ("Ubsan", "Sec.s_got"), None, ("Plain", "s_y"), ("Plain", "")])


class SymbolFacts(unittest.TestCase):
    """A symbol fact in a tree: `oft symbols` writes it beside harness.yaml, facts load it, and lint holds it to its
    path, to its format and to the binary harness.yaml pins for its build."""

    def oft_symbols(self, t, pin=None):
        """`oft symbols` for the fixture as zlib/checksum_fuzzer's plain build, with builds.plain.sha256 set to pin
        (default: the stand-in pin, kept): (exit status, what it printed)."""
        if pin is not None:
            rel = "projects/zlib/checksum_fuzzer/harness.yaml"
            t.write(rel, t.read(rel).replace(PLAIN_PIN, pin))
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = cli.main(["--root", t.root, "symbols", "--unstripped", UNSTRIPPED, "--stripped", STRIPPED,
                           "--lines", LINES, "--harness", UNIT, "--build", "plain"])
        return rc, out.getvalue()

    def test_oft_symbols_writes_the_fact_of_a_build(self):
        with tree(render=False) as t:
            rc, said = self.oft_symbols(t, pin=STRIPPED_SHA)
            self.assertEqual(rc, 0, said)
            self.assertEqual(symbols.load(t.path(FACT)), (STRIPPED_SHA, list(fixture().values())))
            self.assertIn(FACT, said)

    def test_oft_symbols_refuses_a_binary_harness_yaml_does_not_pin(self):
        with tree(render=False) as t:
            before = t.read(FACT)   # the fixture's stand-in fact, which a refusal leaves as it is
            rc, said = self.oft_symbols(t)
            self.assertEqual(rc, 1)
            self.assertIn(STRIPPED_SHA, said)
            self.assertIn(PLAIN_PIN, said)
            self.assertEqual(t.read(FACT), before)

    def test_a_symbol_fact_of_another_binary_is_refused(self):
        """A rebuild that changes the binary leaves its fact stale until oft symbols runs again."""
        with tree() as t:
            symbols.write(t.path(FACT), list(fixture().values()), STRIPPED_SHA)
            found = [str(f) for f in t.lint()]
            self.assertEqual(len(found), 1, found)
            self.assertTrue(found[0].startswith("schema %s: " % FACT), found)
            self.assertIn(STRIPPED_SHA, found[0])
            self.assertIn(PLAIN_PIN, found[0])

    def test_a_symlinked_symbol_fact_is_not_followed(self):
        """A symbolic link is a paths finding, and no rule reads what it points at: here a stale fact outside the
        tree, which would be a schema finding if it were read."""
        with tree() as t:
            elsewhere = os.path.join(os.path.dirname(t.root), "elsewhere.tsv")
            symbols.write(elsewhere, list(fixture().values()), STRIPPED_SHA)
            os.remove(t.path(FACT))   # the fixture's stand-in fact
            os.symlink(elsewhere, t.path(FACT))
            self.assertEqual([str(f) for f in t.lint() if FACT in str(f)], ["paths %s: a symbolic link" % FACT])
            self.assertRaises(facts.BoundedFileError, symbols.load, t.path(FACT))
            h = facts.load(t.root).projects["zlib"].harnesses["checksum_fuzzer"]
            self.assertRaises(facts.BoundedFileError, h.symbols)


LINE_FACT = "projects/zlib/checksum_fuzzer/lines/plain.tsv"


class LineFacts(unittest.TestCase):
    """`oft lines` writes the line fact of a build without UBSan (symbols.run_lines) from the unstripped twin, its
    line table and the pinned stripped binary, for binary_code.py's tool check: the fixture two.* is a real
    toolchain's link, so the fact it writes passes that check's structure against two.stripped's .eh_frame."""

    def oft_lines(self, t, build="plain", unstripped=UNSTRIPPED, lines=None, copy=True, change=None):
        """`oft lines` for the fixture as zlib/checksum_fuzzer's build, pinned to two.stripped, then change applied to
        harness.yaml's builds, with source/two.c a copy of two.c (copy) and lines the text of its line table
        (default: two.lines.txt): (exit status, what it printed)."""
        y = t.yaml("projects/zlib/checksum_fuzzer/harness.yaml")
        if build in y["builds"]:
            y["builds"][build]["sha256"] = STRIPPED_SHA
        if change is not None:
            change(y["builds"])
        t.put_yaml("projects/zlib/checksum_fuzzer/harness.yaml", y)
        if copy:
            shutil.copyfile(os.path.join(ELF, "two.c"), t.path("projects/zlib/checksum_fuzzer/source/two.c"))
        path = LINES
        if lines is not None:
            path = t.path("two.lines.txt")
            t.write("two.lines.txt", lines)
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = cli.main(["--root", t.root, "lines", "--unstripped", unstripped, "--stripped", STRIPPED,
                           "--lines", path, "--harness", UNIT, "--build", build])
        return rc, out.getvalue()

    @staticmethod
    def table():
        with open(LINES) as f:
            return f.read()

    def test_oft_lines_writes_the_fact_of_a_build(self):
        """Its rows name source/two.c, whose md5 is the table's; its two sequences are two.stripped's two frame
        records, and the tool check's structure accepts it."""
        with tree(render=False) as t:
            rc, said = self.oft_lines(t)
            self.assertEqual(rc, 0, said)
            self.assertIn("%s: 2 sequences, 21 rows; 0 sequence(s)" % LINE_FACT, said)   # 19 rows and 2 ends
            fact = binary_code.parse(t.read(LINE_FACT))
            self.assertEqual(fact.sha256, STRIPPED_SHA)
            self.assertEqual({r.file for s in fact.sequences for r in s.rows}, {"source/two.c"})
            with open(STRIPPED, "rb") as f:
                text, frame = binary_code.read_elf(f.read())
            records = binary_code.frame_records(frame.data, frame.address)
            self.assertEqual([(s.rows[0].address, s.end) for s in fact.sequences], sorted(records))
            binary_code.structure(fact, text, records, "plain")

    def test_own_files_are_matched_by_md5_not_by_name(self):
        """An entry of another name with the copy's md5 is the fuzz target's own file; one of the copy's name with
        another md5 is not, and a table with no own file is refused."""
        renamed = self.table().replace('name: "two.c"', 'name: "other.c"')
        other = self.table().replace("93e0f8a787e4b6055f838049ac829b39", "0123456789abcdef0123456789abcdef")
        with tree(render=False) as t:
            self.assertEqual(self.oft_lines(t, lines=renamed)[0], 0)
            self.assertIn("\tsource/two.c\t", t.read(LINE_FACT))
        with tree(render=False) as t:
            rc, said = self.oft_lines(t, lines=other)
            self.assertEqual(rc, 1)
            self.assertIn("FAIL oft lines: the line table has no row of a file whose md5 is that of a copy", said)
            self.assertFalse(os.path.exists(t.path(LINE_FACT)))

    def test_a_twin_whose_text_differs_is_refused(self):
        """The unstripped binary of another link (here two.unstripped with one byte of .text changed) is not the
        stripped one's twin, so its line table is not the published binary's."""
        with open(UNSTRIPPED, "rb") as f:
            data = bytearray(f.read())
        at = data.index(elf.Elf(UNSTRIPPED).text)
        data[at] ^= 1
        with tree(render=False) as t:
            t.write("other.unstripped", bytes(data), "wb")
            rc, said = self.oft_lines(t, unstripped=t.path("other.unstripped"))
            self.assertEqual(rc, 1)
            self.assertIn("is not the stripped twin of", said)
            self.assertIn("their .text differs", said)
            self.assertFalse(os.path.exists(t.path(LINE_FACT)))

    def test_what_it_refuses_writes_nothing(self):
        """A build with UBSan, an asan twin with no __asan_handle_no_return, two copies of one md5, a build that
        harness.yaml withholds or does not pin, and a stripped binary it does not pin are each refused, and the fact
        of the build that was there (a stand-in) stays as it is."""
        def withhold(builds):
            builds["plain"]["withheld"] = "not-yet-published"

        def unpin(builds):
            del builds["plain"]["sha256"]

        def other_pin(builds):
            builds["plain"]["sha256"] = PLAIN_PIN

        for build, twice, change, why in (("ubsan", False, None, "ubsan is a build with UBSan"),
                                          ("asan", False, None, "has no __asan_handle_no_return in its .symtab"),
                                          ("plain", True, None, "have one md5"),
                                          ("plain", False, withhold, "publishes no build plain with a sha256"),
                                          ("plain", False, unpin, "publishes no build plain with a sha256"),
                                          ("plain", False, other_pin, "it is not the published binary")):
            with self.subTest(build=build, why=why, change=change and change.__name__), tree(render=False) as t:
                fact = LINE_FACT.replace("plain", build)
                t.write(fact, "stand-in\n")
                if twice:
                    shutil.copyfile(os.path.join(ELF, "two.c"), t.path("projects/zlib/checksum_fuzzer/source/x.c"))
                rc, said = self.oft_lines(t, build=build, change=change)
                self.assertEqual(rc, 1, said)
                self.assertIn(why, said)
                self.assertEqual(t.read(fact), "stand-in\n")
                self.assertFalse(os.path.exists(t.path(fact + ".new")))


if __name__ == "__main__":
    unittest.main()
