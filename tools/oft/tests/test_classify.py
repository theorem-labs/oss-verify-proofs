"""classify.py (oft classify): each function of two builds' symbol facts is identical, moved, changed, added or
removed, matched by name, or in two facts of one binary by place, with the names that share an address and a size
(aliases) as one function."""
import contextlib
import hashlib
import io
import os
import struct
import tempfile
import unittest

from oft import __main__ as cli
from oft import classify, symbols
from oft.tests.helpers import HERE

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "/tools/oft/phrasebook.yaml",
    "/tools/oft/schemas/third-party-proofs.yaml",
    "fixtures/libreac/fuzz_pcap-1.8.0.plain.tsv",
)
TEST_NAMED = (
    "/tools/oft/classify.py",
    "fixtures",
)

LIBREAC = os.path.join(HERE, "fixtures", "libreac")
# libreac's fuzz_pcap plain build of 1.8.0 and of 1.9.0, cut to six functions (fixtures/libreac/README.md)
BEFORE = os.path.join(LIBREAC, "fuzz_pcap-1.8.0.plain.tsv")
AFTER = os.path.join(LIBREAC, "fuzz_pcap-1.9.0.plain.tsv")


def sym(name, address, exact, masked, size=16, targets="-"):
    """A stand-in function's Sym: exact and masked are labels of its bytes and of its masked bytes, and targets is
    one of what its masked immediates point at (a label too, but for `-` and `?`)."""
    return symbols.Sym(name, "func", address, size, hashlib.sha256(exact.encode()).hexdigest(),
                       hashlib.sha256(masked.encode()).hexdigest(),
                       targets if targets in ("-", "?") else hashlib.sha256(targets.encode()).hexdigest(), "-")


def classes(rows):
    """{names: class} of rows."""
    return {r.names: r.cls for r in rows}


class Classify(unittest.TestCase):
    """The class of each function, between a base and a head build."""

    def test_same_bytes_same_address_is_identical(self):
        b, h = sym("f", 0x100, "f", "F"), sym("f", 0x100, "f", "F")
        self.assertEqual(classify.classify([b], [h]), [classify.Row("identical", ("f",), b, h)])

    def test_same_masked_bytes_new_address_is_moved(self):
        """f calls out of itself, so at 0x140 its bytes differ, but only in their address immediates."""
        b, h = sym("f", 0x100, "f", "F"), sym("f", 0x140, "f at 0x140", "F")
        self.assertEqual(classify.classify([b], [h]), [classify.Row("moved", ("f",), b, h)])

    def test_other_masked_bytes_is_changed(self):
        """At the same address and size, other bytes that mask to other bytes are a changed function."""
        b, h = sym("f", 0x100, "f", "F"), sym("f", 0x100, "f2", "F2")
        self.assertEqual(classify.classify([b], [h]), [classify.Row("changed", ("f",), b, h)])

    def test_a_name_only_in_head_is_added(self):
        f, g = sym("f", 0x100, "f", "F"), sym("g", 0x200, "g", "G")
        self.assertEqual(classify.classify([f], [f, g]),
                         [classify.Row("identical", ("f",), f, f), classify.Row("added", ("g",), None, g)])

    def test_an_alias_pair_is_one_row(self):
        """h is an alias of g: one body, two names at one address and size, so one row, by the Sym of g."""
        base = [sym("g", 0x200, "g", "G"), sym("h", 0x200, "g", "G")]
        head = [sym("g", 0x240, "g", "G"), sym("h", 0x240, "g", "G")]
        rows = classify.classify(base, head)
        self.assertEqual(len(rows), 1, rows)
        self.assertEqual(rows[0].names, ("g", "h"))
        self.assertEqual(rows[0], classify.Row("moved", ("g", "h"), base[0], head[0]))


class OneBinary(unittest.TestCase):
    """Two facts of one binary (classify's one_binary: their headers name one SHA-256): their functions are matched by
    place, and every function both have is identical."""

    def test_a_target_that_lands_nowhere_is_identical_in_one_binary_alone(self):
        f, g = sym("f", 0x100, "f", "F", targets="?"), sym("g", 0x200, "g", "G")
        self.assertEqual(classify.classify([f, g], [f, g], one_binary=True),
                         [classify.Row("identical", ("f",), f, f), classify.Row("identical", ("g",), g, g)])
        self.assertEqual(classes(classify.classify([f, g], [f, g])), {("f",): "changed", ("g",): "identical"})

    def test_a_function_the_two_facts_name_otherwise_is_one_row_of_every_name(self):
        """The head names both functions named pad by their files, and gives f, which has the alias a, the alias b in
        its place: three functions of both facts, under the names of either, each with its own row of each fact."""
        base = [sym("a", 0x100, "f", "F"), sym("f", 0x100, "f", "F"), sym("pad", 0x200, "pad", "PAD"),
                sym("pad", 0x300, "pad", "PAD")]
        head = [sym("b", 0x100, "f", "F"), sym("f", 0x100, "f", "F"), sym("pad@one.c", 0x200, "pad", "PAD"),
                sym("pad@two.c", 0x300, "pad", "PAD")]
        self.assertEqual(classify.classify(base, head, one_binary=True),
                         [classify.Row("identical", ("a", "b", "f"), base[0], head[0]),
                          classify.Row("identical", ("pad", "pad@one.c"), base[2], head[2]),
                          classify.Row("identical", ("pad", "pad@two.c"), base[3], head[3])])

    def test_a_place_that_one_fact_alone_has_is_added_or_removed(self):
        """The name f is at another place in each fact, so it is no function of both."""
        base, head = sym("f", 0x100, "f", "F"), sym("f", 0x200, "f", "F")
        self.assertEqual(classify.classify([base], [head], one_binary=True),
                         [classify.Row("removed", ("f",), base, None), classify.Row("added", ("f",), None, head)])


def jal(disp):
    """jal ra, disp."""
    return (((disp >> 20) & 1) << 31 | ((disp >> 1) & 0x3FF) << 21 | ((disp >> 11) & 1) << 20
            | ((disp >> 12) & 0xFF) << 12 | 1 << 7 | 0x6F)


RET = 0x00008067


def built(functions, objects=(), slots=(), empty=()):
    """[Sym] of a build whose functions are (name, address, the words of its code), whose data objects are
    (name, address, size), whose .got slots are (address, the value the slot holds) and whose functions of size 0
    are (name, address), in a .text of 0x2000 bytes at 0x10000, a .data of 0x2000 bytes at 0x20000 and a .got of
    0x100 bytes at 0x23000: the rows symbols.read would write, with each function's targets resolved against
    them all."""
    rows, points = [], {}
    for name, address, ws in functions:
        code = struct.pack("<%dI" % len(ws), *ws)
        masked, found = symbols.mask_targets(code, address)
        points[len(rows)] = found
        rows.append(symbols.Sym(name, "func", address, len(code), hashlib.sha256(code).hexdigest(),
                                hashlib.sha256(masked).hexdigest(), "-", "-"))
    rows += [symbols.Sym(n, "object", a, s, "1f" * 32, "-", "-", "-") for n, a, s in objects]
    rows += [symbols.Sym(n, "func", a, 0, "-", "-", "-", "-") for n, a in empty]
    rows += [symbols.Sym(n, "section", a, s, "2e" * 32, "-", "-", "-")
             for n, a, s in ((".text", 0x10000, 0x2000), (".data", 0x20000, 0x2000), (".got", 0x23000, 0x100))]
    held = dict(slots)
    find = symbols.locator(rows, lambda address: held.get(address))
    for i, found in points.items():
        rows[i] = rows[i]._replace(targets=symbols.target_id(found, find))
    return rows


class Targets(unittest.TestCase):
    """A function that calls another function or reads another global is changed, never moved and never identical:
    mask() zeroes the call's displacement and the halves of a data address, so its masked bytes say nothing about
    them, and the targets of the symbol fact hold what they point at, by symbol and offset."""

    def cls(self, base, head, name="f"):
        return classes(classify.classify(base, head))[(name,)]

    def test_a_call_of_another_function_at_one_address_is_changed(self):
        """f calls g in the base and h in the head, from the same address: the jal's displacement is all that
        differs, and mask() zeroes it, so only the targets tell the two apart."""
        base = built([("f", 0x10000, (jal(0x100), RET)), ("g", 0x10100, (RET,)), ("h", 0x10200, (RET,))])
        head = built([("f", 0x10000, (jal(0x200), RET)), ("g", 0x10100, (RET,)), ("h", 0x10200, (RET,))])
        self.assertEqual(base[0].masked, head[0].masked)
        self.assertNotEqual(base[0].targets, head[0].targets)
        self.assertEqual(self.cls(base, head), "changed")

    def test_a_function_whose_targets_moved_with_it_is_moved(self):
        """f and the g it calls both moved by 0x40: the call lands on the same symbol at the same offset, so f only
        moved, and no proof of it needs work."""
        base = built([("f", 0x10000, (jal(0x100), RET)), ("g", 0x10100, (RET,))])
        head = built([("f", 0x10040, (jal(0x100), RET)), ("g", 0x10140, (RET,))])
        self.assertEqual((base[0].masked, base[0].targets), (head[0].masked, head[0].targets))
        self.assertEqual(self.cls(base, head), "moved")


class ClassifyCommand(unittest.TestCase):
    """`oft classify BASE.tsv HEAD.tsv [--json]`: a row per function and a count per class."""

    def oft(self, *args):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = cli.main(["classify", *args])
        return rc, out.getvalue()

    def test_a_fact_that_does_not_load_is_refused(self):
        """A file that is no symbol fact is named, with why, and the exit status is 1."""
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "head.tsv")
            with open(path, "w", encoding="utf-8") as f:
                f.write("not a symbol fact\n")
            rc, said = self.oft(BEFORE, path)
            missing = os.path.join(d, "missing.tsv")
            rc2, said2 = self.oft(missing, AFTER)
        self.assertEqual(rc, 1)
        self.assertTrue(said.startswith("FAIL oft classify: %s: line 1: " % path), said)
        self.assertEqual(rc2, 1)
        self.assertTrue(said2.startswith("FAIL oft classify: %s: " % missing), said2)


if __name__ == "__main__":
    unittest.main()
