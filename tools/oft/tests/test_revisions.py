"""oft revisions: each statement against the previous release, both fingerprinted by today's tools."""
import io
import unittest
from unittest import mock


from oft import facts, revisions, shapes, yamlio
from oft.tests.helpers import B_COMMIT, OWN, PUB, SIB, name_harness_model, name_project_model, pub_fixture, tree

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = ("/tools/oft/phrasebook.yaml",)
TEST_FOLDERS = (
    "/tools/oft/schemas",
    "/tools/oft/templates",
    "fixtures/tree",
)
TEST_NAMED = (
    "/projects",
    "/release.yaml",
    "/theories/Images.v",
    "/theories/Shapes.v",
    "/tools/oft/__init__.py",
    "/tools/oft/__main__.py",
    ".",
)

HARNESS = "projects/zlib/checksum_fuzzer/harness.yaml"
STATEMENTS = "projects/zlib/checksum_fuzzer/Statements.v"
PROVED = "zlib/checksum_fuzzer/plain_halts"
WITHHELD = "zlib/api-driver/asan_ubsan_agrees"   # the fixture's withheld statement: no fingerprint to compare


def fingerprints(t, tag=facts.FINGERPRINT_TAG):
    with mock.patch.object(facts, "FINGERPRINT_TAG", tag):
        return {s.id: s.fingerprint for s in facts.load(t.root).statements()}


def prove(t, sid, pin):
    d = "proofs/%s/" % sid
    t.put_yaml(d + "proof.yaml", {"schema": "oss-fuzz-theorems/proof/1", "proves": sid, "fingerprint": pin})
    t.write(d + "Proof.v", "Theorem holds : True. Proof. exact I. Qed.\n")


def raw(t, rel):
    with open(t.path(rel), encoding="utf-8", newline="") as f:
        return f.read()


def run(cur, prev, **kw):
    """(exit status, output, {id: the other columns}) of `oft revisions` in cur against prev."""
    buf = io.StringIO()
    rc = revisions.run(cur.root, prev.root, out=buf, **kw)
    out = buf.getvalue()
    return rc, out, {r[0]: r[1:] for r in (line.split("\t") for line in out.splitlines()[1:]) if len(r) > 1}


def dated(t, release, date):
    """Make t the checkout of release, published on date."""
    r = t.yaml("release.yaml")
    r.update(release=release, date=date)
    t.put_yaml("release.yaml", r)


UBSAN = ("ubsan_agrees", "ubsan_halts", "ubsan_halts_may_fail")   # the statements the ubsan build's bytes are part of


def hold_back(t, names=UBSAN):
    """Leave names out of t, as a release that holds them back does (facts.cut)."""
    y = t.yaml(HARNESS)
    y["statements"] = {k: v for k, v in y["statements"].items() if k not in names}
    t.put_yaml(HARNESS, y)
    assert t.generate() == 0, t.last_output


def rebuild(t, sha, revision, names=UBSAN):
    """Give t's ubsan build other bytes, so names mean something else, at revision."""
    y = t.yaml(HARNESS)
    y["builds"]["ubsan"]["sha256"] = sha
    for name in names:
        y["statements"][name]["revision"] = revision
    t.put_yaml(HARNESS, y)
    assert t.generate() == 0, t.last_output


HARNESSES = (HARNESS, "projects/zlib/api-driver/harness.yaml", "projects/json/fuzzer-parse_bjdata/harness.yaml")
SHAPES_CODE = "\nDefinition a_new_definition := 0.\n"   # a change to the code of Shapes.v: every fingerprint moves


def block(t, rels=HARNESSES):
    """Write each harness.yaml of rels in block style, as every harness.yaml of the repository is (the fixture's are in
    flow style)."""
    for rel in rels:
        t.put_yaml(rel, t.yaml(rel))


def with_revisions(data, revisions_by_name):
    """data, a harness.yaml's, with each named statement's revision set, right after its status, or no revision for
    revision 1."""
    for name, revision in revisions_by_name.items():
        st = {}
        for k, v in data["statements"][name].items():
            if k != "revision":
                st[k] = v
            if k == "status" and revision != 1:
                st["revision"] = revision
        data["statements"][name] = st
    return data


def new_model(t):
    """Give t another LPS commit: every statement's meaning may have changed, and no fingerprint did."""
    r = t.yaml("release.yaml")
    r["semantics"]["commit"] = "0" * 40
    t.put_yaml("release.yaml", r)


class Revisions(unittest.TestCase):
    def test_a_new_way_of_fingerprinting_changes_no_revision_and_retires_no_proof(self):
        """The previous release pinned its proof under another version of the fingerprint: every fingerprint
        differs from the one it published, and no statement's meaning does."""
        with tree() as prev, tree() as cur:
            old = fingerprints(prev, "oss-fuzz-theorems/statement/0")
            self.assertNotEqual(old[PROVED], fingerprints(prev)[PROVED])
            for t in (prev, cur):
                prove(t, PROVED, old[PROVED])
            rc, out, rows = run(cur, prev, write_pins=True)
            self.assertEqual(rc, 0, out)
            self.assertEqual(sorted(k for k, r in rows.items() if r[3] != "same"), [WITHHELD])
            self.assertEqual(rows[WITHHELD], ["1", "1", "-", "unfingerprinted", "-"])
            self.assertTrue(all(r[0] == r[1] == r[2] for k, r in rows.items() if k != WITHHELD), out)
            self.assertEqual(rows[PROVED][4], "carried-forward")
            self.assertIn("1 pins rewritten", out)
            self.assertEqual(cur.yaml("proofs/%s/proof.yaml" % PROVED)["fingerprint"], fingerprints(cur)[PROVED])
            self.assertEqual(cur.generate(), 0, cur.last_output)
            self.assertEqual([str(f) for f in cur.lint() if "proof.yaml" in str(f)], [])

    def test_a_change_of_meaning_needs_the_next_revision(self):
        sid = "zlib/checksum_fuzzer/ubsan_halts"
        with tree() as prev, tree() as cur:
            for t in (prev, cur):
                prove(t, sid, fingerprints(prev)[sid])
            y = cur.yaml(HARNESS)
            y["builds"]["ubsan"]["sha256"] = "0" * 63 + "a"
            cur.put_yaml(HARNESS, y)
            rc, out, rows = run(cur, prev, write_pins=True)
            self.assertEqual(rc, 1)
            self.assertEqual(sorted(k for k, r in rows.items() if r[3] == "changed"),
                             [sid.replace("halts", "agrees"), sid, sid + "_may_fail"])
            self.assertIn("error: %s: revision 1, expected 2: its meaning changed" % sid, out)
            self.assertEqual(rows[sid][4], "re-check")
            self.assertIn("0 pins rewritten", out)
            for name in ("ubsan_agrees", "ubsan_halts", "ubsan_halts_may_fail"):
                y["statements"][name]["revision"] = 2
            cur.put_yaml(HARNESS, y)
            rc, out, _rows = run(cur, prev)
        self.assertEqual(rc, 0, out)

    def test_a_change_of_model_commit_needs_the_next_revision(self):
        """The fingerprint hashes only the model's version, which reads `unreleased` until the model is released: a
        new model commit changes no fingerprint, and still every statement's meaning."""
        with tree() as prev, tree() as cur:
            for t in (prev, cur):
                prove(t, PROVED, fingerprints(prev)[PROVED])
            new_model(cur)
            self.assertEqual(fingerprints(cur), fingerprints(prev))
            rc, out, rows = run(cur, prev, write_pins=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("note: the model changed: commit is %s" % ("0" * 40), out)
            self.assertNotIn("the checker moved", out)
            self.assertEqual(sorted(k for k, r in rows.items() if r[3] != "model-changed"), [WITHHELD])
            self.assertEqual(rows[PROVED][2:], ["2", "model-changed", "re-check"])
            self.assertIn("the model it is stated in changed", out)
            self.assertIn("0 pins rewritten", out)

    def test_a_harness_s_own_model_marks_its_statements_alone(self):
        """OSSV-775, on the shared fixture: pub/own's harness.yaml names model B over pub's A.  A new commit of B marks
        pub/own's statements model-changed and no other unit's, and the note names pub/own; a new commit of A marks
        pub/sib's, which take it, and not pub/own's, and the note names pub; a new commit of release.yaml's model
        marks dflt's alone.  Each note is said once."""
        def b(t, **semantics):
            pub_fixture(t)
            name_harness_model(t, **semantics)

        def a(t, **semantics):
            pub_fixture(t)
            name_project_model(t, **semantics)

        for case, cur_edit, moved, note in (
                ("a new commit of pub/own's model", lambda t: b(t, commit="b1" * 20), OWN,
                 "note: the model of %s changed: commit is %s, was %s" % (OWN, "b1" * 20, B_COMMIT)),
                ("a new commit of pub's model", lambda t: a(t, commit="a1" * 20), SIB,
                 "note: the model of %s changed: commit is %s, was " % (PUB, "a1" * 20)),
                ("a new commit of release.yaml's model", lambda t: (pub_fixture(t), new_model(t)), "json",
                 "note: the model changed: commit is %s, was " % ("0" * 40))):
            with self.subTest(case=case), tree() as prev, tree() as cur:
                pub_fixture(prev)
                cur_edit(cur)
                prints = fingerprints(prev)
                self.assertEqual(fingerprints(cur), prints)
                stated = sorted(k for k, v in prints.items() if v)
                self.assertLessEqual({OWN, SIB, "json/fuzzer-parse_bjdata"}, {k.rsplit("/", 1)[0] for k in stated})
                rc, out, rows = run(cur, prev)
                self.assertEqual(rc, 1, out)
                self.assertEqual(sorted(k for k, r in rows.items() if r[3] == "model-changed"),
                                 [k for k in stated if k.startswith(moved + "/")])
                self.assertEqual(sorted(k for k, r in rows.items() if r[3] == "same"),
                                 [k for k in stated if not k.startswith(moved + "/")])
                self.assertIn(note, out)
                self.assertEqual(out.count("note: "), 1, out)

    def test_a_retired_proof_and_a_new_one(self):
        with tree() as prev, tree() as cur:
            prove(prev, PROVED, fingerprints(prev)[PROVED])
            _rc, _out, rows = run(cur, prev)
            self.assertEqual(rows[PROVED][4], "retired")
            _rc, _out, rows = run(prev, cur)
        self.assertEqual(rows[PROVED][4], "new")

    def test_a_change_to_the_renderer_is_a_change_of_meaning(self):
        """Today's tools render the previous release's facts with another halts budget: the previous release's own
        Statements.v says what its statements meant, so they changed, though both fingerprints, taken by today's
        tools, are the same."""
        pin = "proofs/%s/proof.yaml" % PROVED
        with tree() as prev, tree() as cur:
            for t in (prev, cur):
                prove(t, PROVED, fingerprints(prev)[PROVED])
            before = raw(cur, pin)
            with mock.patch.object(shapes, "HALTS_BUDGET", ("Budgets.Asan.lim_source", "2 GiB")):
                rc, out, rows = run(cur, prev, write_pins=True)
            self.assertEqual(rc, 1, out)
            self.assertEqual(rows[PROVED], ["1", "1", "2", "re-rendered", "re-check"])
            self.assertIn("error: %s: revision 1, expected 2: these tools render it otherwise" % PROVED, out)
            rerendered = sorted(k for k, r in rows.items() if r[3] == "re-rendered")
            self.assertTrue(rerendered and all(k.endswith("_halts") for k in rerendered), rerendered)
            self.assertIn("0 pins rewritten", out)
            self.assertEqual(raw(cur, pin), before)

    def test_the_previous_releases_generated_code_is_its_meaning(self):
        """A comment or layout edit in the previous release's Statements.v changes nothing; an edit to its code does:
        to a statement's Definition, that statement; to any other sentence, or to the code of its Images.v, every
        statement of the harness."""
        images = "projects/zlib/checksum_fuzzer/Images.v"
        cases = [
            (STATEMENTS, ("Definition plain_halts :", "(* a comment *) Definition\n\tplain_halts :"), "none"),
            (STATEMENTS, ("halts_within_budget Budgets.Standard.lim_source Exits.ok_or_refused Images.plain.",
                          "halts_within_budget Budgets.Asan.lim_source Exits.ok_or_refused Images.plain."), "one"),
            (STATEMENTS, ("From Stdlib Require Import QArith.", "From Stdlib Require Import QArith ZArith."), "all"),
            (STATEMENTS, ("\n(** ** Proving", "\nDefinition helper := 0.\n(** ** Proving"), "all"),
            (images, ("\nLemma ", "\nDefinition helper := 0.\nLemma "), "all"),
        ]
        for rel, (old, new), which in cases:
            with self.subTest(rel=rel, new=new), tree() as prev, tree() as cur:
                text = raw(prev, rel)
                self.assertIn(old, text)
                prev.write(rel, text.replace(old, new, 1))
                _rc, out, rows = run(cur, prev)
                found = sorted(k for k, r in rows.items() if r[3] == "re-rendered")
                harness = sorted(k for k, r in rows.items()
                                 if k.startswith("zlib/checksum_fuzzer/") and r[3] != "unfingerprinted")
                self.assertEqual(found, {"none": [], "one": [PROVED], "all": harness}[which], out)

    def test_write_pins_writes_no_pin_when_one_cannot_be_written(self):
        """A pin written as a block scalar is valid, but has no one-line value to replace: no pin is written."""
        other = "zlib/checksum_fuzzer/ubsan_halts"
        with tree() as prev, tree() as cur:
            old = fingerprints(prev, "oss-fuzz-theorems/statement/0")
            for t in (prev, cur):
                prove(t, PROVED, old[PROVED])
                prove(t, other, old[other])
                t.write("proofs/%s/proof.yaml" % other, "schema: oss-fuzz-theorems/proof/1\nproves: %s\n"
                        "fingerprint: >-\n  %s\n" % (other, old[other]))
            before = {sid: raw(cur, "proofs/%s/proof.yaml" % sid) for sid in (PROVED, other)}
            rc, out, _rows = run(cur, prev, write_pins=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("ubsan_halts/proof.yaml: no plain or quoted top-level fingerprint: no pin written", out)
            self.assertEqual({sid: raw(cur, "proofs/%s/proof.yaml" % sid) for sid in (PROVED, other)}, before)

    def test_a_statement_a_release_held_back_keeps_its_revision_when_it_returns(self):
        """A release leaves out what a finding or `release: private` holds back.  The statement comes back in a later
        release, and its identifier is never reused: --earlier gives it the revision of the newest release that has
        it, plus one when its meaning changed since."""
        sid = "zlib/checksum_fuzzer/ubsan_halts"
        with tree() as older, tree() as prev, tree() as cur:
            dated(older, "2026.10.0", "2026-10-01")
            # prev held these statements back (facts.cut); cur publishes them again, rebuilt, so their meaning changed
            hold_back(prev)
            rebuild(cur, "0" * 63 + "a", 2)
            rc, out, rows = run(cur, prev)
            self.assertEqual(rc, 1, out)
            self.assertEqual(rows[sid][1:4], ["2", "1", "new"])
            self.assertIn("error: %s: revision 2, expected 1: it is new" % sid, out)
            rc, out, rows = run(cur, prev, earlier=[older.root])
            self.assertEqual(rc, 0, out)
            for name in UBSAN:
                self.assertEqual(rows["zlib/checksum_fuzzer/" + name][:4], ["1", "2", "2", "changed"], name)
            self.assertEqual(rows[PROVED][:4], ["1", "1", "1", "same"])

    def test_earlier_releases_named_out_of_order_are_refused(self):
        """--earlier names the releases newest first, so that a statement is compared with the newest one that has
        it: a list in another order is refused, and nothing is compared."""
        with tree() as older, tree() as prev, tree() as cur:
            dated(older, "2026.12.0", "2026-12-01")
            rc, out, _rows = run(cur, prev, earlier=[older.root])
        self.assertEqual(rc, 1, out)
        self.assertIn("error: earlier %s is 2026.12.0 of 2026-12-01, not older than 2026.11.0 of 2026-11-02 before it "
                      "in the list: name them newest first" % older.root, out)
        self.assertIn("nothing compared", out)

    def test_write_revisions_sets_the_expected_revision(self):
        """A statement whose meaning changed goes from revision 1 to 2, whether its fingerprint changed (a rebuild) or
        the model did (a new LPS commit); a statement whose meaning is the same goes back to its previous revision,
        here 1, which is no `revision:` line; a new statement stays at revision 1 with no line.  Nothing else in
        harness.yaml changes."""
        new = "zlib/checksum_fuzzer/asan_ubsan_halts"
        for case in ("changed", "model-changed"):
            with self.subTest(case=case), tree() as prev, tree() as cur:
                y = prev.yaml(HARNESS)
                del y["statements"][new.rsplit("/", 1)[1]]
                prev.put_yaml(HARNESS, y)
                self.assertEqual(prev.generate(), 0, prev.last_output)
                block(cur)
                y = cur.yaml(HARNESS)
                y["statements"]["plain_halts"]["revision"] = 2
                if case == "changed":
                    y["builds"]["ubsan"]["sha256"] = "0" * 63 + "a"
                else:
                    new_model(cur)
                cur.put_yaml(HARNESS, y)
                self.assertEqual(cur.generate(), 0, cur.last_output)
                before = {rel: cur.yaml(rel) for rel in HARNESSES}
                rc, out, rows = run(cur, prev, write_revisions=True)
                self.assertEqual(rc, 0, out)
                bumped = sorted(k for k, r in rows.items() if r[3] == case)
                want = {sid: 2 for sid in bumped}
                if case == "changed":
                    self.assertEqual(bumped, ["zlib/checksum_fuzzer/" + n for n in sorted(UBSAN)])
                    self.assertEqual(rows[PROVED][:4], ["1", "2", "1", "same"])
                    self.assertIn("written: %s: revision 1, was 2: its meaning is the same as in the previous release"
                                  % PROVED, out)
                    want[PROVED] = 1
                else:
                    self.assertEqual(sorted(k for k, r in rows.items() if r[3] not in (case, "new")), [WITHHELD])
                    self.assertEqual(rows[PROVED][:4], ["1", "2", "2", "model-changed"])
                self.assertEqual(rows[new][:4], ["-", "1", "1", "new"])
                written = [sid for sid, r in want.items() if rows[sid][1] != str(r)]
                self.assertIn("%d with a wrong revision" % len(written), out)
                self.assertIn("%d revisions written" % len(written), out)
                for rel in HARNESSES:
                    names = {sid.rsplit("/", 1)[1]: r for sid, r in want.items()
                             if rel == "projects/%s/harness.yaml" % sid.rsplit("/", 1)[0]}
                    self.assertEqual(raw(cur, rel), yamlio.dump(with_revisions(before[rel], names)), rel)
                rc, out, _rows = run(cur, prev)
                self.assertEqual(rc, 0, out)
                self.assertIn("0 with a wrong revision", out)
                # without --write-revisions the summary line ends as it did before the flag existed
                self.assertTrue(out.splitlines()[-1].endswith("pins to rewrite (--write-pins)"), out)

    def test_a_revision_raised_while_its_meaning_is_the_same_is_refused_with_its_reason(self):
        """c-gate-plants' W3 row (verification v95; open-merges-md v3's row 24): the plant raises the revision: of one
        published statement by one while its meaning stays (PROVED at revision 2, as the 'changed' case of
        test_write_revisions_sets_the_expected_revision sets it), then `oft generate`.  `oft revisions` without
        --write-revisions refuses it with an error line that names the statement, both revisions and the reason, and
        with no other error line; the same trees without the plant pass.  A scratch copy of revisions.py whose
        WHY['same'] says another text fails this test."""
        with tree() as prev, tree() as cur:
            block(cur)
            self.assertEqual(cur.generate(), 0, cur.last_output)
            rc, out, rows = run(cur, prev)
            self.assertEqual(rc, 0, out)
            self.assertEqual(rows[PROVED][:4], ["1", "1", "1", "same"])
            y = cur.yaml(HARNESS)
            y["statements"]["plain_halts"]["revision"] = 2
            cur.put_yaml(HARNESS, y)
            self.assertEqual(cur.generate(), 0, cur.last_output)
            rc, out, rows = run(cur, prev)
        self.assertEqual(rc, 1, out)
        self.assertEqual(rows[PROVED][:4], ["1", "2", "1", "same"])
        self.assertEqual([line for line in out.splitlines() if line.startswith("error: ")],
                         ["error: %s: revision 2, expected 1: its meaning is the same as in the previous release"
                          % PROVED])

    def test_repin_changed_rewrites_only_pins_that_held_the_old_fingerprint(self):
        """A change of the code of Shapes.v changes every fingerprint, and its proofs are re-checked by the next corpus
        run: --repin-changed sets the pin of a re-checked proof that held its statement's fingerprint in PREVIOUS, and
        no other.  --write-pins alone sets none of them."""
        other = "zlib/checksum_fuzzer/ubsan_halts"
        with tree() as prev, tree() as cur:
            old = fingerprints(prev)
            for t in (prev, cur):
                prove(t, PROVED, old[PROVED])
                prove(t, other, "0" * 64)
            cur.write("theories/Shapes.v", SHAPES_CODE, "a")
            before = {sid: raw(cur, "proofs/%s/proof.yaml" % sid) for sid in (PROVED, other)}
            rc, out, rows = run(cur, prev, write_pins=True)
            self.assertEqual(rc, 1, out)   # every revision is wrong: the code of Shapes.v changed
            self.assertEqual((rows[PROVED][3:], rows[other][3:]), (["changed", "re-check"], ["changed", "re-check"]))
            self.assertIn("0 pins rewritten", out)
            self.assertEqual({sid: raw(cur, "proofs/%s/proof.yaml" % sid) for sid in (PROVED, other)}, before)
            rc, out, rows = run(cur, prev, repin_changed=True)
            self.assertEqual(rc, 1, out)
            self.assertIn("1 pins rewritten", out)
            self.assertEqual(raw(cur, "proofs/%s/proof.yaml" % PROVED),
                             before[PROVED].replace(old[PROVED], fingerprints(cur)[PROVED]))
            self.assertEqual(raw(cur, "proofs/%s/proof.yaml" % other), before[other])


if __name__ == "__main__":
    unittest.main()
