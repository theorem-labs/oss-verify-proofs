"""Pure text cases for the common image/sibling correspondence checker, and end-to-end sibling
cases (SiblingTests): each builds two harness trees and runs `python -m tools.budgetwit sibling`
over them in a subprocess."""
import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
from tempfile import TemporaryDirectory
import unittest

from .retarget import (Rewriter, checked_addresses, merge_twin, referenced_modules, render_files, reviewed_lines,
                       reviewed_renames)

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "__main__.py",
    "about_check.py",
    "census.py",
    "gen_v.py",
    "groups.py",
    "images.py",
    "pairs.py",
    "roots.py",
)
TEST_NAMED = ("/projects",)


REPO = Path(__file__).resolve().parents[2]


def source(name, text):
    return SimpleNamespace(path=name, src=text)


def harness(root, name, files):
    """projects/NAME/h with the plain image, a ShapeAlg carrier and FILES in its proof library."""
    unit = root / 'projects' / name / 'h'
    lib = unit / 'proofs/lib'
    lib.mkdir(parents=True)
    (lib / 'dune').write_text(f'(include_subdirs qualified)\n(rocq.theory\n (name T.Proofs.{name}.h.lib))\n')
    (unit / 'Images.v').write_text('Definition plain : Image := mkImage Plain.M.loaded_segments Plain.M.init_pc '
                                   'Plain.M.phdrs.\n')
    for relative, text in {'ShapeAlg.v': 'Inductive realizes : Prop := rz_node : realizes.\n', **files}.items():
        path = lib / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


class CorrespondenceTests(unittest.TestCase):
    def test_addresses_and_reviewed_identifier_change_share_one_checker(self):
        rewrite = Rewriter({'old_helper': 'new_helper'}, {})
        addresses, _, failures = checked_addresses([
            (source('a.v', 'Lemma x : old_helper 0x100.\n'),
             source('b.v', 'Lemma x : new_helper 0x200.\n'))], rewrite)
        self.assertEqual(failures, [])
        self.assertEqual(addresses, {'0x100': '0x200'})

    def test_an_unreviewed_proof_change_is_not_a_relocation(self):
        addresses, _, failures = checked_addresses([
            (source('a.v', 'Lemma x : True.\nProof. exact I. Qed.\n'),
             source('b.v', 'Lemma x : False.\nProof. contradiction. Qed.\n'))], Rewriter({}, {}))
        self.assertEqual(addresses, {})
        self.assertEqual(len(failures), 1)
        self.assertEqual(failures[0]['line'], 1)
        self.assertIn('False', failures[0]['diff'])

    def test_a_constant_cannot_relocate_and_stay_unchanged_elsewhere(self):
        _, _, failures = checked_addresses([
            (source('a.v', 'Check 0x10.\nCheck 0x10.\n'),
             source('b.v', 'Check 0x20.\nCheck 0x10.\n'))], Rewriter({}, {}))
        self.assertTrue(failures)
        self.assertIn('inconsistent', failures[0]['message'])

    def test_only_the_profile_requested_context_is_removed(self):
        rewrite = Rewriter({}, {}, drop_context='AllocMode')
        prepared = rewrite('Context {fx : FloatImplementations}.\n(*\nContext {AM : AllocMode}.\n*)\nContext {AM : AllocMode}.\nCheck 0x10.\n', 'a.v')
        self.assertEqual(prepared.text, 'Context {fx : FloatImplementations}.\n(*\nContext {AM : AllocMode}.\n*)\nCheck 0x10.\n')
        self.assertEqual(prepared.lines, [1, 2, 3, 4, 6])
        self.assertEqual(prepared.contexts[0]['line'], 5)

    def test_from_imports_move_with_their_corresponding_modules(self):
        rewrite = Rewriter({'P.Old': 'P.New'}, {'P.Old.A': 'P.New.A'})
        self.assertEqual(rewrite('From P.Old Require Import A.\n', 'a.v').text,
                         'From P.New Require Import A.\n')

    def test_referenced_modules_are_the_module_names_the_text_spells(self):
        index = SimpleNamespace(pkg='P.lib', files=dict.fromkeys(
            ('P.lib.A', 'P.lib.A.X', 'P.lib.A.Y', 'P.lib.A.Z', 'P.lib.B.W', 'P.lib.B.V', 'P.lib.C.R', 'P.lib.C.S')))
        unit = SimpleNamespace(qualify=lambda name: 'P.lib.' + name)
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'twin.v'
            path.write_text("Check P.lib.A.X.foo. Check Q.P.lib.B.W.\n(* P.lib.C.R *)\nCheck P.lib.A.Y'. Check xP.lib.A.Z.\n"
                            "From P.lib.B Require Import V.\n(* made from C/S.v: lemmas *)\n", encoding='utf8')
            self.assertEqual(referenced_modules([path], index, unit),
                             {'P.lib.A', 'P.lib.A.X', 'P.lib.B.W', 'P.lib.C.R', 'P.lib.B.V', 'P.lib.C.S'})

    def test_comments_and_strings_do_not_relocate_as_addresses(self):
        original = 'Check 0x10.\n(*\n0x10\n*)\nDefinition message := "0x10".\n'
        target = original.replace('Check 0x10', 'Check 0x20')
        rewrite = Rewriter({}, {})
        addresses, _, failures = checked_addresses([
            (source('a.v', original), source('b.v', target))], rewrite)
        self.assertEqual(failures, [])
        self.assertEqual(addresses, {'0x10': '0x20'})
        with TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / 'a.v'
            path.write_text(original, encoding='utf8')
            rendered, count, _, _ = render_files([path], root, root / 'out', rewrite, addresses)
            self.assertEqual(rendered[0][1], target)
            self.assertEqual(count, 1)

    def test_changed_hexadecimal_string_is_not_address_only(self):
        _, _, failures = checked_addresses([
            (source('a.v', 'Definition message := "0x10".\n'),
             source('b.v', 'Definition message := "0x20".\n'))], Rewriter({}, {}))
        self.assertEqual(len(failures), 1)
        self.assertEqual(failures[0]['line'], 1)

    def test_a_string_image_keeps_is_no_rename_it_made(self):
        # Image renames in code only, and lists with strings blanked (reviewed_lines's default):
        # the "A" its string keeps is no rename A -> B it made, though B stands after it.
        self.assertEqual(reviewed_lines('Check Y "A" B.\n', 'Check X "A" B.\n', {'X': 'Y', 'A': 'B'}),
                         [(1, [('X', 'Y')])])


class ThreeWayTests(unittest.TestCase):
    def test_disjoint_address_and_relation_changes_merge(self):
        base = 'Definition pc := 0x10.\n\nLemma usage : realizes c.\nProof. exact walk. Qed.\n'
        ours = base.replace('realizes', 'rzb')
        theirs = base.replace('0x10', '0x20')
        merged, conflicts = merge_twin(ours, base, theirs)
        self.assertEqual(conflicts, 0)
        self.assertEqual(merged, ours.replace('0x10', '0x20'))

    def test_overlapping_changes_retain_all_three_sides(self):
        merged, conflicts = merge_twin('Check twin.\n', 'Check base.\n', 'Check target.\n')
        self.assertGreater(conflicts, 0)
        for text in ('<<<<<<<', '|||||||', '=======', '>>>>>>>', 'Check twin.', 'Check base.', 'Check target.'):
            self.assertIn(text, merged)


class SiblingTests(unittest.TestCase):
    def run_sibling(self, root, twin):
        """Run sibling with the reviewed rename old_helper -> new_helper, from p/h's twin BudgetWit/W.v
        (text TWIN, made from Reusable/YK09.v) to q/h: (the run, its output directory)."""
        harness(root, 'p', {
            'Reusable/YK09.v': 'From T.p.h.images Require Import Plain.\n'
                               'Definition old_helper (n : nat) := n.\nLemma k : old_helper 0x10 = 0x10.\n',
            'BudgetWit/W.v': twin})
        harness(root, 'q', {
            'Reusable/YK09.v': 'From T.q.h.images Require Import Plain.\n'
                               'Definition new_helper (n : nat) := n.\nLemma k : new_helper 0x20 = 0x20.\n'})
        renames, out = root / 'reviewed.json', root / 'out'
        renames.write_text(json.dumps({'renames': [{'from': 'old_helper', 'to': 'new_helper',
                                                    'reason': 'the target names it so', 'reviewed_by': 'reviewer'}]}))
        result = subprocess.run([sys.executable, '-B', '-m', 'tools.budgetwit', 'sibling', '--repo', str(root),
                                 '--unit', 'p/h', '--to-unit', 'q/h', '--renames', str(renames), '--files', 'W',
                                 '--out-dir', str(out)], cwd=REPO, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result, out

    def test_each_twin_line_whose_code_a_reviewed_rename_changes_is_listed(self):
        # A reviewed rename changes every occurrence in every twin: the run names each line of
        # the written twin whose code it changes. A comment is not code, and is not listed.
        with TemporaryDirectory() as directory:
            result, out = self.run_sibling(Path(directory), '(* made from Reusable/YK09.v: the walk *)\n'
                                           'From T.Proofs.p.h.lib.Reusable Require Import YK09.\n'
                                           'Lemma w : old_helper 0x10 = 0x10.\n(* old_helper steps once *)\n'
                                           'Definition v := old_helper.\n')
            twin = out / 'W.v'
            self.assertEqual(twin.read_text(), '(* made from Reusable/YK09.v: the walk *)\n'
                                               'From T.Proofs.q.h.lib.Reusable Require Import YK09.\n'
                                               'Lemma w : new_helper 0x20 = 0x20.\n(* new_helper steps once *)\n'
                                               'Definition v := new_helper.\n')
            self.assertEqual([line for line in result.stdout.splitlines() if ': reviewed rename ' in line],
                             [f'{twin}:3: reviewed rename old_helper -> new_helper',
                              f'{twin}:5: reviewed rename old_helper -> new_helper'])
            report = json.loads((out / 'budgetwit-retarget.json').read_text())
            self.assertEqual(report['reviewed_rename_lines'],
                             [{'file': 'W.v', 'line': 3, 'renames': [['old_helper', 'new_helper']]},
                              {'file': 'W.v', 'line': 5, 'renames': [['old_helper', 'new_helper']]}])

    def test_a_line_whose_string_alone_a_reviewed_rename_changes_is_listed(self):
        # Sibling renames in a string too, and in Rocq a string in code is code (an expected
        # output line, say): the line is listed although no code outside the string changes.
        with TemporaryDirectory() as directory:
            result, out = self.run_sibling(Path(directory), '(* made from Reusable/YK09.v: the walk *)\n'
                                           'From T.Proofs.p.h.lib.Reusable Require Import YK09.\n'
                                           'Definition expected := "old_helper 16"%string.\n')
            twin = out / 'W.v'
            self.assertEqual(twin.read_text().splitlines()[2], 'Definition expected := "new_helper 16"%string.')
            self.assertEqual([line for line in result.stdout.splitlines() if ': reviewed rename ' in line],
                             [f'{twin}:3: reviewed rename old_helper -> new_helper'])
            report = json.loads((out / 'budgetwit-retarget.json').read_text())
            self.assertEqual(report['reviewed_rename_lines'],
                             [{'file': 'W.v', 'line': 3, 'renames': [['old_helper', 'new_helper']]}])


class ReviewedRenameTests(unittest.TestCase):
    def check_policy(self, data, derived=None):
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'reviewed.json'
            path.write_text(json.dumps(data), encoding='utf8')
            return reviewed_renames(path, 'Check old_helper.', 'Check new_helper.',
                                   Rewriter(derived or {}, {}), derived or {})

    def test_reason_and_reviewer_are_required(self):
        with self.assertRaisesRegex(ValueError, 'reviewed_by'):
            self.check_policy({'renames': [{'from': 'old_helper', 'to': 'new_helper', 'reason': 'checked'}]})

    def test_a_reviewed_rename_is_preserved_in_the_report_metadata(self):
        row = {'from': 'old_helper', 'to': 'new_helper', 'reason': 'same target helper', 'reviewed_by': 'reviewer'}
        renames, metadata = self.check_policy({'renames': [row], 'manual_patches': ['manual-node.patch']})
        self.assertEqual(renames, {'old_helper': 'new_helper'})
        self.assertEqual(metadata['renames'], [row])
        self.assertEqual(metadata['manual_patches'], ['manual-node.patch'])

    def test_a_declaration_cannot_override_the_profile_budget_mapping(self):
        row = {'from': 'grant_ok', 'to': 'wrong_budget', 'reason': 'reviewed', 'reviewed_by': 'reviewer'}
        with self.assertRaisesRegex(ValueError, 'disagrees with the carrier profiles'):
            self.check_policy({'renames': [row]}, {'grant_ok': 'budget_ok'})


if __name__ == '__main__':
    unittest.main()
