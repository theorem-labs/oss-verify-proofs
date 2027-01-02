"""`image` on tiny unit trees, through the command line: no real unit is read."""
from datetime import date
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

# This file's declarations, which buck2/python/gen.py reads: what its tests need beyond their imports.
TEST_DATA = (
    "__main__.py",
    "about_check.py",
    "carriers.py",
    "census.py",
    "gen_v.py",
    "groups.py",
    "images.py",
    "pairs.py",
    "retarget.py",
    "rocqparse.py",
    "roots.py",
    "units.py",
)


REPO = Path(__file__).resolve().parents[2]
LIB = "T.Proofs.p.h.lib"
MODULES = {"plain": "Plain", "ubsan": "Ubsan", "asan": "Asan", "asan_ubsan": "AsanUbsan"}


def released(image, *lines):
    """A released file of the image's lane: it imports the image module."""
    return "\n".join((f"From T.p.h.images Require Import {MODULES[image]}.",) + lines) + "\n"


class ImageTree:
    """projects/p/h with the four images, its proof library and BudgetWit twins."""

    def __init__(self, files):
        self.directory = TemporaryDirectory()
        self.root = Path(self.directory.name)
        unit = self.root / "projects/p/h"
        self.lib = unit / "proofs/lib"
        self.lib.mkdir(parents=True)
        (self.lib / "dune").write_text(f"(include_subdirs qualified)\n(rocq.theory\n (name {LIB}))\n")
        (unit / "Images.v").write_text(
            "".join(f"Definition {name} : Image := mkImage {module}.M.loaded_segments "
                    f"{module}.M.init_pc {module}.M.phdrs.\n" for name, module in MODULES.items())
            + "".join(f"Lemma {name}_wf : image_wf {name}.  Proof. check_image_wf. Qed.\n" for name in MODULES))
        for relative, text in files.items():
            path = self.lib / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        self.out = self.root / "out"

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.directory.cleanup()

    def image(self, source, target, *args):
        command = [sys.executable, "-B", "-m", "tools.budgetwit", "image", "--repo", str(self.root),
                   "--unit", "p/h", "--from", source, "--to", target, "--out-dir", str(self.out), *args]
        return subprocess.run(command, cwd=REPO, capture_output=True, text=True)

    def twin(self, relative):
        return (self.out / relative).read_text()


class TwinDirectoryTests(unittest.TestCase):
    def test_asan_twins_move_from_aw_to_bw(self):
        with ImageTree({
            "A/X.v": released("asan", "Definition x : nat := 1."),
            "B/X.v": released("asan_ubsan", "Definition x : nat := 1."),
            "BudgetWit/AW/Y_w.v": f"From {LIB}.A Require Import X.\nDefinition y := x.\n",
            "BudgetWit/AW/Z_w.v": f"From {LIB}.BudgetWit.AW Require Import Y_w.\nDefinition z := y.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan", "--source-dir", str(tree.lib / "BudgetWit/AW"))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(f"From {LIB}.B Require Import X.", tree.twin("Y_w.v"))
            self.assertIn(f"From {LIB}.BudgetWit.BW Require Import Y_w.", tree.twin("Z_w.v"))

    def test_plain_twins_move_to_budgetwit_u_whatever_the_released_depth(self):
        with ImageTree({
            "Reusable/X.v": released("plain", "Definition x : nat := 1."),
            "U/Reusable/X.v": released("ubsan", "Definition x : nat := 1."),
            "BudgetWit/S.v": f"From {LIB}.Reusable Require Import X.\nDefinition s := x.\n",
            "BudgetWit/R.v": f"From {LIB}.BudgetWit Require Import S.\nDefinition r := s.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn(f"From {LIB}.U.Reusable Require Import X.", tree.twin("S.v"))
            self.assertIn(f"From {LIB}.BudgetWit.U Require Import S.", tree.twin("R.v"))

    def test_plain_source_is_budgetwit_without_the_other_images_twin_directories(self):
        with ImageTree({
            "Reusable/X.v": released("plain", "Definition x : nat := 1."),
            "U/Reusable/X.v": released("ubsan", "Definition x : nat := 1."),
            "A/X.v": released("asan", "Definition x : nat := 1."),
            "BudgetWit/S.v": f"From {LIB}.Reusable Require Import X.\nDefinition s := x.\n",
            "BudgetWit/AW/S_w.v": f"From {LIB}.A Require Import X.\nDefinition s := x.\n",
            "BudgetWit/U/S.v": f"From {LIB}.U.Reusable Require Import X.\nDefinition s := x.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(sorted(p.relative_to(tree.out).as_posix() for p in tree.out.rglob("*.v")), ["S.v"])
            self.assertIn(f"From {LIB}.U.Reusable Require Import X.", tree.twin("S.v"))

    def test_another_images_witness_top_beside_the_plain_twins_is_left_out(self):
        with ImageTree({
            "Reusable/X.v": released("plain", "Definition x : nat := 1."),
            "U/Reusable/X.v": released("ubsan", "Definition x : nat := 1."),
            "A/X.v": released("asan", "Definition x : nat := 1."),
            "BudgetWit/S.v": f"From {LIB}.Reusable Require Import X.\nDefinition s := x.\n",
            "BudgetWit/AW/S_w.v": f"From {LIB}.A Require Import X.\nDefinition s := x.\n",
            # curl/fuzz_fnmatch's BudgetWit/AsanWitness.v and AsanHaltsNV.v: the asan witness's tops.
            "BudgetWit/AsanWitness.v": f"From {LIB}.BudgetWit.AW Require Import S_w.\n"
                                       f"From {LIB}.A Require Import X.\nDefinition w := s.\n",
            "BudgetWit/AsanHaltsNV.v": f"From {LIB}.BudgetWit Require AsanWitness.\nDefinition h := 0.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(sorted(p.relative_to(tree.out).as_posix() for p in tree.out.rglob("*.v")), ["S.v"])
            self.assertIn("left out (another image's witness): AsanHaltsNV.v, AsanWitness.v", result.stdout)


class ImageNameTests(unittest.TestCase):
    def test_names_the_image_module_derives_from_the_image_move_with_it(self):
        with ImageTree({
            "A/X.v": released("asan", "Definition x : nat := 1."),
            "B/X.v": released("asan_ubsan", "Definition x : nat := 1."),
            "BudgetWit/AW/Y_w.v": f"From {LIB}.A Require Import X.\n"
                                  "Check T.p.h.Images.asan.\nCheck T.p.h.Images.asan_wf.\n"
                                  "Check T.p.h.Images.asan_ubsan.\nCheck T.p.h.Images.plain_wf.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("Y_w.v"), f"From {LIB}.B Require Import X.\n"
                             "Check T.p.h.Images.asan_ubsan.\nCheck T.p.h.Images.asan_ubsan_wf.\n"
                             "Check T.p.h.Images.asan_ubsan.\nCheck T.p.h.Images.plain_wf.\n")


class PairingTests(unittest.TestCase):
    def test_a_lane_files_pair_with_the_y_files_of_a_renamed_folder(self):
        with ImageTree({
            # AB12 imports no image: its counterpart comes from the A -> AU map the image files give.
            "A/AB12.v": "Definition n : nat := 0x30.\n",
            "AU/YB12.v": "Definition n : nat := 0x40.\n",
            "A/AB13.v": released("asan", f"From {LIB}.A Require Import AB12.", "Definition t : nat := 0x10."),
            "AU/YB13.v": released("asan_ubsan", f"From {LIB}.AU Require Import YB12.", "Definition t : nat := 0x20."),
            "A/AWalk.v": released("asan", f"From {LIB}.A Require Import AB13.", "Definition k := AB13.t."),
            "AU/AWalk.v": released("asan_ubsan", f"From {LIB}.AU Require Import YB13.", "Definition k := YB13.t."),
            "BudgetWit/AW/AB13_w.v": f"(* made from A/AB13.v *)\nFrom {LIB}.A Require Import AB12 AB13 AWalk.\n"
                                     "Definition w := AB13.t + n + k + 0x10 + 0x30.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("AB13_w.v"), f"(* made from A/AB13.v *)\nFrom {LIB}.AU Require Import YB12 YB13 AWalk.\n"
                                                   "Definition w := YB13.t + n + k + 0x20 + 0x40.\n")

    def test_flat_y_files_pair_with_u_files(self):
        with ImageTree({
            "YH04.v": released("plain", "Definition h : nat := 0x10."),
            "UH04.v": released("ubsan", "Definition h : nat := 0x20."),
            "BudgetWit/S.v": f"From {LIB} Require Import YH04.\nDefinition s := YH04.h + 0x10.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("S.v"), f"From {LIB} Require Import UH04.\nDefinition s := UH04.h + 0x20.\n")

    def test_plain_files_pair_with_the_x_u_files_of_a_ubsan_lane_that_names_them_so(self):
        with ImageTree({
            # jsoncons/fuzz_json_cursor's U/Pm10Exit_u.v for Pm10Exit.v; its Nodes.v is both builds'.
            "Nodes.v": "Definition n : nat := 1.\n",
            "Exit.v": released("plain", "Definition e : nat := 0x10."),
            "U/Exit_u.v": released("ubsan", "Definition e : nat := 0x20."),
            "Stdio.v": released("plain", f"From {LIB} Require Import Exit.", "Definition w : nat := Exit.e + 0x30."),
            "U/Stdio_u.v": released("ubsan", f"From {LIB}.U Require Import Exit_u.", "Definition w : nat := Exit_u.e + 0x40."),
            "BudgetWit/StdioB.v": f"From {LIB} Require Import Nodes.\nFrom {LIB} Require Import Exit Stdio.\n"
                                  f"Definition b := n + Exit.e + {LIB}.Stdio.w + 0x10 + 0x30.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("StdioB.v"), f"From {LIB} Require Import Nodes.\nFrom {LIB}.U Require Import Exit_u Stdio_u.\n"
                                                    f"Definition b := n + Exit_u.e + {LIB}.U.Stdio_u.w + 0x20 + 0x40.\n")

    def test_a_basename_the_ubsan_lane_keeps_wins_over_its_x_u_file(self):
        with ImageTree({
            # simdjson/fuzz_ondemand's P/Od_pstr.v and P/Od_pstr_u.v: each has the U file of its own name.
            "P/Od.v": released("plain", f"From {LIB}.P Require Import Od_u.", "Definition o : nat := u + 0x10."),
            "P/Od_u.v": released("plain", "Definition u : nat := 0x30."),
            "U/Od.v": released("ubsan", f"From {LIB}.U Require Import Od_u.", "Definition o : nat := u + 0x20."),
            "U/Od_u.v": released("ubsan", "Definition u : nat := 0x40."),
            "BudgetWit/S.v": f"From {LIB}.P Require Import Od.\nDefinition s := o + 0x10 + 0x30.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("S.v"), f"From {LIB}.U Require Import Od.\nDefinition s := o + 0x20 + 0x40.\n")

    def test_two_x_u_counterparts_are_refused(self):
        with ImageTree({
            "Exit.v": released("plain", "Definition e : nat := 0x10."),
            "U/Exit_u.v": released("ubsan", "Definition e : nat := 0x20."),
            "U/R/Exit_u.v": released("ubsan", "Definition e : nat := 0x20."),
            "BudgetWit/ExitB.v": f"From {LIB} Require Import Exit.\nDefinition b := e + 0x10.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("/Exit.v: expected one corresponding ubsan source; found 2", result.stderr)
            self.assertFalse(tree.out.exists())

    def test_the_lane_prefixes_the_caller_gives_pair_a_flat_lanes_renamed_files(self):
        with ImageTree({
            # jsoncons/fuzz_ubjson_encoder's flat ubsan lane has Eu0Exit.v for the plain Es0Exit.v,
            # jsoncons/fuzz_ubjson_parser_max's Ju0 files for its Js0 files.
            "Es0Exit.v": released("plain", "Definition e : nat := 0x10."),
            "Eu0Exit.v": released("ubsan", "Definition e : nat := 0x20."),
            "Js0Read.v": released("plain", "Definition r : nat := 0x30."),
            "Ju0Read.v": released("ubsan", "Definition r : nat := 0x40."),
            "BudgetWit/Es0ExitB.v": f"From {LIB} Require Import Es0Exit Js0Read.\nDefinition b := Es0Exit.e + r + 0x10 + 0x30.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("/Es0Exit.v: expected one corresponding ubsan source; found 0", result.stderr)
            self.assertFalse(tree.out.exists())
            result = tree.image("plain", "ubsan", "--lane-prefix", "Es0=Eu0", "--lane-prefix", "Js0=Ju0")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("Es0ExitB.v"), f"From {LIB} Require Import Eu0Exit Ju0Read.\n"
                                                      "Definition b := Eu0Exit.e + r + 0x20 + 0x40.\n")

    def test_a_command_of_shared_and_lane_modules_is_split_as_the_ubsan_lane_splits_it(self):
        # jsoncons/fuzz_json_cursor's Pm10Exit.v:10 imports the shared Frame and the lane's Pm10StdioDefs in one
        # command; U/Pm10Exit_u.v has `From lib Require Import ... Frame. From lib.U Require Import Pm10StdioDefs_u ...`.
        files = {
            "Nodes.v": "Definition n : nat := 1.\n",
            "Exit.v": released("plain", "Definition e : nat := 0x10."),
            "U/Exit_u.v": released("ubsan", "Definition e : nat := 0x20."),
            "Stdio.v": released("plain", f"From {LIB} Require Import\n  Nodes Exit.", "Definition w : nat := n + e + 0x30."),
            "BudgetWit/StdioB.v": f"From {LIB} Require Import Exit Nodes\n  Stdio.\nDefinition b := n + e + w + 0x10 + 0x30.\n",
        }
        with ImageTree(dict(files, **{"U/Stdio_u.v": released(
                "ubsan", f"From {LIB} Require Import Nodes. From {LIB}.U Require Import Exit_u.",
                "Definition w : nat := n + e + 0x40.")})) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            # Each run of modules that go to one directory is one command, in the order they were imported.
            self.assertEqual(tree.twin("StdioB.v"), f"From {LIB}.U Require Import Exit_u. From {LIB} Require Import Nodes.\n"
                                                    f"  From {LIB}.U Require Import Stdio_u.\n"
                                                    "Definition b := n + e + w + 0x20 + 0x40.\n")
        # A ubsan file that imports them in another order is not this rewrite of its plain file.
        with ImageTree(dict(files, **{"U/Stdio_u.v": released(
                "ubsan", f"From {LIB}.U Require Import Exit_u. From {LIB} Require Import Nodes.",
                "Definition w : nat := n + e + 0x40.")})) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("/Stdio.v:2: difference is not address-only against", result.stderr)
            self.assertFalse(tree.out.exists())

    # jsoncons/fuzz_ubjson_encoder: Es0Exit.v imports Es0_code_r1ff24_20000 where Eu0Exit.v imports
    # Eu0_code_r20174_21000, files named by addresses that move between the builds.
    CODE = {
        "Nodes.v": "Definition n : nat := 1.\n",
        "Es0_code_r1ff24_20000.v": released("plain", "Definition c : nat := 0x1ff24."),
        "Eu0_code_r20174_21000.v": released("ubsan", "Definition c : nat := 0x20174."),
        "Es0Stdio.v": released("plain", "Definition s : nat := 0x30."),
        "Eu0Stdio.v": released("ubsan", "Definition s : nat := 0x40."),
        "Es0Exit.v": released("plain", f"From {LIB} Require Import Nodes Es0Stdio Es0_code_r1ff24_20000.",
                              "Definition e : nat := c + s + 0x10."),
        "Eu0Exit.v": released("ubsan", f"From {LIB} Require Import Nodes Eu0Stdio Eu0_code_r20174_21000.",
                              "Definition e : nat := c + s + 0x20."),
        "BudgetWit/Es0ExitB.v": f"From {LIB} Require Import Es0Exit Es0_code_r1ff24_20000.\n"
                                "Definition b := e + Es0_code_r1ff24_20000.c + 0x10 + 0x1ff24.\n",
    }

    def test_a_file_no_name_pairs_pairs_by_its_place_in_the_import_lists_of_paired_files(self):
        with ImageTree(dict(self.CODE, **{
            "Es0Usage.v": released("plain", f"From {LIB} Require Import Es0Stdio Es0_code_r1ff24_20000.", "Definition u := c."),
            "Eu0Usage.v": released("ubsan", f"From {LIB} Require Import Eu0Stdio Eu0_code_r20174_21000.", "Definition u := c."),
        })) as tree:
            result = tree.image("plain", "ubsan", "--lane-prefix", "Es0=Eu0")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("Es0ExitB.v"), f"From {LIB} Require Import Eu0Exit Eu0_code_r20174_21000.\n"
                                                      "Definition b := e + Eu0_code_r20174_21000.c + 0x20 + 0x20174.\n")

    def test_a_place_in_the_import_lists_that_not_every_paired_importer_gives_is_refused(self):
        refused = "/Es0_code_r1ff24_20000.v: expected one corresponding ubsan source; found 0: no ubsan lane module is named "
        for files, because in (
                # jsoncons/fuzz_ubjson_encoder's Es0Startup4.v and Eu0Startup4.v: the lists differ in other places too.
                ({"Es0Usage.v": released("plain", f"From {LIB} Require Import Es0_code_r1ff24_20000 Nodes.", "Definition u := c."),
                  "Eu0Usage.v": released("ubsan", f"From {LIB} Require Import Eu0_code_r20174_21000.", "Definition u := c.")},
                 "Es0Exit.v against Eu0Exit.v names Eu0_code_r20174_21000.v; "
                 "Es0Usage.v against Eu0Usage.v: 3 imports against 2"),
                ({"Eu0_code_r20000_21000.v": released("ubsan", "Definition c : nat := 0x20000."),
                  "Es0Usage.v": released("plain", f"From {LIB} Require Import Es0_code_r1ff24_20000.", "Definition u := c."),
                  "Eu0Usage.v": released("ubsan", f"From {LIB} Require Import Eu0_code_r20000_21000.", "Definition u := c.")},
                 "Es0Exit.v against Eu0Exit.v names Eu0_code_r20174_21000.v; "
                 "Es0Usage.v against Eu0Usage.v names Eu0_code_r20000_21000.v"),
                # Es0LibMainRet.v imports Es0_code_r20000_21000 where Eu0LibMainRet.v imports Eu0_code_r20174_21000.
                ({"Es0_code_r20000_21000.v": released("plain", "Definition c : nat := 0x20000."),
                  "Es0Usage.v": released("plain", f"From {LIB} Require Import Es0_code_r20000_21000.", "Definition u := c."),
                  "Eu0Usage.v": released("ubsan", f"From {LIB} Require Import Eu0_code_r20174_21000.", "Definition u := c.")},
                 "Es0Exit.v against Eu0Exit.v names Eu0_code_r20174_21000.v, which they name for Es0_code_r20000_21000.v too"),
                ({"Es0Exit.v": released("plain", f"From {LIB} Require Import Nodes Es0_code_r1ff24_20000 Es0Stdio.",
                                        "Definition e : nat := c + s + 0x10.")},
                 "Es0Exit.v against Eu0Exit.v: 2 places differ")):
            with self.subTest(because=because), ImageTree(dict(self.CODE, **files)) as tree:
                result = tree.image("plain", "ubsan", "--lane-prefix", "Es0=Eu0")
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(refused + "Es0_code_r1ff24_20000, Eu0_code_r1ff24_20000 or Es0_code_r1ff24_20000_u, "
                              "and the released import lists of the pairs that import it name none: " + because + "\n",
                              result.stderr)
                self.assertFalse(tree.out.exists())

    def test_two_counterparts_by_two_layouts_are_refused(self):
        with ImageTree({
            "A/AB13.v": released("asan", "Definition t : nat := 0x10."),
            "B/AB13.v": released("asan_ubsan", "Definition t : nat := 0x20."),
            "B/YB13.v": released("asan_ubsan", "Definition t : nat := 0x20."),
            "BudgetWit/AW/AB13_w.v": f"From {LIB}.A Require Import AB13.\nDefinition w := t.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("expected one corresponding asan_ubsan source; found 2", result.stderr)

    def test_a_twin_is_checked_against_the_released_file_it_is_made_from(self):
        with ImageTree({
            "A/Q.v": released("asan", "Definition q : nat := 0x10."),
            "B/Q.v": released("asan_ubsan", "Definition q : nat := 0x20."),
            "A/X.v": released("asan", "Definition x : nat := 0x10.", "Definition y : nat := 0x50."),
            "B/X.v": released("asan_ubsan", "Definition x : nat := 0x20.", "Definition y : nat := 0x60."),
            # X_w copies X's y without importing X: only its provenance names its owner.
            "BudgetWit/AW/X_w.v": "(* Modified by Theorem Labs, 2026-11: made from A/X.v for the ASan run at the 16 GiB limit"
                                  " (lib/BudgetWit/AW). *)\n"
                                  f"From {LIB}.A Require Import Q.\nDefinition y : nat := 0x50.\nDefinition w := q + 0x10.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Definition y : nat := 0x60.\nDefinition w := q + 0x20.\n", tree.twin("X_w.v"))

    def test_a_prose_provenance_line_names_files_to_check_and_does_not_refuse(self):
        with ImageTree({
            "A/X.v": released("asan", "Definition y : nat := 0x50."),
            "B/X.v": released("asan_ubsan", "Definition y : nat := 0x60."),
            # libdiginet/fuzz_codec's AW/Rzb_w.v: a made-from list that is a sentence, not a file list.
            "BudgetWit/AW/Rzb_w.v": "(* Modified by Theorem Labs, 2026-11: made from this unit's A/X.v as libreac/"
                                    "fuzz_identity's lib/BudgetWit/Rzb.v is made from that unit's A/X.v: the code is"
                                    " identity's Rzb.v cut. *)\nDefinition y : nat := 0x50.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Definition y : nat := 0x60.\n", tree.twin("Rzb_w.v"))


class LaneTests(unittest.TestCase):
    def test_a_module_holding_several_images_does_not_make_its_importers_shared(self):
        with ImageTree({
            # libreac/fuzz_decode's Reusable/YImgTop.v: one file for the asan and asan_ubsan images.
            "Reusable/YImgTop.v": "From T.p.h.images Require Asan AsanUbsan.\nDefinition IMG_TOP : nat := 7.\n",
            "A/AB1v.v": released("asan", "Definition v : nat := 0x10."),
            "B/YB1v.v": released("asan_ubsan", "Definition v : nat := 0x20."),
            "A/AF0x.v": f"From {LIB}.Reusable Require Import YImgTop.\nFrom {LIB}.A Require Import AB1v.\n"
                        "Definition f : nat := v + IMG_TOP + 0x30.\n",
            "B/YF0x.v": f"From {LIB}.Reusable Require Import YImgTop.\nFrom {LIB}.B Require Import YB1v.\n"
                        "Definition f : nat := v + IMG_TOP + 0x40.\n",
            "BudgetWit/AW/F_w.v": f"From {LIB}.A Require Import AF0x.\nDefinition w := f + 0x30.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("F_w.v"), f"From {LIB}.B Require Import YF0x.\nDefinition w := f + 0x40.\n")

    def test_a_module_of_the_source_image_and_another_but_not_the_target_is_refused(self):
        with ImageTree({
            # libreac/fuzz_boxreg's A/ACfl.v: an asan walk whose program model also imports plain modules.
            "Img0.v": released("plain", "Definition i : nat := 1."),
            "A/BoxImg.v": released("asan", "Definition b : nat := 0x10."),
            "B/BoxImg.v": released("asan_ubsan", "Definition b : nat := 0x20."),
            "A/ACfl.v": f"From {LIB} Require Import Img0.\nFrom {LIB}.A Require Import BoxImg.\nDefinition c := i + b.\n",
            "B/ACfl.v": f"From {LIB}.B Require Import BoxImg.\nDefinition c := b.\n",
            "BudgetWit/AW/C_w.v": f"From {LIB}.A Require Import ACfl.\nDefinition w := c.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("A/ACfl.v:1: referenced source module depends on images ['asan', 'plain']", result.stderr)


class CodeComparisonTests(unittest.TestCase):
    QR = {"A/Q.v": released("asan", "Definition q : nat := 1."), "B/Q.v": released("asan_ubsan", "Definition q : nat := 1."),
          "A/R.v": released("asan", "Definition r : nat := 1."), "B/R.v": released("asan_ubsan", "Definition r : nat := 1.")}

    def test_comments_and_line_breaks_are_not_compared_and_the_run_names_the_comments_it_keeps(self):
        with ImageTree(dict(self.QR, **{
            "A/X.v": "(* Copyright *)\n(* Modified by Theorem Labs: copied from proofs/cgif/lib/A/X.v. *)\n"
                     f"From T.p.h.images Require Import Asan.\nFrom {LIB}.A Require Import Q.\n"
                     f"From {LIB}.A Require Import\n  R.\nDefinition x : nat := 0x10. (* asan's x *)\n",
            "B/X.v": "(* Copyright *)\n(* Modified by Theorem Labs: copied from proofs/cgif/lib/A/X.v. *)\n"
                     "(* Modified by Theorem Labs: derived from lib/A/X.v by derive_y.py. *)\n"
                     f"From T.p.h.images Require Import AsanUbsan.\n"
                     f"From {LIB}.B Require Import Q. From {LIB}.B Require Import R.\n"
                     "Definition x : nat := 0x20. (* asan-ubsan's x *)\n",
            "BudgetWit/AW/X_w.v": "(* Modified by Theorem Labs, 2026-11: made from A/X.v for the ASan run (lib/BudgetWit/AW). *)\n"
                                  "(* gate: x (0x10) reads [1] *)\n"
                                  f"From {LIB}.A Require Import Q R.\nDefinition x : nat := 0x10.\n",
        })) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("X_w.v"),
                             "(* Copyright *)\n(* Modified by Theorem Labs: copied from proofs/cgif/lib/A/X.v. *)\n"
                             "(* Modified by Theorem Labs: derived from lib/A/X.v by derive_y.py. *)\n"
                             f"(* Modified by Theorem Labs, {date.today():%Y-%m}: made from B/X.v for the asan_ubsan "
                             "build, by tools/budgetwit image from BudgetWit/AW/X_w.v. *)\n"
                             "(* gate: x (0x10) reads [1] *)\n"
                             f"From {LIB}.B Require Import Q R.\nDefinition x : nat := 0x20.\n")
            self.assertIn("1 comment lines not mapped", result.stdout)
            self.assertIn(f"{tree.out / 'X_w.v'}:5: comment not mapped (a source address): (* gate: x (0x10)",
                          result.stdout)

    def test_comment_flags_name_the_image_and_its_twin_directory_not_the_runtime(self):
        comments = {"(* knock: the X2 (asan.module_dtor) call is skipped *)": False,
                    "(* at most the ASan target limit; ASan's fprintf *)": False,
                    "(* the asan-ubsan image's measurement; the ASan+UBSan build *)": False,
                    "(* files of [lib/BudgetWit/AW] are the released walk files *)": True,
                    "(* MEASUREMENT for knock (fuzz_knock.asan sha256 61768cf4739b) *)": True,
                    "(* addresses moved to libreac/fuzz_knock's ASan build *)": True,
                    "(* knock asan ofl_head is not an instance *)": True}
        with ImageTree(dict(self.QR, **{
            "BudgetWit/AW/X_w.v": f"From {LIB}.A Require Import Q.\n" + "".join(f"{c}\n" for c in comments),
        })) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            for line, (comment, flagged) in enumerate(comments.items(), 2):
                with self.subTest(comment=comment):
                    self.assertEqual(f"{tree.out / 'X_w.v'}:{line}: comment not mapped" in result.stdout, flagged,
                                     result.stdout)

    def test_a_code_difference_is_still_refused(self):
        for target in ("Definition x : nat := S 0x20.", "Definition x : nat := 0x20. Check Q. q."):
            with self.subTest(target=target), ImageTree(dict(self.QR, **{
                "A/X.v": released("asan", f"From {LIB}.A Require Import Q.", "Definition x : nat := 0x10. Check Q.q."),
                "B/X.v": released("asan_ubsan", f"From {LIB}.B Require Import Q.", target),
                "BudgetWit/AW/X_w.v": f"From {LIB}.A Require Import X.\nDefinition w := x.\n",
            })) as tree:
                result = tree.image("asan", "asan_ubsan")
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn("A/X.v:3: difference is not address-only against", result.stderr)

    def test_a_number_spelled_in_hex_on_one_side_and_decimal_on_the_other_is_one_number(self):
        # curl/fuzz_fnmatch: A/AF0m.v:227 has (0xca040, 0x8) where AU/YF0m.v:227 has (0xca080, 8).
        files = {"A/X.v": released("asan", "Definition l : list (Z * Z) := [(0x10, 0x8)]."),
                 "BudgetWit/AW/X_w.v": f"From {LIB}.A Require Import X.\nDefinition w := (0x10, 0x8).\n"}
        for target, twin in (("[(0x20, 8)]", "(0x20, 0x8)"), ("[(0x20, 9)]", None), ("[(0x20, 8); (0x8, 0x9)]", None)):
            with self.subTest(target=target), ImageTree(dict(files, **{
                "B/X.v": released("asan_ubsan", f"Definition l : list (Z * Z) := {target}."),
            })) as tree:
                if target.endswith("0x9)]"):
                    (tree.lib / "A/X.v").write_text(released("asan", "Definition l : list (Z * Z) := [(0x10, 0x8); (0x8, 0x8)]."))
                result = tree.image("asan", "asan_ubsan")
                if twin is None:
                    self.assertEqual(result.returncode, 1, result.stderr)
                    continue
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(tree.twin("X_w.v"), f"From {LIB}.B Require Import X.\nDefinition w := {twin}.\n")


class DecimalRenameTests(unittest.TestCase):
    FILES = {
        "A/AB12.v": "Definition TFIB_TEXT_N : nat := 106097.\nDefinition KEEP : nat := 64.\n",
        "B/AB12.v": "Definition TFIB_TEXT_N : nat := 106338.\nDefinition KEEP : nat := 64.\n",
        "A/AB13.v": released("asan", "From T.Proofs.p.h.lib.A Require Import AB12.", "Definition t : nat := 0x10."),
        "B/AB13.v": released("asan_ubsan", "From T.Proofs.p.h.lib.B Require Import AB12.", "Definition t : nat := 0x20."),
        "BudgetWit/AW/AB13_w.v": f"From {LIB}.A Require Import AB12 AB13.\n"
                                 "Lemma n : TFIB_TEXT_N = 106097 /\\ KEEP = 64 /\\ t = 0x10.\n",
    }

    def renames(self, tree, *rows):
        path = tree.root / "renames.json"
        path.write_text(json.dumps({"renames": [{"from": a, "to": b, "reason": "the .text size of the image",
                                                 "reviewed_by": "test"} for a, b in rows]}))
        return str(path)

    def test_a_reviewed_decimal_rename_relocates_and_nothing_else_does(self):
        with ImageTree(self.FILES) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("A/AB12.v:1: difference is not address-only", result.stderr)
            result = tree.image("asan", "asan_ubsan", "--renames", self.renames(tree, ("106097", "106338")))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("AB13_w.v"), f"From {LIB}.B Require Import AB12 AB13.\n"
                                                   "Lemma n : TFIB_TEXT_N = 106338 /\\ KEEP = 64 /\\ t = 0x20.\n")

    def test_a_rename_must_be_present_on_both_sides_and_leaves_any_other_change_refused(self):
        with ImageTree(self.FILES) as tree:
            for rows, message in ((["106097", "106338"], ["KEEP", "TFIB_TEXT_N"]), "A/AB12.v:2: difference is not address-only"), \
                                 ((["106097", "106338"], ["64", "66"]), "not present in the corresponding"), \
                                 ((["106097", "106338"], ["65", "64"]), "not present in the corresponding"):
                with self.subTest(rows=rows):
                    result = tree.image("asan", "asan_ubsan", "--renames", self.renames(tree, *rows))
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(message, result.stderr)

    def test_a_rename_on_neither_side_of_a_run_over_some_twins_is_listed_unused(self):
        # a unit's full renames file on a run over one twin (decode's "857 -> 845")
        with ImageTree(self.FILES) as tree:
            result = tree.image("asan", "asan_ubsan", "--renames",
                                self.renames(tree, ("857", "845"), ("106097", "106338")))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("1 reviewed renames unused (in no selected pair): 857 -> 845", result.stdout)
            self.assertIn("TFIB_TEXT_N = 106338", tree.twin("AB13_w.v"))

    def test_a_reviewed_decimal_is_renamed_in_code_and_not_in_comments(self):
        # fnmatch's BW/AB05_w.v:4, a licence line: "136503 words" became "136519"
        files = dict(self.FILES)
        files["BudgetWit/AW/AB13_w.v"] = ("(* Modified: the table has 106097 words. *)\n" + files["BudgetWit/AW/AB13_w.v"]
                                          + 'Definition s := "106097". (* 106097 *)\n')
        with ImageTree(files) as tree:
            result = tree.image("asan", "asan_ubsan", "--renames", self.renames(tree, ("106097", "106338")))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("AB13_w.v"), "(* Modified: the table has 106097 words. *)\n"
                                                   f"From {LIB}.B Require Import AB12 AB13.\n"
                                                   "Lemma n : TFIB_TEXT_N = 106338 /\\ KEEP = 64 /\\ t = 0x20.\n"
                                                   'Definition s := "106097". (* 106097 *)\n')

    def test_each_twin_line_a_reviewed_rename_changes_is_listed(self):
        # A short decimal that a twin also uses for another reason, in a (* HAND: grant *)
        # obligation, changes there too: the run names each line of the written twin it changes.
        files = dict(self.FILES)
        files["A/AB13.v"] = "(* Copyright 2026 Anthropic PBC *)\n" + files["A/AB13.v"]
        files["B/AB13.v"] = ("(* Copyright 2026 Anthropic PBC *)\n(* Read from: fuzz_x.asan-ubsan sha256 bbbb *)\n"
                             + files["B/AB13.v"])
        files["BudgetWit/AW/AB13_w.v"] = ("(* Copyright 2026 Anthropic PBC *)\n(* Modified by Theorem Labs, 2026-11: made "
                                          "from A/AB13.v for the ASan run (lib/BudgetWit/AW). *)\n"
                                          + files["BudgetWit/AW/AB13_w.v"]
                                          + "(* HAND: grant for the 106097-word table *)\n"
                                          "Definition g : nat := 106097. (* 106097 *)\n")
        with ImageTree(files) as tree:
            result = tree.image("asan", "asan_ubsan", "--renames", self.renames(tree, ("106097", "106338")))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("AB13_w.v"),
                             "(* Copyright 2026 Anthropic PBC *)\n"
                             f"(* Modified by Theorem Labs, {date.today():%Y-%m}: made from B/AB13.v for the asan_ubsan "
                             "build, by tools/budgetwit image from BudgetWit/AW/AB13_w.v. *)\n"
                             "(* Read from: fuzz_x.asan-ubsan sha256 bbbb *)\n"
                             f"From {LIB}.B Require Import AB12 AB13.\n"
                             "Lemma n : TFIB_TEXT_N = 106338 /\\ KEEP = 64 /\\ t = 0x20.\n"
                             "(* HAND: grant for the 106097-word table *)\n"
                             "Definition g : nat := 106338. (* 106097 *)\n")
            twin = tree.out / "AB13_w.v"
            self.assertEqual([line for line in result.stdout.splitlines() if ": reviewed rename " in line],
                             [f"{twin}:5: reviewed rename 106097 -> 106338", f"{twin}:7: reviewed rename 106097 -> 106338"])

    def test_a_carrier_profile_rename_is_refused_as_image_mode_takes_none(self):
        # sibling checks such a rename against the carrier profiles; image mode reads none
        with ImageTree(self.FILES) as tree:
            for row in (("grant_ok", "budget_ok"), ("YK15.grant_ok_instr", "YK15.budget_ok_instr"),
                        ("budget_ok_exit", "grant_ok_exit"), ("AllocMode", "Mode")):
                with self.subTest(row=row):
                    result = tree.image("asan", "asan_ubsan", "--renames", self.renames(tree, ("106097", "106338"), row))
                    self.assertEqual(result.returncode, 1, result.stderr)
                    self.assertIn(f"{row[0]} -> {row[1]} renames a carrier-profile name; image mode reads no carrier "
                                  "profile and takes no carrier-profile rename", result.stderr)
                    self.assertNotIn("disagrees with the carrier profiles", result.stderr)
                    self.assertFalse(tree.out.exists())

    def test_a_reviewed_identifier_rename_of_the_lineage_is_taken(self):
        # cgif/cgif_rgb_fuzzer: YH04.v:10 src2segs against UH04.v:9 ubs2segs
        files = {"YH04.v": released("plain", "Definition src2segs : nat := 0x10."),
                 "UH04.v": released("ubsan", "Definition ubs2segs : nat := 0x20."),
                 "BudgetWit/S.v": f"From {LIB} Require Import YH04.\nDefinition s := YH04.src2segs + 0x10. (* src2segs *)\n"}
        with ImageTree(files) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("YH04.v:2: difference is not address-only", result.stderr)
            result = tree.image("plain", "ubsan", "--renames", self.renames(tree, ("src2segs", "ubs2segs")))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("S.v"), f"From {LIB} Require Import UH04.\nDefinition s := UH04.ubs2segs + 0x20. "
                                               "(* src2segs *)\n")


class HeaderTests(unittest.TestCase):
    """A twin's header is that of what it now is (the rule of the fnmatch pilot's review/fixhdr.py)."""
    MADE = "(* Modified by Theorem Labs, 2026-11: made from {} for the ASan run at the 16 GiB limit (lib/BudgetWit/AW). *)"
    CUT = "(* Theorem Labs, 2026-11: cut to the declarations the usage path at 16 GiB uses. *)"

    def line(self, made, twin):
        return (f"(* Modified by Theorem Labs, {date.today():%Y-%m}: made from {made} for the asan_ubsan build, "
                f"by tools/budgetwit image from BudgetWit/AW/{twin}. *)")

    def test_a_twin_takes_the_target_files_header_and_one_line_saying_how_it_was_made(self):
        a_header = ("(* Copyright 2026 Anthropic PBC *)\n(* Modified by Theorem Labs, 2026-10: ported to rc.2. *)\n"
                    "(* Read from: fuzz_x.asan (p/h asan) sha256 aaaa *)\n")
        b_header = ("(* Copyright 2026 Anthropic PBC *)\n(* Modified by Theorem Labs, 2026-10: ported to release 2026.10.0. *)\n"
                    "(* Modified by Theorem Labs, 2026-10: derived from lib/A/AB01.v by derive_y.py. *)\n"
                    "(* Read from: fuzz_x.asan-ubsan (p/h asan-ubsan) sha256 bbbb *)\n")
        with ImageTree({
            "A/AB01.v": a_header + released("asan", "Definition s : nat := 0x10."),
            "B/YB01.v": b_header + released("asan_ubsan", "Definition s : nat := 0x20."),
            "Reusable/YA0c.v": "(* Copyright 2026 Anthropic PBC *)\n(* Modified by Theorem Labs, 2026-10: copied. *)\n"
                               "Definition c : nat := 1.\n",
            "BudgetWit/AW/AB01_w.v": a_header + self.MADE.format("A/AB01.v") + "\n" + self.CUT + "\n"
                                     "Definition s : nat := 0x10.\n",
            "BudgetWit/AW/YA0c_w.v": "(* Copyright 2026 Anthropic PBC *)\n(* Modified by Theorem Labs, 2026-10: copied. *)\n"
                                     + self.MADE.format("Reusable/YA0c.v") + "\n" + self.CUT + "\nDefinition c : nat := 1.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("AB01_w.v"),
                             "(* Copyright 2026 Anthropic PBC *)\n(* Modified by Theorem Labs, 2026-10: ported to release "
                             "2026.10.0. *)\n(* Modified by Theorem Labs, 2026-10: derived from lib/A/AB01.v by derive_y.py. *)\n"
                             + self.line("B/YB01.v", "AB01_w.v") + "\n"
                             "(* Read from: fuzz_x.asan-ubsan (p/h asan-ubsan) sha256 bbbb *)\n" + self.CUT + "\n"
                             "Definition s : nat := 0x20.\n")
            self.assertEqual(tree.twin("YA0c_w.v"),
                             "(* Copyright 2026 Anthropic PBC *)\n(* Modified by Theorem Labs, 2026-10: copied. *)\n"
                             + self.line("Reusable/YA0c.v", "YA0c_w.v") + "\n" + self.CUT + "\nDefinition c : nat := 1.\n")
            self.assertIn("0 comment lines not mapped", result.stdout)

    def test_a_released_line_the_twin_restates_with_its_twins_names_keeps_its_place(self):
        # fnmatch's AB1l_w.v: the AU line says YA0e.lv where the AW twin says YA0e_w.lv
        kit = "(* Modified by Theorem Labs, 2026-11-02: may-fail kit: startup_live (YA0e.lv of the plan). *)\n"
        with ImageTree({
            "A/AB1l.v": "(* Copyright 2026 Anthropic PBC *)\n" + kit + released("asan", "Definition s : nat := 0x10."),
            "B/YB1l.v": "(* Copyright 2026 Anthropic PBC *)\n" + kit + released("asan_ubsan", "Definition s : nat := 0x20."),
            "BudgetWit/AW/AB1l_w.v": "(* Copyright 2026 Anthropic PBC *)\n" + self.MADE.format("A/AB1l.v") + "\n"
                                     + kit.replace("YA0e.lv", "YA0e_w.lv") + "Definition s : nat := 0x10.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("AB1l_w.v"),
                             "(* Copyright 2026 Anthropic PBC *)\n" + kit.replace("YA0e.lv", "YA0e_w.lv")
                             + self.line("B/YB1l.v", "AB1l_w.v") + "\nDefinition s : nat := 0x20.\n")


class ExportWrapperTests(unittest.TestCase):
    def test_a_one_line_require_export_wrapper_is_the_module_it_exports(self):
        with ImageTree({
            "Reusable/YK02.v": "Definition k : nat := 3.\nLemma k3 : k = 3.\nProof. reflexivity. Qed.\n",
            "U/Reusable/YK02.v": f"From {LIB}.Reusable Require Export YK02.\n",
            "Reusable/YN3e.v": released("plain", f"From {LIB}.Reusable Require Import YK02.",
                                        f"Definition s : nat := {LIB}.Reusable.YK02.k + 0x10."),
            "U/Reusable/YN3e.v": released("ubsan", f"From {LIB}.U.Reusable Require Import YK02.",
                                          f"Definition s : nat := {LIB}.Reusable.YK02.k + 0x20."),
            "BudgetWit/StartB.v": f"From {LIB}.Reusable Require Import YK02 YN3e.\n"
                                  f"Definition b := s + {LIB}.Reusable.YK02.k + 0x10.\n",
        }) as tree:
            result = tree.image("plain", "ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(tree.twin("StartB.v"), f"From {LIB}.U.Reusable Require Import YK02 YN3e.\n"
                                                    f"Definition b := s + {LIB}.Reusable.YK02.k + 0x20.\n")


class CounterpartTests(unittest.TestCase):
    """One twin alone must be paired and checked as in a run over all twins (libreac/fuzz_decode's AE2k_w)."""
    LANE = {"A/AB13.v": released("asan", "Definition t : nat := 0x30."),
            "B/YB13.v": released("asan_ubsan", "Definition t : nat := 0x40.")}
    MADE = "(* Modified by Theorem Labs, 2026-11: made from {} for the ASan run at the 16 GiB limit (lib/BudgetWit/AW). *)\n"

    def test_a_file_of_no_image_alone_is_paired_through_the_folder_its_folder_corresponds_to(self):
        with ImageTree(dict(self.LANE, **{
            "A/AE2k.v": "Definition A_ofl_head : nat := 0x10.\n",
            "B/YE2k.v": "Definition A_ofl_head : nat := 0x20.\n",
            "BudgetWit/AW/AE2k_w.v": self.MADE.format("A/AE2k.v") + "Definition A_ofl_head : nat := 0x10.\n",
        })) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(tree.twin("AE2k_w.v").endswith("Definition A_ofl_head : nat := 0x20.\n"), tree.twin("AE2k_w.v"))

    def test_a_copy_the_released_import_lists_name_is_paired(self):
        with ImageTree({
            # decode's Reusable/YA0c.v and its B lane's own copy B/YA0c.v
            "Reusable/YA0c.v": "Definition c : nat := 0x10.\n",
            "B/YA0c.v": "Definition c : nat := 0x20.\n",
            "A/AB13.v": released("asan", f"From {LIB}.Reusable Require Import YA0c.", "Definition t : nat := 0x30."),
            "B/YB13.v": released("asan_ubsan", f"From {LIB}.B Require Import YA0c.", "Definition t : nat := 0x40."),
            "BudgetWit/AW/YA0c_w.v": self.MADE.format("Reusable/YA0c.v") + "Definition c : nat := 0x10.\n",
        }) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(tree.twin("YA0c_w.v").endswith("Definition c : nat := 0x20.\n"), tree.twin("YA0c_w.v"))

    def test_a_file_of_no_image_with_two_counterparts_is_refused(self):
        with ImageTree(dict(self.LANE, **{
            "A/AE2k.v": "Definition h : nat := 0x10.\n",
            "B/AE2k.v": "Definition h : nat := 0x20.\n",
            "B/YE2k.v": "Definition h : nat := 0x20.\n",
            "BudgetWit/AW/AE2k_w.v": self.MADE.format("A/AE2k.v") + "Definition h : nat := 0x10.\n",
        })) as tree:
            result = tree.image("asan", "asan_ubsan")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("A/AE2k.v: expected one corresponding asan_ubsan source; found 2", result.stderr)
            self.assertFalse(tree.out.exists())


if __name__ == "__main__":
    unittest.main()
