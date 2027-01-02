(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              (       , RT-both carry share): W5B/GzIA/IB_Rep.v from live:BOBGzIB/IB_Rep.v, source md5                                  *)
(* [B14]                         DEV d1 (          s2; b9 red l.47): GzI.GiReset2's ireset_post31 is 1.4's (168 bytes: reqwrap at 20, havedict / flags merged at 24, a pad at 36, reqbits at 68, wsize / whave merged at 72, a pad at 84, window at 88; codes at A + 1384), and GiEnd's tail cell is at A + 7160.  So [ib_post31] is cut as             's 1.4 head cells RtIinitJ14B_cells.ib_cellsA14 (33 cells), [ib_tail31_of] reads RtIinitJ14B_cells.ib_tailA14 at A + 7160, and the merged-cell fact for 24 is [ib_le8_flags14].  The 1.3.1 byte fact [ib_le8_flags] is kept (true, no citer). *)
(** * GzIB.IB_Rep: the light inflate representation on gzio_fuzzer's both image, between the walks' cut cells and
    GzI's [gi_repG] (B5, lps-gzio-model           )

    The gz instance states the inflate stream as GzI.IInstance's [zriG], whose state part is GzI.GiReset2's
    [ireset_post31] (mode / last, flags / dmax and whave / wnext merged in 8-byte cells) and GiEnd's tail cell (sane /
    back).  The both image's walks cut the same bytes at the ASan code's stores ([IB_Init.ib_cellsA],
    [IB_Init.ib_tailA]).  [ib_post31_of] / [ib_post31_to] and [ib_tail31_of] move between the two (GzIA.IA_InitT's
    [ii_post31] / [ii_tail31] and IA_End's split, at any segment list). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells
  ubsan_halts.Lib.Step ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzI.GiReset2 Asan.GzI.GiEnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzIA.IB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtIinitJ14B_cells.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** the state's first 168 bytes after inflateReset2(strm, 31) / inflateReset at 1.4, cut as the 1.4 head cells
    [RtIinitJ14B_cells.ib_cellsA14] (the argument names keep GiReset2's 1.3.1 offsets) *)
Definition ib_post31 (S A : Z) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 : word) : list cell :=
  RtIinitJ14B_cells.ib_cellsA14 (wz S) (wz 16180) (wz 0) (wz 6) (wz 6) (wz 0) (wz (-1)) (wz 32768) (wz 0) v32 (wz 0) (wz 0)
    (wz 15) (wz 15) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) v92 v96 v100 (wz (A + 1384)) (wz (A + 1384))
    v120 v124 v128 v132 v136 v140 (wz (A + 1384)).

(** [GiKit.gi_cells_recast] over any segment list *)
Lemma ib_cells_recast : forall segs (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(* the bytes agree by value; their well-formedness proofs follow the computation that made them *)
Local Ltac ib_bytes_eq := vm_compute; repeat (first [ reflexivity | apply (f_equal2 (@cons _)) ]); apply bv_eq; reflexivity.
Lemma ib_le8_mode : le8 (wz 16180) = le4 (wz 16180) ++ le4 (wz 0). Proof. ib_bytes_eq. Qed.
Lemma ib_le8_flags : le8 (wz 140741783322623) = le4 (wz (-1)) ++ le4 (wz 32768). Proof. ib_bytes_eq. Qed.
Lemma ib_le8_flags14 : le8 (wz 18446744069414584320) = le4 (wz 0) ++ le4 (wz (-1)). Proof. ib_bytes_eq. Qed.
Lemma ib_le8_zero : le8 (wz 0) = le4 (wz 0) ++ le4 (wz 0). Proof. ib_bytes_eq. Qed.
Lemma ib_le8_sane : le8 (wz 18446744069414584321) = le4 (wz 1) ++ le4 (wz (-1)). Proof. ib_bytes_eq. Qed.

Lemma ib_post31_bytes : forall S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  cells_bytes (ireset_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)
  = cells_bytes (ib_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140).
Proof.
  intros. unfold ireset_post31, ib_post31, RtIinitJ14B_cells.ib_cellsA14. cbn [cells_bytes cbytes].
  rewrite ib_le8_mode, ib_le8_flags14, ib_le8_zero. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma ib_post31_of : forall segs (m : mem) S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  rw_cells segs m A (ib_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells segs m A (ireset_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140).
Proof.
  intros segs m S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 H. eapply ib_cells_recast; [exact H| |].
  - unfold ireset_post31. cbn [cells_wf cell_wf]. repeat split.
  - apply ib_post31_bytes.
Qed.

Lemma ib_post31_to : forall segs (m : mem) S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  rw_cells segs m A (ireset_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells segs m A (ib_post31 S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140).
Proof.
  intros segs m S A v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 H. eapply ib_cells_recast; [exact H| |].
  - unfold ib_post31, RtIinitJ14B_cells.ib_cellsA14. cbn [cells_wf cell_wf]. repeat split.
  - symmetry. apply ib_post31_bytes.
Qed.

Lemma ib_tail31_of : forall segs (m : mem) A vwas padT,
  rw_cells segs m (A + 7160) (RtIinitJ14B_cells.ib_tailA14 (wz 1) (wz (-1)) vwas padT) ->
  rw_cells segs m (A + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT].
Proof.
  intros segs m A vwas padT H. pose proof H as [[W _] _]. unfold RtIinitJ14B_cells.ib_tailA14 in W. cbn [cells_wf cell_wf] in W.
  eapply ib_cells_recast; [exact H| cbn [cells_wf cell_wf]; tauto|].
  unfold RtIinitJ14B_cells.ib_tailA14. cbn [cells_bytes cbytes]. rewrite ib_le8_sane. rewrite <- !app_assoc. reflexivity.
Qed.
