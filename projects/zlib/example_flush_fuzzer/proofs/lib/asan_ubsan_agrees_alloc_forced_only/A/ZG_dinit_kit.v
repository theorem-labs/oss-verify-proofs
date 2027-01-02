(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: 18 lemmas that no proof uses are taken out; the faster step tactics of
   Lib/WalkMem.v are loaded. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Startup_glue Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wq := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

Section S.
Variable segs : list Segment.

Lemma rw_cells_recastG : forall (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells segs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma cb_sub : forall (m : mem) A (junk : list byte) (off n : nat), rw_cells segs m A [CB (length junk) junk] ->
  (off + n <= length junk)%nat -> rw_cells segs m (A + Z.of_nat off) [CB n (sub junk off n)].
Proof.
  intros m A junk off n H Hn.
  pose proof (rw_cells_split_CB segs m A [] (length junk) junk [] [off; n; (length junk - off - n)%nat] H ltac:(cbn [sum_nat]; lia)) as SP.
  cbn [app mk_CB_cells] in SP.
  change ([CB off (firstn off junk); CB n (firstn n (skipn off junk)); CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))])
    with ([CB off (firstn off junk)] ++ [CB n (firstn n (skipn off junk))] ++ [CB (length junk - off - n) (firstn (length junk - off - n) (skipn n (skipn off junk)))]) in SP.
  apply (rw_cells_app segs) in SP. destruct SP as [_ SP]. apply (rw_cells_app segs) in SP. destruct SP as [SP _].
  cbn [cells_size csize] in SP. rewrite Nat.add_0_r in SP. exact SP.
Qed.

Lemma cb_subZ : forall (m : mem) A (junk : list byte) (off n : Z), rw_cells segs m A [CB (length junk) junk] ->
  0 <= off -> 0 <= n -> off + n <= Z.of_nat (length junk) ->
  rw_cells segs m (A + off) [CB (Z.to_nat n) (sub junk (Z.to_nat off) (Z.to_nat n))].
Proof.
  intros m A junk off n H H0 Hn HL. rewrite <- (Z2Nat.id off) at 1 by lia. apply cb_sub; [exact H| lia].
Qed.

Section Recast.
Variable I : dimg.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells segs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).
Local Notation L0 := (mkDL 0 As 0 0 0 0 0 0).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof. exact (proj1 (proj1 (proj1 H))). Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof. rewrite recast_len. lia. Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

(* 1.4: deflateInit2_ zeroes the state past its first 8 bytes (memset(s + 8, 0, 5960)) before the recast, so every
   byte from 8 on is 0. The tail's two pads are zero cells, and high_water (5952) reads the same zeros the 1.3.1
   oracle reads at 5944. *)
Hypothesis HZ : forall k, 8 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

End Recast.

End S.
