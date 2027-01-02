(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DOutPaths14 —                    (rt14v9c, the M0J junction at 1.4), NEW: DOutPaths' three RT path
      properties used at the 1.4 twin's call (RtDeflate14.deflate, D4d14.rt_dcall14's), FROM the RT ones.

    The twin is RT off D4d14's one arm ([D4d14Twin.tw14c] through [RtDeflate14.deflate_tw]); the arm needs Z_FINISH.
    - [b1_14] / [b2_14]: their flush is 1..3, never Z_FINISH, so the twin's call IS RT's ([RtDeflate14.deflate_same]).
    - [fcl14]: on the arm the twin answers RT's state with last_flush set ([setD_lastflush lf t1]); the property reads
      only status and lookahead, which last_flush does not touch.
    DOutPaths' statements and             's proofs (DOutPathsP) are untouched; M0J.DOutCall applies these at its
    twin call.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D4dRank.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dCall Core.ZL2.D4dCall2
  Core.ZL2.D4dDrain3 Core.ZL2.D4d14 Core.ZL2.D4d14Twin Core.ZL2.RtDeflate14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DOutStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DOutPaths.
Import ListNotations.
Local Open Scope Z_scope.

Lemma not_arm : forall fl t, fl <> Z_FINISH -> ~ D4d14.TwArm D4d14Twin.deflate14c fl t.
Proof. intros fl t N A. unfold D4d14.TwArm in A. destruct A as (F & _). exact (N F). Qed.

Lemma b1_14 : OB_PATH_B1 ->
  forall (fl : Z) (t0 : DSt) (c : Z) (t1 : DSt),
    1 <= fl <= 3 -> 1 <= zs_availout (d_strm t0) -> d_status t0 <> FINISH_STATE ->
    ob_cond fl t0 = false ->
    RtDeflate14.deflate fl t0 = DfRet c t1 ->
    rkT t1 = rkT t0 /\ zlen (zs_out (d_strm t1)) = zlen (zs_out (d_strm t0)) /\ rkC t1 = rkC t0
    /\ D4dCall2.rkP t1 = D4dCall2.rkP t0 /\ ob_cond fl t1 = false.
Proof.
  intros P fl t0 c t1 F A S O E.
  rewrite (RtDeflate14.deflate_same fl t0 (not_arm fl t0 ltac:(unfold Z_FINISH; lia))) in E.
  exact (P fl t0 c t1 F A S O E).
Qed.

Lemma b2_14 : OB_PATH_B2 ->
  forall (fl : Z) (t0 : DSt) (c : Z) (t1 : DSt),
    1 <= fl <= 3 -> D4dDrain3.DR t0 -> 1 <= zs_availout (d_strm t0) ->
    rkI t0 -> D4dCall.GW t0 -> D4dCall2.rkSt t0 -> d_status t0 <> FINISH_STATE ->
    bw_valid (ts_bw (d_ts t0)) <= 7 ->
    RtDeflate14.deflate fl t0 = DfRet c t1 ->
    rkC t1 = rkC t0 -> D4dCall2.rkP t1 = D4dCall2.rkP t0 ->
    ob_cond fl t1 = true ->
    zs_availout (d_strm t1) = 0
    \/ zs_availout (d_strm t1) + 6 <= zs_availout (d_strm t0)
    \/ (rkT t1 = rkT t0 /\ ob_cond fl t0 = true).
Proof.
  intros P fl t0 c t1 F D A I G St S V E.
  rewrite (RtDeflate14.deflate_same fl t0 (not_arm fl t0 ltac:(unfold Z_FINISH; lia))) in E.
  exact (P fl t0 c t1 F D A I G St S V E).
Qed.

Lemma fcl14 : OB_PATH_FCL ->
  forall (fl : Z) (t0 : DSt) (c : Z) (t1 : DSt),
    0 <= fl <= 5 -> D4dDrain3.DR t0 -> 1 <= zs_availout (d_strm t0) ->
    rkI t0 -> D4dCall.GW t0 -> D4dCall2.rkSt t0 -> bw_valid (ts_bw (d_ts t0)) <= 7 ->
    (d_status t0 = FINISH_STATE -> fl = Z_FINISH /\ ls_lookahead (d_ls t0) = 0) ->
    RtDeflate14.deflate fl t0 = DfRet c t1 ->
    d_status t1 = FINISH_STATE -> ls_lookahead (d_ls t1) = 0.
Proof.
  intros P fl t0 c t1 F D A I G St V Fin E. rewrite RtDeflate14.deflate_tw in E.
  destruct (D4d14Twin.tw14c fl t0) as [Eq | (Hff & t1' & lf & E1 & E2 & _)].
  - rewrite Eq in E. exact (P fl t0 c t1 F D A I G St V Fin E).
  - rewrite E2 in E. injection E as _ <-. intros S.
    exact (P fl t0 Z_OK t1' F D A I G St V Fin E1 S).
Qed.
