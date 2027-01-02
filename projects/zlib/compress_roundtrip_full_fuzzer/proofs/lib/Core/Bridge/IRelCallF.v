(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallF — J2-M4 (b): the zlib trailer between calls (            ,           ; WIP)

    After the trailer RT's wrap is -1 (deflate.c:1253, [s->wrap = -s->wrap]), so [mt_inv] (mt_wrap: wrap = 1) cannot
    hold.  [fin_inv] is the PROPOSED r2 invariant for that state (                       item 3; statement issue (3),
                  's call): wrap -1, FINISH_STATE, no lookahead, and mt_inv once wrap is put back.  [m4_trailer] is the
    trailer pair from [em_inv] (an empty queue), with [fin_inv] and [em_core_b] after it. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2 Core.Bridge.DMatch.MFill3
  Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3 Core.Bridge.DMatch.MFast1
  Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4 Core.Bridge.DMatch.MFast5
  Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1 Core.Bridge.DMatch.MLazy2
  Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5 Core.Bridge.DMatch.MLazy6
  Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallE
  Core.Bridge.IRelCallH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.DZTrailLive
  Core.Bridge.DEmit.DGzTrailLive.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** PROPOSED (r2): RT's state after the trailer.  WRAP 2 (                     ,           item 3; env81's
    [mt_wrap : wrap = 1 \/ wrap = 2]): the trailer negates the wrap, so it ends at -1 (zlib) or -2 (gzip), and
    [mt_inv] holds once the wrap is put back to its positive value. *)
(** After the stream's end: zlib / gzip negate the wrap (-1 / -2) after their trailer; raw has none and keeps 0. *)
Definition fin_wrap (wr : Z) : Prop := wr = -1 \/ wr = -2 \/ wr = 0.

Definition fin_inv_g (w m : Z) (t : RtDeflate14.DSt) : Prop :=
  fin_wrap (RtDeflate14.d_wrap t) /\ RtDeflate14.d_status t = RtDeflate14.FINISH_STATE /\ RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls t) = 0
  /\ mt_inv_g w m (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t).

Definition fin_inv (t : RtDeflate14.DSt) : Prop :=
  (RtDeflate14.d_wrap t = -1 \/ RtDeflate14.d_wrap t = -2) /\ RtDeflate14.d_status t = RtDeflate14.FINISH_STATE /\
    RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0
  /\ mt_inv (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t).

(** One trailer byte into the queue keeps [em_core_b], with room for [k] more. *)
(** Raw (wrap 0) finishes with no trailer and keeps its wrap: its finished state is [mt_inv_g] at FINISH. *)
Lemma fin_inv_g_raw : forall w m t, mt_inv_g w m t -> RtDeflate14.d_wrap t = 0 -> RtDeflate14.d_status t =
  RtDeflate14.FINISH_STATE ->
  RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 -> fin_inv_g w m t.
Proof.
  intros w m t H E S L. split; [right; right; exact E|]. split; [exact S|]. split; [exact L|].
  replace (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t) t) with t; [exact H|].
  destruct t; cbn [RtDeflate14.d_wrap] in E |- *; subst; reflexivity.
Qed.
(** One trailer byte into the queue keeps [em_core_b_w], with room for [k] more. *)
Lemma pb_step_g : forall u c k, 0 <= k -> em_core_b_w u -> ubsan_halts.Z.DeflateState.ds_pending_out u = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending u + k + 1 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize u ->
  em_core_b_w (ubsan_halts.Z.DeflateState.put_byte u c) /\ ubsan_halts.Z.DeflateState.ds_pending_out
    (ubsan_halts.Z.DeflateState.put_byte u c) = 0
  /\ ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.put_byte u c) + k <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateState.put_byte u c).
Proof.
  intros u c k Hk B Hpo Hr.
  split; [apply em_core_b_put_byte_g_g; [exact B | exact Hpo | lia]|].
  unfold ubsan_halts.Z.DeflateState.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. split; [exact Hpo
    | lia].
Qed.
(* Corollary of the general lemma above. *)
Lemma pb_step : forall u c k, 0 <= k -> em_core_b u -> ubsan_halts.Z.DeflateState.ds_pending_out u = 0 ->
  ubsan_halts.Z.DeflateState.ds_pending u + k + 1 <= ubsan_halts.Z.DeflateState.ds_lit_bufsize u ->
  em_core_b (ubsan_halts.Z.DeflateState.put_byte u c) /\ ubsan_halts.Z.DeflateState.ds_pending_out
    (ubsan_halts.Z.DeflateState.put_byte u c) = 0
  /\ ubsan_halts.Z.DeflateState.ds_pending (ubsan_halts.Z.DeflateState.put_byte u c) + k <=
    ubsan_halts.Z.DeflateState.ds_lit_bufsize (ubsan_halts.Z.DeflateState.put_byte u c).
Proof.
  intros u c k Hk B Hpo Hr.
  destruct (pb_step_g u c k Hk (em_core_b_to_w u B) Hpo Hr) as (W & P & Q).
  split; [|split; assumption].
  apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) | exact W].
Qed.

Lemma em_core_b_set_wrap_g : forall u v, em_core_b_w u -> em_core_b_w (ubsan_halts.Z.DeflateState.set_wrap u v).
Proof.
  intros u v [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.
(* Corollary of the general lemma above. *)
Lemma em_core_b_set_wrap : forall u v, em_core_b u -> em_core_b (ubsan_halts.Z.DeflateState.set_wrap u v).
Proof.
  intros u v B. apply em_core_b_of_w; [exact (proj1 (ec_lbs _ (proj1 (eb_core _ B)))) |].
  exact (em_core_b_set_wrap_g u v (em_core_b_to_w u B)).
Qed.

Theorem m4_trailer_g : forall w m s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv_g w m t -> em_inv_w s ->
  RtDeflate14.d_status t = RtDeflate14.FINISH_STATE -> RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 ->
    RtDeflate14.d_wrap t <> 0 ->
  exists code t', RtDeflate14.deflate_trailer t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_trailer s) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer s)) t' pre_out pre_in
    /\ fin_inv_g w m t' /\ em_core_b_w (fst (ubsan_halts.Z.Deflate.deflate_trailer s)).
Proof.
  intros w m s t pre_out pre_in Hrel Hmt He Hfin Hla Hw0r.
  pose proof He as [Hc _].
  pose proof (ecw_pending _ Hc) as Hp. pose proof (ecw_pout _ Hc) as Hpo.
  pose proof (ecw_pbl _ Hc) as Hpbl. pose proof (ecw_lbs _ Hc) as Hlbs. pose proof (ecw_biv _ Hc) as Hbv.
  destruct (em_core_b_facts_g s (em_core_b_of_g s He)) as (_ & Hok & _).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & _ & Hwrap & _).
  assert (Hw1 : RtDeflate14.d_wrap t = 1 \/ RtDeflate14.d_wrap t = 2) by (pose proof ((mtg_wrap _ _) _ Hmt); lia).
  assert (Hw0w : ubsan_halts.Z.DeflateState.ds_wrap s = 1 \/ ubsan_halts.Z.DeflateState.ds_wrap s = 2) by (rewrite
    Hwrap; exact Hw1).
  destruct (DGzTrailLive.pair_deflate_trailer_live_w s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) Hok
              Hw0w ltac:(lia) ltac:(lia)) as (t' & Eq & Hrel').
  exists (snd (ubsan_halts.Z.Deflate.deflate_trailer s)), t'. split; [exact Eq|]. split; [reflexivity|]. split; [exact
    Hrel'|].
  split.
  - (* fin_inv_g w m: RT's trailer state, read off its definition *)
    unfold RtDeflate14.deflate_trailer in Eq. cbv zeta in Eq.
    match type of Eq with context [RtDeflate14.flush_pending ?y] => set (y1 := y) in Eq end.
    destruct (rt_flush_pending_frame y1) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
    assert (W : RtDeflate14.d_wrap (RtDeflate14.flush_pending y1) = RtDeflate14.d_wrap t) by (rewrite R4; reflexivity).
    replace (Z.ltb 0 (RtDeflate14.d_wrap (RtDeflate14.flush_pending y1))) with true in Eq
      by (rewrite W; destruct Hw1 as [E|E]; rewrite E; reflexivity).
    cbv iota in Eq.
    injection Eq as _ Et. subst t'.
    split; [cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]; rewrite W; destruct Hw1 as [E|E]; rewrite E; [left | right;
      left]; reflexivity|].
    split; [exact (eq_trans R2 Hfin)|]. split.
    + change (RtDeflate14.ls_lookahead (RtDeflate14.d_ls (RtDeflate14.flush_pending y1)) = 0). rewrite R5. exact Hla.
    + apply (mt_inv_g_frame w m t); [exact R1 | | exact R5 | exact R6 | exact R7 | exact R8 | | exact Hmt].
      * cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]. rewrite W. lia.
      * (* B4: the trailer moves bits only; the symbol count stays *)
        cbn [RtDeflate14.d_ts RtDeflate14.setD_wrap]. rewrite flush_pending_symnext. subst y1. cbn [RtDeflate14.d_ts
          RtDeflate14.setD_ts].
        repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  - (* em_core_b_w: the trailer bytes into the empty queue, the flush, the wrap store *)
    pose proof (em_core_b_of_g s He) as B0.
    unfold ubsan_halts.Z.Deflate.deflate_trailer. cbv zeta.
    destruct Hw0w as [Hw0 | Hw0]; rewrite Hw0.
    2: { (* gzip: eight put_bytes (CRC-32 and ISIZE, LSB first) *)
      change (Z.eqb 2 2) with true. cbv iota.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte s ?c] =>
        destruct (pb_step_g s c 7 ltac:(lia) B0 Hpo ltac:(lia)) as (B1 & P1 & R1); set (u1 :=
          ubsan_halts.Z.DeflateState.put_byte s c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u1 ?c] =>
        destruct (pb_step_g u1 c 6 ltac:(lia) B1 P1 ltac:(lia)) as (B2 & P2 & R2); set (u2 :=
          ubsan_halts.Z.DeflateState.put_byte u1 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u2 ?c] =>
        destruct (pb_step_g u2 c 5 ltac:(lia) B2 P2 ltac:(lia)) as (B3 & P3 & R3); set (u3 :=
          ubsan_halts.Z.DeflateState.put_byte u2 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u3 ?c] =>
        destruct (pb_step_g u3 c 4 ltac:(lia) B3 P3 ltac:(lia)) as (B4 & P4 & R4); set (u4 :=
          ubsan_halts.Z.DeflateState.put_byte u3 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u4 ?c] =>
        destruct (pb_step_g u4 c 3 ltac:(lia) B4 P4 ltac:(lia)) as (B5 & P5 & R5); set (u5 :=
          ubsan_halts.Z.DeflateState.put_byte u4 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u5 ?c] =>
        destruct (pb_step_g u5 c 2 ltac:(lia) B5 P5 ltac:(lia)) as (B6 & P6 & R6); set (u6 :=
          ubsan_halts.Z.DeflateState.put_byte u5 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u6 ?c] =>
        destruct (pb_step_g u6 c 1 ltac:(lia) B6 P6 ltac:(lia)) as (B7 & P7 & R7); set (u7 :=
          ubsan_halts.Z.DeflateState.put_byte u6 c) in * end.
      match goal with |- context [ubsan_halts.Z.DeflateState.put_byte u7 ?c] =>
        destruct (pb_step_g u7 c 0 ltac:(lia) B7 P7 ltac:(lia)) as (B8 & P8 & R8); set (u8 :=
          ubsan_halts.Z.DeflateState.put_byte u7 c) in * end.
      pose proof (em_core_b_fp_g u8 B8) as B9.
      cbn [fst].
      destruct (Z.ltb 0 (ubsan_halts.Z.DeflateState.ds_wrap (ubsan_halts.Z.DeflateLz.flush_pending u8))); [apply
        em_core_b_set_wrap_g|]; exact B9. }
    change (Z.eqb 1 2) with false. cbv iota.
    match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s ?b] =>
      pose proof (em_core_b_psm_g_g s b B0 Hpo ltac:(lia)) as B1;
      destruct (psm_facts s b) as (F1 & F2 & F3 & F4 & F5); pose proof (psm_lbs s b) as L1;
      set (s1 := ubsan_halts.Z.DeflateLz.putShortMSB s b) in * end.
    match goal with |- context [ubsan_halts.Z.DeflateLz.putShortMSB s1 ?b] =>
      pose proof (em_core_b_psm_g_g s1 b B1 ltac:(rewrite F2; exact Hpo) ltac:(rewrite F3, L1; lia)) as B2;
      set (s2 := ubsan_halts.Z.DeflateLz.putShortMSB s1 b) in * end.
    pose proof (em_core_b_fp_g s2 B2) as B3.
    cbn [fst].
    destruct (Z.ltb 0 (ubsan_halts.Z.DeflateState.ds_wrap (ubsan_halts.Z.DeflateLz.flush_pending s2))); [apply
      em_core_b_set_wrap_g|]; exact B3.
Qed.
(* Corollary of the general lemma above. *)
Theorem m4_trailer : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  RtDeflate14.d_status t = RtDeflate14.FINISH_STATE -> RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) = 0 ->
  exists code t', RtDeflate14.deflate_trailer t = RtDeflate14.DfRet code t'
    /\ snd (ubsan_halts.Z.Deflate.deflate_trailer s) = code
    /\ dst_rel (fst (ubsan_halts.Z.Deflate.deflate_trailer s)) t' pre_out pre_in
    /\ fin_inv t' /\ em_core_b (fst (ubsan_halts.Z.Deflate.deflate_trailer s)).
Proof.
  intros s t pre_out pre_in Hrel Hmt He Hfin Hla.
  pose proof (mt_wrap _ Hmt) as Hw1.
  destruct (m4_trailer_g 15 8 s t pre_out pre_in Hrel (mt_inv_to_g t Hmt) (em_inv_w_of s He) Hfin Hla ltac:(lia))
    as (code & t' & Eq & Hc & Hrel' & Fg & Bw).
  exists code, t'. split; [exact Eq|]. split; [exact Hc|]. split; [exact Hrel'|].
  assert (W' : RtDeflate14.d_wrap t' = - RtDeflate14.d_wrap t).
  { unfold RtDeflate14.deflate_trailer in Eq. cbv zeta in Eq.
    match type of Eq with context [RtDeflate14.flush_pending ?y] => set (y1 := y) in Eq end.
    destruct (rt_flush_pending_frame y1) as (R1 & R2 & R3 & R4 & _).
    assert (W : RtDeflate14.d_wrap (RtDeflate14.flush_pending y1) = RtDeflate14.d_wrap t) by (rewrite R4; reflexivity).
    replace (Z.ltb 0 (RtDeflate14.d_wrap (RtDeflate14.flush_pending y1))) with true in Eq
      by (rewrite W; destruct Hw1 as [E|E]; rewrite E; reflexivity).
    cbv iota in Eq. injection Eq as _ Et. subst t'. cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]. rewrite W.
      reflexivity. }
  destruct Fg as (_ & S & L & M).
  assert (Mi : mt_inv (RtDeflate14.setD_wrap (- RtDeflate14.d_wrap t') t')).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact M|]. cbn [RtDeflate14.d_wrap RtDeflate14.setD_wrap]. rewrite W'. lia.
    }
  split.
  - split; [rewrite W'; lia|]. split; [exact S|]. split; [exact L | exact Mi].
  - apply em_core_b_of_w; [|exact Bw].
    pose proof (m_cfg_facts _ Mi) as CF. cbn [RtDeflate14.d_cfg RtDeflate14.setD_wrap] in CF.
    destruct Hrel' as (G & _). destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Glb & _).
    rewrite Glb, (cf_lit_bufsize _ CF). lia.
Qed.
