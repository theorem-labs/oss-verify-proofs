(** * Bridge.IRelCallF — J2-M4 (b): the zlib trailer between calls (            , 2026-11-03; WIP)

    After the trailer RT's wrap is -1 (deflate.c:1253, [s->wrap = -s->wrap]), so [mt_inv] (mt_wrap: wrap = 1) cannot
    hold.  [fin_inv] is the PROPOSED r2 invariant for that state (                       item 3; statement issue (3),
                  's call): wrap -1, FINISH_STATE, no lookahead, and mt_inv once wrap is put back.  [m4_trailer] is the
    trailer pair from [em_inv] (an empty queue), with [fin_inv] and [em_core_b] after it. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateState DeflateLz Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk ZBitsOut Trees Deflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrFlush IRelCall IRelCallC
  IRelCallE IRelCallH.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs BrDFlush BrTopDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require DZTrailLive DGzTrailLive.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require Import DMatchDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** PROPOSED (r2): RT's state after the trailer.  WRAP 2 (               03:29Z, TL 03:34Z item 3; env81's
    [mt_wrap : wrap = 1 \/ wrap = 2]): the trailer negates the wrap, so it ends at -1 (zlib) or -2 (gzip), and
    [mt_inv] holds once the wrap is put back to its positive value. *)
Definition fin_inv (t : RD.DSt) : Prop :=
  (RD.d_wrap t = -1 \/ RD.d_wrap t = -2) /\ RD.d_status t = RD.FINISH_STATE /\ RD.ls_lookahead (RD.d_ls t) = 0
  /\ mt_inv (RD.setD_wrap (- RD.d_wrap t) t).

(** One trailer byte into the queue keeps [em_core_b], with room for [k] more. *)
Lemma pb_step : forall u c k, 0 <= k -> em_core_b u -> DS.ds_pending_out u = 0 ->
  DS.ds_pending u + k + 1 <= DS.ds_lit_bufsize u ->
  em_core_b (DS.put_byte u c) /\ DS.ds_pending_out (DS.put_byte u c) = 0
  /\ DS.ds_pending (DS.put_byte u c) + k <= DS.ds_lit_bufsize (DS.put_byte u c).
Proof.
  intros u c k Hk B Hpo Hr.
  split; [apply em_core_b_put_byte_g; [exact B | exact Hpo | lia]|].
  unfold DS.put_byte. cbv zeta. autorewrite with s5f_pending s5f_pending_buf. split; [exact Hpo | lia].
Qed.

Lemma em_core_b_set_wrap : forall u v, em_core_b u -> em_core_b (DS.set_wrap u v).
Proof.
  intros u v [[Hc Hn] Hq]. constructor.
  - split; [|exact Hn]. destruct Hc. constructor.
    all: first [ assumption | match goal with Hx : _ |- _ => exact Hx end ].
  - exact Hq.
Qed.

Theorem m4_trailer : forall s t pre_out pre_in,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  RD.d_status t = RD.FINISH_STATE -> RD.ls_lookahead (RD.d_ls t) = 0 ->
  exists code t', RD.deflate_trailer t = RD.DfRet code t'
    /\ snd (SDfl.deflate_trailer s) = code
    /\ dst_rel (fst (SDfl.deflate_trailer s)) t' pre_out pre_in
    /\ fin_inv t' /\ em_core_b (fst (SDfl.deflate_trailer s)).
Proof.
  intros s t pre_out pre_in Hrel Hmt He Hfin Hla.
  pose proof He as [Hc _].
  pose proof (ec_pending _ Hc) as Hp. pose proof (ec_pout _ Hc) as Hpo.
  pose proof (ec_pbl _ Hc) as Hpbl. pose proof (ec_lbs _ Hc) as Hlbs. pose proof (ec_biv _ Hc) as Hbv.
  destruct (em_core_b_facts s (em_core_b_of s He)) as (_ & Hok & _).
  destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & _ & Hwrap & _).
  pose proof (mt_wrap _ Hmt) as Hw1.
  assert (Hw0w : DS.ds_wrap s = 1 \/ DS.ds_wrap s = 2) by (rewrite Hwrap; exact Hw1).
  destruct (DGzTrailLive.pair_deflate_trailer_live_w s t pre_out pre_in Hrel ltac:(split; [exact Hpo | lia]) Hok
              Hw0w ltac:(lia) ltac:(lia)) as (t' & Eq & Hrel').
  exists (snd (SDfl.deflate_trailer s)), t'. split; [exact Eq|]. split; [reflexivity|]. split; [exact Hrel'|].
  split.
  - (* fin_inv: RT's trailer state, read off its definition *)
    unfold RD.deflate_trailer in Eq. cbv zeta in Eq.
    match type of Eq with context [RD.flush_pending ?y] => set (y1 := y) in Eq end.
    destruct (rt_flush_pending_frame y1) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _).
    assert (W : RD.d_wrap (RD.flush_pending y1) = RD.d_wrap t) by (rewrite R4; reflexivity).
    replace (Z.ltb 0 (RD.d_wrap (RD.flush_pending y1))) with true in Eq
      by (rewrite W; destruct Hw1 as [E|E]; rewrite E; reflexivity).
    cbv iota in Eq.
    injection Eq as _ Et. subst t'.
    split; [cbn [RD.d_wrap RD.setD_wrap]; rewrite W; destruct Hw1 as [E|E]; rewrite E; [left|right]; reflexivity|].
    split; [exact (eq_trans R2 Hfin)|]. split.
    + change (RD.ls_lookahead (RD.d_ls (RD.flush_pending y1)) = 0). rewrite R5. exact Hla.
    + apply (mt_inv_frame t); [exact R1 | | exact R5 | exact R6 | exact R7 | exact R8 | exact Hmt].
      cbn [RD.d_wrap RD.setD_wrap]. rewrite W. lia.
  - (* em_core_b: the trailer bytes into the empty queue, the flush, the wrap store *)
    pose proof (em_core_b_of s He) as B0.
    unfold SDfl.deflate_trailer. cbv zeta.
    destruct Hw0w as [Hw0 | Hw0]; rewrite Hw0.
    2: { (* gzip: eight put_bytes (CRC-32 and ISIZE, LSB first) *)
      change (Z.eqb 2 2) with true. cbv iota.
      match goal with |- context [DS.put_byte s ?c] =>
        destruct (pb_step s c 7 ltac:(lia) B0 Hpo ltac:(lia)) as (B1 & P1 & R1); set (u1 := DS.put_byte s c) in * end.
      match goal with |- context [DS.put_byte u1 ?c] =>
        destruct (pb_step u1 c 6 ltac:(lia) B1 P1 ltac:(lia)) as (B2 & P2 & R2); set (u2 := DS.put_byte u1 c) in * end.
      match goal with |- context [DS.put_byte u2 ?c] =>
        destruct (pb_step u2 c 5 ltac:(lia) B2 P2 ltac:(lia)) as (B3 & P3 & R3); set (u3 := DS.put_byte u2 c) in * end.
      match goal with |- context [DS.put_byte u3 ?c] =>
        destruct (pb_step u3 c 4 ltac:(lia) B3 P3 ltac:(lia)) as (B4 & P4 & R4); set (u4 := DS.put_byte u3 c) in * end.
      match goal with |- context [DS.put_byte u4 ?c] =>
        destruct (pb_step u4 c 3 ltac:(lia) B4 P4 ltac:(lia)) as (B5 & P5 & R5); set (u5 := DS.put_byte u4 c) in * end.
      match goal with |- context [DS.put_byte u5 ?c] =>
        destruct (pb_step u5 c 2 ltac:(lia) B5 P5 ltac:(lia)) as (B6 & P6 & R6); set (u6 := DS.put_byte u5 c) in * end.
      match goal with |- context [DS.put_byte u6 ?c] =>
        destruct (pb_step u6 c 1 ltac:(lia) B6 P6 ltac:(lia)) as (B7 & P7 & R7); set (u7 := DS.put_byte u6 c) in * end.
      match goal with |- context [DS.put_byte u7 ?c] =>
        destruct (pb_step u7 c 0 ltac:(lia) B7 P7 ltac:(lia)) as (B8 & P8 & R8); set (u8 := DS.put_byte u7 c) in * end.
      pose proof (em_core_b_fp u8 B8) as B9.
      cbn [fst].
      destruct (Z.ltb 0 (DS.ds_wrap (DL.flush_pending u8))); [apply em_core_b_set_wrap|]; exact B9. }
    change (Z.eqb 1 2) with false. cbv iota.
    match goal with |- context [DL.putShortMSB s ?b] =>
      pose proof (em_core_b_psm_g s b B0 Hpo ltac:(lia)) as B1;
      destruct (psm_facts s b) as (F1 & F2 & F3 & F4 & F5); pose proof (psm_lbs s b) as L1;
      set (s1 := DL.putShortMSB s b) in * end.
    match goal with |- context [DL.putShortMSB s1 ?b] =>
      pose proof (em_core_b_psm_g s1 b B1 ltac:(rewrite F2; exact Hpo) ltac:(rewrite F3, L1; lia)) as B2;
      set (s2 := DL.putShortMSB s1 b) in * end.
    pose proof (em_core_b_fp s2 B2) as B3.
    cbn [fst].
    destruct (Z.ltb 0 (DS.ds_wrap (DL.flush_pending s2))); [apply em_core_b_set_wrap|]; exact B3.
Qed.
