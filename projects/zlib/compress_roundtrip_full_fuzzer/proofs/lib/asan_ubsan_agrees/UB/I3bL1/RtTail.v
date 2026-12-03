(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.RtTail — RT's run after its last block: every state is good, and the leave reports what the loop saw
      (              ,           ;        I3b link 1). NEW.

    [type_last_step]: TYPE with the last-block bit set takes one step to CHECK, offset kept. [tail_cont]: from CHECK,
    LENGTH, DONE or BAD a step that continues lands at BAD, offset kept; BAD never continues. So [tail_good]: every
    state reached from such a state is good once its offset is, and [rtdist_from_tail] closes RtDistW2 from a segment
    ending at the last TYPE. [leave_br] / [leave_ob] / [leave_ret]: with window allocation on, RT's leave keeps the
    bit reader and the output buffer and reports Z_STREAM_END when the loop did. [rt_raw_tail_br]: Q6RawTail's raw
    tail, also keeping br_have. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0E.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproQ6I.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Q6RawShims.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.W5Bridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Seg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14Iter.                                    

Local Open Scope Z_scope.

(** ** 1. The last TYPE *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma type_last_step : forall c q,
  zr_cflush_ok c -> h_mode (s_hdr (q_st q)) = M_TYPE -> h_last (s_hdr (q_st q)) <> 0 ->
  exists qC, inf_step14 c q = InfCont qC
    /\ h_mode (s_hdr (q_st qC)) = M_CHECK /\ u_offset (s_cur (q_st qC)) = u_offset (s_cur (q_st q)).
Proof.
  intros c q Hc Hm Hl.
  unfold inf_step14, q_mode. rewrite Hm. unfold inf_TYPE.
  rewrite (zr_eqb_nB c Hc), (zr_eqb_nT c Hc). cbn [orb].
  unfold inf_TYPEDO. cbv zeta.
  rewrite (proj2 (Z.eqb_neq _ _) Hl). cbn [negb].
  eexists. split; [reflexivity|]. split; reflexivity.
Qed.

(** ** 2. The region after it *)

Definition TailMode (m : Mode) : Prop := m = M_CHECK \/ m = M_LENGTH \/ m = M_DONE \/ m = M_BAD.

Lemma length_cont : forall q q', inf_LENGTH q = InfCont q' ->
  h_mode (s_hdr (q_st q')) = M_BAD /\ u_offset (s_cur (q_st q')) = u_offset (s_cur (q_st q)).
Proof.
  intros q q'. unfold inf_LENGTH, inf_DONE. cbv zeta.
  destruct (negb (h_wrap (s_hdr (q_st q)) =? 0) && negb (h_flags (s_hdr (q_st q)) =? 0)).
  - destruct (inf_nb 32 (q_br q)) as [b|b]; [|intro H; discriminate H].
    match goal with |- context [if ?t then InfCont _ else _] => destruct t end.
    + intro H. injection H as <-. split; reflexivity.
    + intro H. discriminate H.
  - intro H. discriminate H.
Qed.

Lemma check_cont : forall q q', inf_CHECK q = InfCont q' ->
  h_mode (s_hdr (q_st q')) = M_BAD /\ u_offset (s_cur (q_st q')) = u_offset (s_cur (q_st q)).
Proof.
  intros q q'. unfold inf_CHECK. cbv zeta.
  destruct (h_wrap (s_hdr (q_st q)) =? 0).
  - intro H. exact (length_cont _ _ H).
  - destruct (inf_nb 32 (q_br q)) as [b|b]; [|intro H; discriminate H].
    match goal with |- context [if ?t then InfCont _ else _] => destruct t end.
    + intro H. injection H as <-. split; [reflexivity|].
      match goal with |- context [if ?t then qcheck _ _ else _] => destruct t end; reflexivity.
    + intro H. apply length_cont in H. destruct H as [H1 H2]. split; [exact H1|].
      rewrite H2.
      match goal with |- context [if ?t then qcheck _ _ else _] => destruct t end; reflexivity.
Qed.

Lemma tail_cont : forall c q q', TailMode (h_mode (s_hdr (q_st q))) -> inf_step14 c q = InfCont q' ->
  h_mode (s_hdr (q_st q')) = M_BAD /\ u_offset (s_cur (q_st q')) = u_offset (s_cur (q_st q)).
Proof.
  intros c q q' Hm. unfold inf_step14, q_mode.
  destruct Hm as [E|[E|[E|E]]]; rewrite E.
  - exact (check_cont q q').
  - exact (length_cont q q').
  - unfold inf_DONE. intro H. discriminate H.
  - unfold inf_BAD. intro H. discriminate H.
Qed.

Lemma tail_reach : forall k c q x, TailMode (h_mode (s_hdr (q_st q))) -> inf_iter14 k c q = Some x ->
  TailMode (h_mode (s_hdr (q_st x))) /\ u_offset (s_cur (q_st x)) = u_offset (s_cur (q_st q)).
Proof.
  induction k as [|k IH]; intros c q x Hm Hx.
  - cbn [inf_iter14] in Hx. injection Hx as <-. split; [exact Hm | reflexivity].
  - cbn [inf_iter14] in Hx.
    destruct (inf_step14 c q) as [q'| | | |] eqn:ES; try discriminate Hx.
    destruct (tail_cont c q q' Hm ES) as [M1 O1].
    assert (Hm' : TailMode (h_mode (s_hdr (q_st q')))) by (right; right; right; exact M1).
    destruct (IH c q' x Hm' Hx) as [M2 O2]. split; [exact M2|]. rewrite O2. exact O1.
Qed.

Lemma tail_good : forall W c q, TailMode (h_mode (s_hdr (q_st q))) -> u_offset (s_cur (q_st q)) <= W ->
  forall m x, inf_iter14 m c q = Some x -> GoodW W c x.
Proof.
  intros W c q Hm Ho m x Hx.
  destruct (tail_reach m c q x Hm Hx) as [Mx Ox].
  apply goodw_plain; [rewrite Ox; exact Ho| | | | |];
    destruct Mx as [E|[E|[E|E]]]; rewrite E; discriminate.
Qed.

(** RtDistW2 from a segment that ends at the last TYPE. *)
Lemma rtdist_from_tail : forall W c q0 K qT qC,
  SegW W c q0 K -> inf_iter14 K c q0 = Some qT -> GoodW W c qT -> inf_step14 c qT = InfCont qC ->
  (forall m x, inf_iter14 m c qC = Some x -> GoodW W c x) ->
  RtDistW2 W c q0.
Proof.
  intros W c q0 K qT qC HS EK HT ES HC j x Hx.
  assert (G : GoodW W c x).
  { destruct (Nat.lt_ge_cases j K) as [L|L]; [exact (HS j x L Hx)|].
    replace j with (K + (j - K))%nat in Hx by lia.
    rewrite (inf_iter14_add K (j - K) c q0 qT EK) in Hx.
    destruct (j - K)%nat as [|m].
    - cbn [inf_iter14] in Hx. injection Hx as <-. exact HT.
    - cbn [inf_iter14] in Hx. rewrite ES in Hx. exact (HC m x Hx). }
  exact G.
Qed.

(** ** 3. The leave *)

Lemma tail_br : forall c Q wrote, q_br (fst (inf_leave_tail c Q wrote)) = q_br Q.
Proof.
  intros c Q wrote. unfold inf_leave_tail. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma leave_br : forall c q0, n_walloc c = true -> q_br (fst (inf_leave c q0)) = q_br q0.
Proof.
  intros c q0 HW. unfold inf_leave. cbv zeta. rewrite HW.
  destruct (negb _ || _).
  - destruct (zr_uw_some (n_wfresh c) (q_st (q_restore q0)) (q_ob (q_restore q0))
                (q_out (q_restore q0) - o_left (q_ob (q_restore q0)))) as [st' [EU _]].
    rewrite EU. cbv beta iota. rewrite tail_br. reflexivity.
  - rewrite tail_br. reflexivity.
Qed.

Lemma leave_ob : forall c q0, n_walloc c = true -> q_ob (fst (inf_leave c q0)) = q_ob q0.
Proof. intros c q0 HW. rewrite (proj2 (zr_leave_shape c q0 HW)). reflexivity. Qed.

Lemma leave_ret : forall c q0, n_walloc c = true -> q_ret q0 = Z_STREAM_END ->
  snd (inf_leave c q0) = Z_STREAM_END.
Proof.
  intros c q0 HW Hr. rewrite (proj1 (zr_leave_shape c q0 HW)). cbv zeta.
  change (q_ret (q_restore q0)) with (q_ret q0). rewrite Hr.
  replace (Z_STREAM_END =? Z_OK) with false by reflexivity. rewrite andb_false_r. reflexivity.
Qed.

(** ** 4. The raw tail, keeping br_have *)

Lemma rt_raw_tail_br : forall c q,
  zr_cflush_ok c ->
  h_wrap (s_hdr (q_st q)) = 0 ->
  h_mode (s_hdr (q_st q)) = M_TYPE ->
  h_last (s_hdr (q_st q)) <> 0 ->
  exists q',
    inf_loop14 2 c q = Some (InfLeave q')
    /\ q_ret q' = Z_STREAM_END
    /\ ob_slice (q_ob q') 0 (o_put (q_ob q')) = ob_slice (q_ob q) 0 (o_put (q_ob q))
    /\ h_mode (s_hdr (q_st q')) = M_DONE
    /\ w_wsize (s_win (q_st q')) = w_wsize (s_win (q_st q))
    /\ br_have (q_br q') = br_have (q_br q).
Proof.
  intros c q Hfl Hwrap Hmode Hlast.
  cbn [inf_loop14].
  unfold inf_step14, q_mode. rewrite Hmode.
  unfold inf_TYPE.
  rewrite (zr_eqb_nB c Hfl), (zr_eqb_nT c Hfl). cbn [orb].
  unfold inf_TYPEDO.
  rewrite (proj2 (Z.eqb_neq _ _) Hlast). cbn [negb].
  cbn [inf_loop14].
  set (q1 := qmode (qset_br q (br_bytebits (q_br q))) M_CHECK).
  assert (Hm1 : h_mode (s_hdr (q_st q1)) = M_CHECK) by reflexivity.
  assert (Hw1 : h_wrap (s_hdr (q_st q1)) = 0)
    by (unfold q1; cbn [q_st qmode qset_st qset_br set_mode s_hdr]; exact Hwrap).
  unfold inf_step14, q_mode. rewrite Hm1.
  rewrite (zr_raw_check q1 Hw1).
  rewrite (zr_raw_length (qmode q1 M_LENGTH)
             ltac:(unfold qmode; cbn [q_st qset_st set_mode s_hdr]; exact Hw1)).
  unfold inf_DONE.
  eexists. split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  reflexivity.
Qed.

End RtBudS.
