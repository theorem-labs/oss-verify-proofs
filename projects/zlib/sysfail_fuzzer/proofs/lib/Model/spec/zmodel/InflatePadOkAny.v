(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateInv InflateInvC InflateGarb InfcLoop InflatePadObliv
  InflatePadOblivInput InflatePadOblivFast InfcDispatchMono InflatePadOblivLoop.
Import ListNotations.
Local Open Scope Z_scope.

 

Definition padobl_any_stmt : Prop :=
  forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (p : list Z) (w : iw),
    0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
    inf_loop iv flush (InflatePadObliv.spad p w)
    = (fst (inf_loop iv flush w), InflatePadObliv.spad p (snd (inf_loop iv flush w))).

Definition loop_next_mono_stmt : Prop :=
  forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
    0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w ->
    ir_next (w_r w) <= ir_next (w_r (snd (inf_loop iv flush w))).

Definition loop_cnext_mono_stmt : Prop :=
  forall (iv : ivariant) (flush NI NO WN TOT0 : Z) (w : iw),
    0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> pinvc NI NO WN TOT0 w -> ic_next_in (w_c w) <= ir_next (w_r w) ->
    ic_next_in (w_c w) <= ic_next_in (w_c (snd (inf_loop iv flush w))).

 
Section Loop.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.

  Lemma pc_of_pinvc : forall w, pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) -> Pc w.
  Proof.
    intros w PI N4. destruct PI as (_ & LR & _). unfold LRNGq in LR.
    destruct LR as (SR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N0 & H0 & NH & P0 & L0 & PL & _).
    pose proof (srngq_len _ SR) as LEN.
    unfold Pc. split; [exact N4|]. split; [exact H0|]. split; [exact L0 | exact LEN].
  Qed.

  Lemma iterK_padany : forall (p : list Z) n w, pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
    iterK_nat n (gstep iv flush) (spad p w)
    = match iterK_nat n (gstep iv flush) w with inl w' => inl (spad p w') | inr (st, w') => inr (st, spad p w') end.
  Proof.
    intros p n. induction n as [|n IH]; intros w PI N4; [reflexivity|].
    rewrite !iterK_gstep_S.
    rewrite (dispatch_spad p iv flush w (pc_of_pinvc w PI N4)).
    pose proof (dispatch_next_mono iv flush NI NO WN TOT0 w NI32 NO32 PI) as Mo.
    destruct (dispatch_okc iv flush NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
    destruct (dispatch iv flush w) as [u w'|w'|rc w']; cbn [fres]; [| reflexivity| reflexivity].
    cbn [apostc] in A. destruct A as [PI' _]. cbn [ares_w] in Mo. apply IH; [exact PI'| lia].
  Qed.

  Theorem pad_obliv_any : forall (p : list Z) w, pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
    inf_loop iv flush (spad p w) = (fst (inf_loop iv flush w), spad p (snd (inf_loop iv flush w))).
  Proof.
    intros p w PI N4. rewrite !inf_loop_iter.
    change (gfuel (spad p w)) with (gfuel w).
    rewrite (iterK_padany p _ w PI N4). destruct (iterK_nat _ _ w) as [w'|[st w']]; reflexivity.
  Qed.

   
  Lemma iterK_mono : forall n0 n1, n1 <= n0 -> forall n w, pinvc NI NO WN TOT0 w -> Mc n0 n1 w ->
    match iterK_nat n (gstep iv flush) w with inl w' => Mc n0 n1 w' | inr (_, w') => Mc n0 n1 w' end.
  Proof.
    intros n0 n1 N n. induction n as [|n IH]; intros w PI H; [exact H|].
    rewrite iterK_gstep_S.
    pose proof (dispatch_mono iv flush NI NO WN TOT0 NI32 NO32 n0 n1 N w PI H) as Mo.
    destruct (dispatch_okc iv flush NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
    destruct (dispatch iv flush w) as [u w'|w'|rc w']; cbn [ares_w] in Mo; [| exact Mo | exact Mo].
    cbn [apostc] in A. destruct A as [PI' _]. exact (IH w' PI' Mo).
  Qed.

  Lemma loop_mono : forall n0 n1, n1 <= n0 -> forall w, pinvc NI NO WN TOT0 w -> Mc n0 n1 w ->
    Mc n0 n1 (snd (inf_loop iv flush w)).
  Proof.
    intros n0 n1 N w PI H. rewrite inf_loop_iter.
    pose proof (iterK_mono n0 n1 N (Z.to_nat (gfuel w)) w PI H) as R.
    destruct (iterK_nat _ _ w) as [w'|[st w']]; exact R.
  Qed.
End Loop.

 
Lemma padobl_any : padobl_any_stmt.
Proof.
  intros iv flush NI NO WN TOT0 p w N32 O32 PI N4. exact (pad_obliv_any iv flush NI NO WN TOT0 N32 O32 p w PI N4).
Qed.

Lemma loop_next_mono : loop_next_mono_stmt.
Proof.
  intros iv flush NI NO WN TOT0 w N32 O32 PI.
  assert (H : Mc (ir_next (w_r w)) (Z.min (ic_next_in (w_c w)) (ir_next (w_r w))) w)
    by (unfold Mc; split; [apply Z.le_refl | apply Z.le_min_l]).
  exact (proj1 (loop_mono iv flush NI NO WN TOT0 N32 O32 _ _ (Z.le_min_r _ _) w PI H)).
Qed.

Lemma loop_cnext_mono : loop_cnext_mono_stmt.
Proof.
  intros iv flush NI NO WN TOT0 w N32 O32 PI C.
  assert (H : Mc (ic_next_in (w_c w)) (ic_next_in (w_c w)) w) by (unfold Mc; split; [exact C | apply Z.le_refl]).
  exact (proj2 (loop_mono iv flush NI NO WN TOT0 N32 O32 _ _ (Z.le_refl _) w PI H)).
Qed.
