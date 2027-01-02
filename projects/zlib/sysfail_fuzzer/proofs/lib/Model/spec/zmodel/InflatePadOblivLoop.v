(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateInv InflateInvC InflateGarb InfcLoop InflatePadObliv
  InflatePadOblivInput.
Import ListNotations.
Local Open Scope Z_scope.

Lemma srngq_len : forall s, SRNGq s -> 0 <= is_length s.
Proof. intros s H. unfold SRNGq in H. repeat match goal with H : _ /\ _ |- _ => destruct H end. assumption. Qed.

Section Loop.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z) (p : list Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
   
  Hypothesis SMALL : NO < 258 \/ NI < 10.

  Lemma ps_of_pinvc : forall w, pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) -> Ps 4 w.
  Proof.
    intros w PI N4. destruct PI as (_ & LR & _). unfold LRNGq in LR.
    destruct LR as (SR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N0 & H0 & NH & P0 & L0 & PL & _).
    pose proof (srngq_len _ SR) as LEN. clear SR.
    unfold Ps. split; [exact N4|]. split; [exact H0|]. split; [| exact LEN]. split; [exact L0|].
    destruct SMALL as [S1|S1]; [left; lia| right; lia].
  Qed.

  Lemma iterK_padobliv : forall n w, pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
    iterK_nat n (gstep iv flush) (spad p w)
    = match iterK_nat n (gstep iv flush) w with inl w' => inl (spad p w') | inr (st, w') => inr (st, spad p w') end.
  Proof.
    induction n as [|n IH]; intros w PI N4; [reflexivity|].
    rewrite !iterK_gstep_S.
    destruct (kQ_dispatch p iv flush 4 ltac:(lia) w (ps_of_pinvc w PI N4)) as [Q C]. rewrite C.
    destruct (dispatch_okc iv flush NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
    destruct (dispatch iv flush w) as [u w'|w'|rc w']; cbn [fres]; [| reflexivity| reflexivity].
    cbn [apostc] in A. destruct A as [PI' _]. apply IH; [exact PI'| exact Q].
  Qed.

   
  Theorem pad_obliv : forall w, pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
    inf_loop iv flush (spad p w) = (fst (inf_loop iv flush w), spad p (snd (inf_loop iv flush w))).
  Proof.
    intros w PI N4. rewrite !inf_loop_iter.
    change (gfuel (spad p w)) with (gfuel w).
    rewrite (iterK_padobliv _ w PI N4). destruct (iterK_nat _ _ w) as [w'|[st w']]; reflexivity.
  Qed.
End Loop.

Section LoopOk.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z) (p : list Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.

   
  Lemma spad_fixed_loop : forall w, spad p w = w -> spad p (snd (inf_loop iv flush w)) = snd (inf_loop iv flush w).
  Proof.
    intros w E. pose proof (inf_loop_input iv flush w) as II.
    destruct (snd (inf_loop iv flush w)) as [s' c' r'] eqn:EW. cbn [w_c] in II.
    assert (AP : arr_padp p (ic_input (w_c w)) = ic_input (w_c w)).
    { apply (f_equal (fun w => ic_input (w_c w))) in E. exact E. }
    unfold spad, cpad. cbn [w_s w_c w_r]. rewrite II, AP, <- II. destruct c'; reflexivity.
  Qed.

   
  Theorem pad_obliv_ok : forall w, pinvc NI NO WN TOT0 w -> 4 <= ir_next (w_r w) ->
    (NO < 258 \/ NI < 10) \/ spad p w = w ->
    inf_loop iv flush (spad p w) = (fst (inf_loop iv flush w), spad p (snd (inf_loop iv flush w))).
  Proof.
    intros w PI N4 [S|E].
    - exact (pad_obliv iv flush NI NO WN TOT0 p NI32 NO32 S w PI N4).
    - rewrite (spad_fixed_loop w E). rewrite E. destruct (inf_loop iv flush w); reflexivity.
  Qed.
End LoopOk.



Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
