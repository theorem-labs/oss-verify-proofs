(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  Prog ZIface InflateState InflateArms Inflate InflateInv InflateInvC GzHeader InflateHead InflateIeq InflateIeqH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeqHW InflateIeqLoopC InflateHmBridge.
Local Open Scope Z_scope.

 
Lemma seqx_hlenq : forall chk s1 s2, SEQX chk s1 s2 -> hlenq s1 s2.
Proof. intros chk s1 s2 S H. exact (proj1 (proj2 (proj2 S)) (or_intror H)). Qed.
Lemma seq_hlenq : forall ist s', SEQ ist s' -> hlenq ist s'.
Proof. intros ist s' S. exact (seqx_hlenq _ _ _ S). Qed.



Lemma idisp_hl : forall fl, InflateIeqHW.IDISP_HL ivar_16 fl.
Proof.
  intros fl NI NO WN TOT0 s1 s2 c d r PI SQ _.
  pose proof PI as ((NI32 & NO32) & _).
  pose proof (InflateIeqLoopC.I_dispatchc ivar_16 fl NI NO WN TOT0 NI32 NO32 eq_refl s1 s2 c d r PI SQ) as R.
  destruct (dispatch ivar_16 fl (mkW s1 c r)) as [a1 w1|w1|rc1 w1];
    destruct (dispatch ivar_16 fl (mkW s2 (cdt c d) r)) as [a2 w2|w2|rc2 w2]; cbn [RREL] in R; try contradiction;
    cbn [InflateHmBridge.rstate].
  - destruct R as (_ & _ & _ & S). exact (seqx_hlenq _ _ _ S).
  - destruct R as (_ & _ & S). exact (seqx_hlenq _ _ _ S).
  - destruct R as (_ & _ & _ & S). exact (seqx_hlenq _ _ _ S).
Qed.

 
Lemma lv_so_length : forall flush w a s', InflateHmBridge.lv_so flush w a = Some s' -> is_length s' = is_length (w_s w).
Proof.
  intros flush w a s' E. destruct (InflateHmBridge.lv_pre_fields w) as (_ & _ & _ & _ & El & _).
  unfold InflateHmBridge.lv_so in E.
  destruct (InflateHmBridge.lv_need flush w); [| injection E as <-; exact El].
  destruct (is_window_blk (fst (InflateHmBridge.lv_pre w))).
  - injection E as <-. edestruct InflateHmBridge.uw_core_fields as (_ & _ & _ & _ & _ & _ & _ & F8). rewrite F8. exact El.
  - destruct a as [[b g]|]; [| discriminate E]. injection E as <-.
    edestruct InflateHmBridge.uw_core_fields as (_ & _ & _ & _ & _ & _ & _ & F8). rewrite F8.
    destruct (fst (InflateHmBridge.lv_pre w)); exact El.
Qed.

 
Theorem hm_exit_len : forall iv {St} (hooks : zhooks St) s zc flush hd st x st',
  inflateStateCheck s = false ->
  inflate_hm iv hooks s zc flush hd st = MRet (x, st') ->
  hlen_live (is_mode (fst (fst x))) = true ->
  exists stop w, inf_loop_h iv flush (InflateHmBridge.went s zc, hd) = (stop, (w, snd x))
    /\ is_length (fst (fst x)) = is_length (w_s w) /\ is_mode (fst (fst x)) = is_mode (w_s w).
Proof.
  intros iv St hooks s zc flush hd st x st' Hc H HL.
  rewrite (InflateHmBridge.inflate_hm_went iv hooks s zc flush hd Hc) in H.
  destruct (inf_loop_h iv flush (InflateHmBridge.went s zc, hd)) as [stop [w hd1]] eqn:EL.
  destruct stop as [|rc].
  - unfold sbind in H. destruct (inf_leave_h hooks flush w st) as [[r st1]| | |] eqn:EH; cbn [mbind] in H;
      try discriminate H.
    unfold sret in H. injection H as <- _. cbn [fst snd] in HL |- *.
    destruct (InflateHmBridge.inf_leave_h_ret hooks flush w st r st1 EH) as [a ->].
    destruct (InflateHmBridge.lv_so flush w a) as [s'|] eqn:SO; cbn [InflateHmBridge.lv_fin fst] in HL |- *.
    + exists SLeave, w. split; [reflexivity|].
      split; [exact (lv_so_length flush w a s' SO)| exact (InflateHmBridge.lv_so_mode flush w a s' SO)].
    + exfalso. cbn in HL. discriminate HL.
  - unfold sret in H. injection H as <- _. cbn [fst snd]. exists (SRet rc), w. split; [reflexivity| split; reflexivity].
Qed.
