(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Trees DeflateLz Deflate InflateState Inflate DeflateApi2 DeflateGz DeflInitLib DeflInvBk.
Import -(notations) ZIface DeflateState Trees DeflateLz Deflate InflateState Inflate DeflateApi2 DeflateGz DeflInitLib DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DeflKeepSt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require RefuseArm.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainK.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelS ZArmsBridgeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 
 
Lemma dsz_of_bk : forall s' s, bk s' = bk s -> dsz s -> dsz s'.
Proof. intros s' s B Hz. unfold bk in B. injection B as _ _ _ _ _ E6 E7 E8. unfold dsz. rewrite E6, E7, E8. exact Hz. Qed.

Lemma tune_facts : forall ds g l n c ds' rc, deflateTune_m ds g l n c = (ds', rc) -> dleg ds /\ dsz ds -> def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros ds g l n c ds' rc E [Hd Hz]. unfold deflateTune_m in E. unfold dleg in *. rewrite Hd in E. injection E as <- _.
  split; [destruct ds; reflexivity| split; [destruct ds; exact Hd| destruct ds; exact Hz]].
Qed.

 
Lemma status_legal_reset : forall w, legalb (if w =? 2 then GZIP_STATE else INIT_STATE) = true.
Proof. intros w. destruct (w =? 2); reflexivity. Qed.
Lemma resetkeep_shape : forall s, deflateStateCheck s = false ->
  def_blks (fst (deflateResetKeep s)) = def_blks s /\ dleg (fst (deflateResetKeep s)).
Proof.
  intros s Hs. unfold deflateResetKeep. rewrite Hs. cbv zeta.
  destruct (Z.ltb (ds_wrap (set_pending_out (set_pending (set_strm s _) 0) 0)) 0);
    (split; [destruct s; reflexivity| apply dleg_sk; destruct s; cbn -[Z.eqb GZIP_STATE INIT_STATE legalb]; apply status_legal_reset]).
Qed.
Lemma lm_init_shape : forall s, def_blks (lm_init s) = def_blks s /\ sk (lm_init s) = sk s.
Proof.
  intros s. unfold lm_init. rewrite cfg_eta. cbv zeta.
  pose proof (bk_clear_hash (set_window_size s (2 * ds_w_size s))) as B0. pose proof (sk_clear_hash (set_window_size s (2 * ds_w_size s))) as K0.
  generalize B0 K0. generalize (clear_hash (set_window_size s (2 * ds_w_size s))). intros s1 B K.
  split.
  - transitivity (def_blks s1); [destruct s1; reflexivity|]. unfold bk in B. unfold def_blks.
    destruct s1, s; cbn in B |- *; injection B as E1 E2 E3 E4 E5 _ _ _; rewrite E1, E2, E3, E4, E5; reflexivity.
  - transitivity (sk s1); [destruct s1; reflexivity|]. rewrite K. destruct s; reflexivity.
Qed.
Lemma reset_facts0 : forall (full : bool) ds zc ds' zr,
  (if full then deflateReset_m ds zc else deflateResetKeep_m ds zc) = (ds', zr) -> dleg ds -> def_blks ds' = def_blks ds /\ dleg ds'.
Proof.
  intros full ds zc ds' zr E Hd.
  assert (Hc : deflateStateCheck (set_strm ds (cstrm_of_call zc)) = false) by (unfold dleg in Hd; destruct ds; exact Hd).
  assert (Eb : def_blks (set_strm ds (cstrm_of_call zc)) = def_blks ds) by (destruct ds; reflexivity).
  destruct (resetkeep_shape _ Hc) as [B1 D1]. rewrite Eb in B1.
  destruct full.
  - unfold deflateReset_m, deflateReset in E. destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst] in B1, D1.
    destruct (rc =? Z_OK); injection E as <- _; [| auto].
    destruct (lm_init_shape s1) as [B2 K2]. split; [rewrite B2; exact B1| eapply dleg_of_sk; [exact K2| exact D1]].
  - unfold deflateResetKeep_m in E. destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst] in B1, D1.
    injection E as <- _. auto.
Qed.
 
Lemma resetkeep_bk : forall s, bk (fst (deflateResetKeep s)) = bk s.
Proof.
  intros s. unfold deflateResetKeep. destruct (deflateStateCheck s); [reflexivity|]. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; destruct s; reflexivity.
Qed.
Lemma lm_init_bk : forall s, bk (lm_init s) = bk s.
Proof.
  intros s. unfold lm_init. rewrite cfg_eta. cbv zeta.
  pose proof (bk_clear_hash (set_window_size s (2 * ds_w_size s))) as B0.
  generalize B0. generalize (clear_hash (set_window_size s (2 * ds_w_size s))). intros s1 B.
  transitivity (bk s1); [destruct s1; reflexivity|]. rewrite B. destruct s; reflexivity.
Qed.
Lemma reset_bk131 : forall (full : bool) ds zc ds' zr,
  (if full then deflateReset_m ds zc else deflateResetKeep_m ds zc) = (ds', zr) -> bk ds' = bk ds.
Proof.
  intros full ds zc ds' zr E.
  assert (Eb : bk (set_strm ds (cstrm_of_call zc)) = bk ds) by (destruct ds; reflexivity).
  pose proof (resetkeep_bk (set_strm ds (cstrm_of_call zc))) as B1. rewrite Eb in B1.
  destruct full.
  - unfold deflateReset_m, deflateReset in E. destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst] in B1.
    destruct (rc =? Z_OK); injection E as <- _; [rewrite lm_init_bk; exact B1| exact B1].
  - unfold deflateResetKeep_m in E. destruct (deflateResetKeep (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst] in B1.
    injection E as <- _. exact B1.
Qed.
Lemma reset_facts131 : forall (full : bool) ds zc ds' zr,
  (if full then deflateReset_m ds zc else deflateResetKeep_m ds zc) = (ds', zr) -> dleg ds /\ dsz ds -> def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros full ds zc ds' zr E [Hd Hz]. destruct (reset_facts0 full ds zc ds' zr E Hd) as [B D].
  split; [exact B| split; [exact D| exact (dsz_of_bk _ _ (reset_bk131 full ds zc ds' zr E) Hz)]].
Qed.

 
Lemma prime_loop_shape : forall fuel s bits value, def_blks (deflatePrime_loop fuel s bits value) = def_blks s /\ sk (deflatePrime_loop fuel s bits value) = sk s.
Proof.
  induction fuel as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [split; reflexivity|].
  cbv zeta. unfold tr_flush_bits.
  match goal with |- context [bi_flush ?x] => set (s1 := x) end.
  assert (B1 : def_blks (bi_flush s1) = def_blks s).
  { transitivity (def_blks s1); [| subst s1; destruct s; reflexivity].
    pose proof (bk_bi_flush s1) as B. unfold bk in B. injection B as E1 E2 E3 E4 E5 _ _ _. unfold def_blks. rewrite E1, E2, E3, E4, E5. reflexivity. }
  assert (K1 : sk (bi_flush s1) = sk s) by (rewrite sk_bi_flush; subst s1; destruct s; reflexivity).
  destruct (_ =? 0); [split; [exact B1| exact K1]|].
  destruct (IH (bi_flush s1) (bits - (if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s))
               (Z.shiftr value (if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s))) as [B2 K2].
  split; [rewrite B2; exact B1| rewrite K2; exact K1].
Qed.
Lemma prime_loop_bk : forall fuel s bits value, bk (deflatePrime_loop fuel s bits value) = bk s.
Proof.
  induction fuel as [|f IH]; intros s bits value; cbn [deflatePrime_loop]; [reflexivity|].
  cbv zeta. unfold tr_flush_bits.
  match goal with |- context [bi_flush ?x] => set (s1 := x) end.
  assert (B1 : bk (bi_flush s1) = bk s) by (rewrite bk_bi_flush; subst s1; destruct s; reflexivity).
  destruct (_ =? 0); [exact B1|]. rewrite IH. exact B1.
Qed.
Lemma prime_facts131 : forall ds bits value ds' rc, deflatePrime_m ds bits value = (ds', rc) -> dleg ds /\ dsz ds -> def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros ds bits value ds' rc E [Hd Hz]. revert E. unfold deflatePrime_m. unfold dleg in Hd. rewrite Hd. cbv beta iota.
   
  generalize (prime_loop_bk 20 ds bits value). generalize (prime_loop_shape 20 ds bits value). generalize (deflatePrime_loop 20 ds bits value).
  intros l [B K] Bk.
  destruct (_ || _ || _)%bool; intros E; injection E as <- _; [split; [reflexivity| split; [exact Hd| exact Hz]]|].
  split; [exact B| split; [eapply dleg_of_sk; [exact K| exact Hd]| exact (dsz_of_bk _ _ Bk Hz)]].
Qed.

 
Lemma def_blks_of_bk : forall s' s, bk s' = bk s -> def_blks s' = def_blks s.
Proof. intros s' s B. unfold bk in B. injection B as E1 E2 E3 E4 E5 _ _ _. unfold def_blks. rewrite E1, E2, E3, E4, E5. reflexivity. Qed.
Lemma params_facts : forall gzh ds zc l st ds' zr, deflateParams_pm gzh ds zc l st = (ds', zr) -> dleg ds /\ dsz ds -> def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros gzh ds zc l st ds' zr E [D Hz]. destruct (deflateParams_pm_facts _ _ _ _ _ _ _ E D) as [B D'].
  split; [apply def_blks_of_bk; exact B| split; [exact D'| exact (dsz_of_bk _ _ B Hz)]].
Qed.
Lemma push_facts : forall gzh ds zc fl ds' zr, deflate_gm gzh ds zc fl = (ds', zr) -> dleg ds /\ dsz ds -> def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros gzh ds zc fl ds' zr E [D Hz]. destruct (deflate_gm_facts _ _ _ _ _ _ E D) as [B D'].
  split; [apply def_blks_of_bk; exact B| split; [exact D'| exact (dsz_of_bk _ _ B Hz)]].
Qed.
Lemma setdict_facts131' : forall ds zc dict ds' zr, deflateSetDictionary_m ds zc dict = (ds', zr) -> dleg ds /\ dsz ds -> def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros ds zc dict ds' zr E [D Hz]. destruct (setdict_facts _ _ _ _ _ E D) as [B D'].
  split; [apply def_blks_of_bk; exact B| split; [exact D'| exact (dsz_of_bk _ _ B Hz)]].
Qed.
Lemma setheader_facts' : forall ds hid ds' rc, deflateSetHeader_m ds hid = (ds', rc) -> dleg ds /\ dsz ds -> def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros ds hid ds' rc E [D Hz]. destruct (setheader_facts _ _ _ _ E D) as [B D'].
  split; [apply def_blks_of_bk; exact B| split; [exact D'| exact (dsz_of_bk _ _ B Hz)]].
Qed.

 


 


Lemma resetkeep14_rel : forall s, deflateStateCheck s = false ->
  def_blks (fst (Api14.deflateResetKeep14 s)) = def_blks (fst (deflateResetKeep s))
  /\ sk (fst (Api14.deflateResetKeep14 s)) = sk (fst (deflateResetKeep s))
  /\ bk (fst (Api14.deflateResetKeep14 s)) = bk (fst (deflateResetKeep s)).
Proof.
  intros s Hs. rewrite (Api14.deflateResetKeep_prefix s Hs). unfold Api14.deflateResetKeep14. rewrite Hs. cbv zeta. cbn [fst].
  

  generalize (Api14.rk_prefix s). intros x. destruct x. split; [| split]; DeflInitLib.vals_nf; reflexivity.
Qed.
Lemma set_matches_keep : forall s v, def_blks (set_matches s v) = def_blks s /\ sk (set_matches s v) = sk s /\ bk (set_matches s v) = bk s.
Proof. intros s v. destruct s. repeat split; reflexivity. Qed.



Lemma reset_bk : forall (full : bool) ds zc ds' zr,
  (if full then Api14.deflateReset14_m ds zc else Api14.deflateResetKeep14_m ds zc) = (ds', zr) -> bk ds' = bk ds.
Proof.
  intros full ds zc ds' zr E.
  assert (Ebk : bk (set_strm ds (cstrm_of_call zc)) = bk ds) by (destruct ds; reflexivity).
  pose proof (resetkeep_bk (set_strm ds (cstrm_of_call zc))) as BK1.
  pose proof (Api14.deflateResetKeep14_ret (set_strm ds (cstrm_of_call zc))) as RC.
  destruct (deflateStateCheck (set_strm ds (cstrm_of_call zc))) eqn:Hc.
  -  
    assert (E0 : Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc)) = (set_strm ds (cstrm_of_call zc), Z_STREAM_ERROR))
      by (unfold Api14.deflateResetKeep14; rewrite Hc; reflexivity).
    destruct full; [unfold Api14.deflateReset14_m, Api14.deflateReset14 in E| unfold Api14.deflateResetKeep14_m in E];
      rewrite E0 in E; cbv beta iota in E.
    + replace (Z_STREAM_ERROR =? Z_OK) with false in E by reflexivity. cbv beta iota in E. injection E as <- _. exact Ebk.
    + injection E as <- _. exact Ebk.
  - destruct (resetkeep14_rel _ Hc) as (_ & _ & RBK).
    destruct full.
    + unfold Api14.deflateReset14_m, Api14.deflateReset14 in E.
      destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst snd] in RBK, RC.
      subst rc. rewrite Z.eqb_refl in E. injection E as <- _.
      rewrite ZLogCompress.lm_init14_eq, lm_init_bk.
      destruct (set_matches_keep s1 0) as (_ & _ & MBK). rewrite MBK, RBK, BK1. exact Ebk.
    + unfold Api14.deflateResetKeep14_m in E.
      destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst snd] in RBK, RC.
      injection E as <- _. rewrite RBK, BK1. exact Ebk.
Qed.

Lemma reset_facts : forall (full : bool) ds zc ds' zr,
  (if full then Api14.deflateReset14_m ds zc else Api14.deflateResetKeep14_m ds zc) = (ds', zr) -> dleg ds /\ dsz ds ->
  def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros full ds zc ds' zr E [Hd Hz].
  assert (Hc : deflateStateCheck (set_strm ds (cstrm_of_call zc)) = false) by (unfold dleg in Hd; destruct ds; exact Hd).
  assert (Eb : def_blks (set_strm ds (cstrm_of_call zc)) = def_blks ds) by (destruct ds; reflexivity).
  assert (Ebk : bk (set_strm ds (cstrm_of_call zc)) = bk ds) by (destruct ds; reflexivity).
  destruct (resetkeep14_rel _ Hc) as (RB & RK & RBK).
  destruct (resetkeep_shape _ Hc) as [B1 D1]. pose proof (resetkeep_bk (set_strm ds (cstrm_of_call zc))) as BK1.
  assert (RC : snd (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) = Z_OK)
    by (rewrite Api14.deflateResetKeep14_ret, Hc; reflexivity).
  destruct full.
  - unfold Api14.deflateReset14_m, Api14.deflateReset14 in E.
    destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst snd] in RB, RK, RBK, RC.
    subst rc. rewrite Z.eqb_refl in E. injection E as <- _.
    rewrite ZLogCompress.lm_init14_eq.
    destruct (lm_init_shape (set_matches s1 0)) as [B2 K2]. pose proof (lm_init_bk (set_matches s1 0)) as BK2.
    destruct (set_matches_keep s1 0) as (MB & MK & MBK).
    split; [rewrite B2, MB, RB, B1; exact Eb|].
    split; [eapply dleg_of_sk; [rewrite K2, MK; exact RK| exact D1]|].
    eapply dsz_of_bk; [rewrite BK2, MBK, RBK, BK1; exact Ebk| exact Hz].
  - unfold Api14.deflateResetKeep14_m in E.
    destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s1 rc] eqn:ER. cbn [fst snd] in RB, RK, RBK, RC.
    injection E as <- _.
    split; [rewrite RB, B1; exact Eb|].
    split; [eapply dleg_of_sk; [exact RK| exact D1]| eapply dsz_of_bk; [rewrite RBK, BK1; exact Ebk| exact Hz]].
Qed.

 
Lemma pend_to_start_keep : forall s,
  def_blks (Api14.pend_to_start s) = def_blks s /\ sk (Api14.pend_to_start s) = sk s /\ bk (Api14.pend_to_start s) = bk s.
Proof. intros s. unfold Api14.pend_to_start. destruct (negb _); [destruct s; repeat split; reflexivity| repeat split; reflexivity]. Qed.

Lemma prime_facts : forall ds bits value ds' rc, Api14.deflatePrime14_m ds bits value = (ds', rc) -> dleg ds /\ dsz ds ->
  def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros ds bits value ds' rc E [Hd Hz]. revert E. unfold Api14.deflatePrime14_m. unfold dleg in Hd. rewrite Hd. cbv beta iota zeta.
  destruct (pend_to_start_keep ds) as (PB & PK & PBK). revert PB PK PBK.
  generalize (Api14.pend_to_start ds). intros p PB PK PBK.
  generalize (prime_loop_bk 20 p bits value). generalize (prime_loop_shape 20 p bits value). generalize (deflatePrime_loop 20 p bits value).
  intros l [B K] Bk.
  destruct (_ || _)%bool; [intros E; injection E as <- _; split; [reflexivity| split; [exact Hd| exact Hz]]|].
  destruct (_ <? _); intros E; injection E as <- _.
  - split; [exact PB| split; [eapply dleg_of_sk; [exact PK| exact Hd]| exact (dsz_of_bk _ _ PBK Hz)]].
  - split; [rewrite B; exact PB|]. split; [eapply dleg_of_sk; [rewrite K; exact PK| exact Hd]|].
    eapply dsz_of_bk; [rewrite Bk; exact PBK| exact Hz].
Qed.

 
Lemma setdict_facts' : forall ds zc dict ds' zr, Api14.deflateSetDictionary14_m ds zc dict = (ds', zr) -> dleg ds /\ dsz ds ->
  def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros ds zc dict ds' zr E [D Hz]. unfold Api14.deflateSetDictionary14_m in E.
  destruct (_ && _)%bool; [| exact (setdict_facts131' _ _ _ _ _ E (conj D Hz))].
  injection E as <- _.
  split; [destruct ds; reflexivity|]. split; [unfold dleg in *; destruct ds; exact D| destruct ds; exact Hz].
Qed.



Lemma params_facts_g : forall (b : bool) z gzh ds zc l st ds' zr,
  (if b then (ds, zret0 z Z_BUF_ERROR) else deflateParams_pm gzh ds zc l st) = (ds', zr) -> dleg ds /\ dsz ds ->
  def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros b z gzh ds zc l st ds' zr E D.
  destruct b; [injection E as <- _; split; [reflexivity| exact D]| exact (params_facts _ _ _ _ _ _ _ E D)].
Qed.
Lemma push_facts_g : forall (b : bool) z gzh ds zc fl ds' zr,
  (if b then (ds, zret0 z Z_BUF_ERROR) else deflate_gm gzh ds zc fl) = (ds', zr) -> dleg ds /\ dsz ds ->
  def_blks ds' = def_blks ds /\ (dleg ds' /\ dsz ds').
Proof.
  intros b z gzh ds zc fl ds' zr E D.
  destruct b; [injection E as <- _; split; [reflexivity| exact D]| exact (push_facts _ _ _ _ _ _ E D)].
Qed.

 
Lemma lor_DEF_USED_u64 : forall a, 0 <= a < 2^64 -> 0 <= Z.lor a DEF_USED < 2^64.
Proof.
  intros a Ha. unfold DEF_USED. split; [apply Z.lor_nonneg; lia|].
  destruct (Z.eq_dec a 0) as [->|Hz]; [vm_compute; reflexivity|].
  apply Z.log2_lt_pow2; [pose proof (proj2 (Z.lor_nonneg a 256) ltac:(lia)); assert (Z.lor a 256 <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia); lia|].
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt; [apply Z.log2_lt_pow2; lia| vm_compute; reflexivity].
Qed.
Lemma land_lnot_u64 : forall a c, 0 <= a < 2^64 -> 0 <= c -> 0 <= Z.land a (Z.lnot c) < 2^64.
Proof.
  intros a c Ha Hc. split; [apply Z.land_nonneg; lia|].
  destruct (Z.eq_dec (Z.land a (Z.lnot c)) 0) as [->|Hz]; [lia|].
  assert (E : a = Z.land a (Z.ones 64)) by (rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
  rewrite E at 1. rewrite <- Z.land_assoc.
  assert (Hb : 0 <= Z.land (Z.ones 64) (Z.lnot c)) by (rewrite <- Z.ldiff_land; apply Z.ldiff_nonneg; left; unfold Z.ones; vm_compute; discriminate).
  pose proof (proj2 (Z.land_nonneg a (Z.land (Z.ones 64) (Z.lnot c))) ltac:(lia)) as Hn.
  rewrite E, <- Z.land_assoc in Hz.
  assert (Ha0 : a <> 0) by (intros ->; rewrite Z.land_0_l in Hz; congruence).
  apply Z.log2_lt_pow2; [lia|]. eapply Z.le_lt_trans; [apply Z.log2_land; lia|].
  eapply Z.le_lt_trans; [apply Z.le_min_l|]. apply Z.log2_lt_pow2; lia.
Qed.

 
 
 
Section P.
  Theorem arm5_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 5%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_tune.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armG_specP X (8 + GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
     
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    match goal with E : deflateTune_m _ _ _ _ _ = (?ds', ?rc) |- _ => destruct (tune_facts _ _ _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
    asteps_k.
  Qed.

  Theorem arm13_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 13%N.
  Proof.
     
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_reset_r2.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armG_specP X (8 + GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    lazymatch goal with E : Api14.deflateReset14_m _ _ = (?ds', ?zr) |- _ => destruct (reset_facts true _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate
      | match goal with |- 0 <= (if ?b then _ else _) < _ => destruct b; [apply land_lnot_u64; [exact Hn64| cbv; discriminate]| exact Hn64] end|].
    asteps_k.
  Qed.

   
  Lemma prime_pre_facts : forall (c : bool) d1 z hn zc d2 z6 hn1 rrc,
    (if c then let '(dsr, zr) := Api14.deflateReset14_m d1 zc in (dsr, zr_strm zr, Z.land hn (Z.lnot DEF_USED), zr_rc zr) else (d1, z, hn, Z_OK))
      = (d2, z6, hn1, rrc) ->
    dleg d1 /\ dsz d1 -> 0 <= hn < 2^64 -> (def_blks d2 = def_blks d1 /\ (dleg d2 /\ dsz d2)) /\ 0 <= hn1 < 2^64.
  Proof.
    intros c d1 z hn zc d2 z6 hn1 rrc E Hdl Hn64. revert E. destruct c.
    - destruct (Api14.deflateReset14_m d1 zc) as [dsr zr] eqn:ER. intros E. injection E as <- <- <- <-.
      split; [exact (reset_facts true _ _ _ _ ER Hdl)| apply land_lnot_u64; [exact Hn64| cbv; discriminate]].
    - intros E. injection E as <- <- <- <-. split; [split; [reflexivity| exact Hdl]| exact Hn64].
  Qed.

  Theorem arm9_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 9%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_prime.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armG_specP X (8 + GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    all: cbn [WDEFt] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    all: lazymatch goal with E : (if ?c then _ else _) = (?d2, ?z6, ?hn1, ?rrc) |- _ =>
           destruct (prime_pre_facts _ _ _ _ _ _ _ _ _ E Hdl Hn64) as [[HB HD] Hh1] end.
    -  
      eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
      asteps_k.
    -  
      lazymatch goal with E2 : Api14.deflatePrime14_m _ _ _ = (?ds2, ?rc) |- _ => destruct (prime_facts _ _ _ _ _ E2 HD) as [HB2 HD2] end.
      eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB2, HB; reflexivity| reflexivity| exact HD2| cbv; split; discriminate| exact Hh1|].
      asteps_k.
  Qed.
  Theorem arm4_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 4%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_params_r2. unfold note_msg.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armG_specP X (10 + GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
     
    eapply (armGH_hstore_relock _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| reflexivity| reflexivity| exact Hdl| cbv; split; discriminate
      | apply lor_DEF_USED_u64; exact Hn64|]. intros H' HH'.
    hsteps.
    all: try apply RefuseArm.armGH_refuse.    
    lazymatch goal with E : deflateParams_pm _ _ _ _ _ = (?ds', ?zr) |- _ => destruct (params_facts _ _ _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armGH_hstore _ X _ d0 H'); [exact Hs| rewrite HH'; reflexivity| rewrite HH'; reflexivity| rewrite HH'; reflexivity| cbn [obj_blks]; rewrite HB; reflexivity
      | reflexivity| exact HD| cbv; split; discriminate| apply lor_DEF_USED_u64; exact Hn64|].
    asteps_k.
  Qed.

  Theorem arm6_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 6%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_setdict.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armG_specP X (8 + GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    lazymatch goal with E : Api14.deflateSetDictionary14_m _ _ _ = (?ds', ?zr) |- _ => destruct (setdict_facts' _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
    asteps_k.
  Qed.

  Theorem arm10_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 10%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_push_r2. unfold note_msg, note_counters.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armG_specP X (12 + 2 * GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps.
    all: try apply RefuseArm.armGH_refuse.    
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    lazymatch goal with E : deflate_gm _ _ _ _ = (?ds', ?zr) |- _ => destruct (push_facts _ _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate
      | apply lor_DEF_USED_u64; exact Hn64|].
    asteps_k.
  Qed.
   
  Ltac hstep8 := first [ lazymatch goal with |- armGH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) _) _ => apply armGH_ret_bind; cbv beta iota end | hstep ].
  Ltac hsteps8 := repeat hstep8.

  Theorem arm8_P (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armPZ 8%N.
  Proof.
    intros d0 X D L HR. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_header.
    unfold DslPrimD.dsl_cstr, hd_new.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armG_specP X (8 + GZCLOSE_TICKS_S) d0 _ D L P); [cbv; discriminate|].
    apply (armG_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    hsteps8.
    all: cbn [WDEFt] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    -  
      lazymatch goal with E : Api14.deflateReset14_m _ _ = (?dsr, ?zr) |- _ => destruct (reset_facts true _ _ _ _ E Hdl) as [HB HD] end.
      eapply (armGH_hstore_relock _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate
        | apply land_lnot_u64; [exact Hn64| cbv; discriminate]|]. intros H' HH'.
      hsteps8. apply armGH_zalloc; intros ok.
      hsteps8;
        lazymatch goal with E : deflateSetHeader_m _ _ = (?ds2, ?rc) |- _ => destruct (setheader_facts' _ _ _ _ E HD) as [HB2 HD2] end;
        (eapply (armGH_hstore _ X _ d0 H'); [exact Hs| rewrite HH'; reflexivity| rewrite HH'; reflexivity| rewrite HH'; reflexivity| cbn [obj_blks]; rewrite HB2; reflexivity
          | reflexivity| exact HD2| cbv; split; discriminate| apply land_lnot_u64; [exact Hn64| cbv; discriminate]|]);
        asteps_k.
    -  
      lazymatch goal with E : Api14.deflateReset14_m _ _ = (?dsr, ?zr) |- _ => destruct (reset_facts true _ _ _ _ E Hdl) as [HB HD] end.
      eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
      apply armG_ret_bind. cbv beta iota. asteps_k.
    -  
      apply armGH_zalloc; intros ok.
      hsteps8;
        lazymatch goal with E : deflateSetHeader_m _ _ = (?ds2, ?rc) |- _ => destruct (setheader_facts' _ _ _ _ E Hdl) as [HB2 HD2] end;
        (eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB2; reflexivity| reflexivity| exact HD2| cbv; split; discriminate| exact Hn64|]);
        asteps_k.
  Qed.
End P.



 
 
 
Section L.
  Theorem arm5_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 5%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_tune.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armQ_specL X (8 + GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    match goal with E : deflateTune_m _ _ _ _ _ = (?ds', ?rc) |- _ => destruct (tune_facts _ _ _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
    lsteps_k.
  Qed.

  Theorem arm13_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 13%N.
  Proof.
     
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_reset_r2.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armQ_specL X (8 + GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    lazymatch goal with E : Api14.deflateReset14_m _ _ = (?ds', ?zr) |- _ => destruct (reset_facts true _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate
      | match goal with |- 0 <= (if ?b then _ else _) < _ => destruct b; [apply land_lnot_u64; [exact Hn64| cbv; discriminate]| exact Hn64] end|].
    lsteps_k.
  Qed.
  Theorem arm9_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 9%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_prime.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armQ_specL X (8 + GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    all: cbn [WDEFt] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    all: lazymatch goal with E : (if ?c then _ else _) = (?d2, ?z6, ?hn1, ?rrc) |- _ =>
           destruct (prime_pre_facts _ _ _ _ _ _ _ _ _ E Hdl Hn64) as [[HB HD] Hh1] end.
    - eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
      lsteps_k.
    - lazymatch goal with E2 : Api14.deflatePrime14_m _ _ _ = (?ds2, ?rc) |- _ => destruct (prime_facts _ _ _ _ _ E2 HD) as [HB2 HD2] end.
      eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB2, HB; reflexivity| reflexivity| exact HD2| cbv; split; discriminate| exact Hh1|].
      lsteps_k.
  Qed.
  Theorem arm4_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 4%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_params_r2. unfold note_msg.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armQ_specL X (10 + GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
     
    eapply (armQH_hstore_relock _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| reflexivity| reflexivity| exact Hdl| cbv; split; discriminate
      | apply lor_DEF_USED_u64; exact Hn64|]. intros H' HH'.
    lhsteps.
    all: try apply RefuseArm.armQH_refuse.    
    lazymatch goal with E : deflateParams_pm _ _ _ _ _ = (?ds', ?zr) |- _ => destruct (params_facts _ _ _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armQH_hstore _ X _ d0 H'); [exact Hs| rewrite HH'; reflexivity| rewrite HH'; reflexivity| rewrite HH'; reflexivity| cbn [obj_blks]; rewrite HB; reflexivity
      | reflexivity| exact HD| cbv; split; discriminate| apply lor_DEF_USED_u64; exact Hn64|].
    lsteps_k.
  Qed.

  Theorem arm6_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 6%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_setdict.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armQ_specL X (8 + GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    lazymatch goal with E : Api14.deflateSetDictionary14_m _ _ _ = (?ds', ?zr) |- _ => destruct (setdict_facts' _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
    lsteps_k.
  Qed.

  Theorem arm10_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 10%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_push_r2. unfold note_msg, note_counters.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armQ_specL X (12 + 2 * GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps.
    all: try apply RefuseArm.armQH_refuse.    
    cbn [WDEFt] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    lazymatch goal with E : deflate_gm _ _ _ _ = (?ds', ?zr) |- _ => destruct (push_facts _ _ _ _ _ _ E Hdl) as [HB HD] end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate
      | apply lor_DEF_USED_u64; exact Hn64|].
    lsteps_k.
  Qed.
   
  Ltac lhstep8 := first [ lazymatch goal with |- armQH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) _) _ => apply armQH_ret_bind; cbv beta iota end | lhstep ].
  Ltac lhsteps8 := repeat lhstep8.

  Theorem arm8_L (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : armLZ 8%N.
  Proof.
    intros d0 X D L HR HX. pose proof HR as (P & _ & _). unfold z_stepD_allP. cbn [z_stepD_all]. unfold op_def_header.
    unfold DslPrimD.dsl_cstr, hd_new.
    assert (HGZT : GZCLOSE_TICKS_S = 15) by reflexivity.
    apply (armQ_specL X (8 + GZCLOSE_TICKS_S) d0 _ D L P HX); [cbv; discriminate|].
    apply (armQ_want_def_lock GZ); [lia| cbv; discriminate| exact HR|]. intros w H Hw.
    lhsteps8.
    all: cbn [WDEFt] in Hw; destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & Hdl).
    -  
      lazymatch goal with E : Api14.deflateReset14_m _ _ = (?dsr, ?zr) |- _ => destruct (reset_facts true _ _ _ _ E Hdl) as [HB HD] end.
      eapply (armQH_hstore_relock _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate
        | apply land_lnot_u64; [exact Hn64| cbv; discriminate]|]. intros H' HH'.
      lhsteps8. apply armQH_zalloc; intros ok.
      lhsteps8;
        lazymatch goal with E : deflateSetHeader_m _ _ = (?ds2, ?rc) |- _ => destruct (setheader_facts' _ _ _ _ E HD) as [HB2 HD2] end;
        (eapply (armQH_hstore _ X _ d0 H'); [exact Hs| rewrite HH'; reflexivity| rewrite HH'; reflexivity| rewrite HH'; reflexivity| cbn [obj_blks]; rewrite HB2; reflexivity
          | reflexivity| exact HD2| cbv; split; discriminate| apply land_lnot_u64; [exact Hn64| cbv; discriminate]|]);
        lsteps_k.
    -  
      lazymatch goal with E : Api14.deflateReset14_m _ _ = (?dsr, ?zr) |- _ => destruct (reset_facts true _ _ _ _ E Hdl) as [HB HD] end.
      eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact HD| cbv; split; discriminate| exact Hn64|].
      apply armQ_ret_bind. cbv beta iota. lsteps_k.
    -  
      apply armQH_zalloc; intros ok.
      lhsteps8;
        lazymatch goal with E : deflateSetHeader_m _ _ = (?ds2, ?rc) |- _ => destruct (setheader_facts' _ _ _ _ E Hdl) as [HB2 HD2] end;
        (eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB2; reflexivity| reflexivity| exact HD2| cbv; split; discriminate| exact Hn64|]);
        lsteps_k.
  Qed.
End L.

 
 
 
Theorem armPS_4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 4%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm4_P GZ)]. Qed.

Theorem armLS_4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 4%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm4_L GZ)]. Qed.

Theorem armPS_5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 5%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm5_P GZ)]. Qed.

Theorem armLS_5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 5%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm5_L GZ)]. Qed.

Theorem armPS_6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 6%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm6_P GZ)]. Qed.

Theorem armLS_6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 6%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm6_L GZ)]. Qed.

Theorem armPS_8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 8%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm8_P GZ)]. Qed.

Theorem armLS_8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 8%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm8_L GZ)]. Qed.

Theorem armPS_9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 9%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm9_P GZ)]. Qed.

Theorem armLS_9 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 9%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm9_L GZ)]. Qed.

Theorem armPS_10 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 10%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm10_P GZ)]. Qed.

Theorem armLS_10 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 10%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm10_L GZ)]. Qed.

Theorem armPS_13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc 13%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armPS_of_PZ; [lia| exact (arm13_P GZ)]. Qed.

Theorem armLS_13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall sc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc 13%N.
Proof. intros GZ. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsBridgeS.armLS_of_LZ; [lia| exact (arm13_L GZ)]. Qed.
