(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 
Definition ikp (s : inflate_state) : N * option N * Z * Z := (is_self_blk s, is_window_blk s, is_mode s, is_wbits s).



#[local] Abbreviation CARq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq.
Lemma ikp_facts : forall z z' s s', ikp s' = ikp s -> (CARq s -> CARq s') -> OI_D (ZO_inf z s) ->
  inf_blks s' = inf_blks s /\ OI_D (ZO_inf z' s').
Proof.
  intros z z' s s' E K HOI. unfold ikp in E. injection E as E1 E2 E3 E4. cbn [OI_D] in HOI |- *.
  destruct HOI as (G & W & Q). unfold inf_blks, gmode, pmode in *. rewrite E1, E2, E3, E4.
  split; [reflexivity| split; [exact G| split; [exact W| exact (K Q)]]].
Qed.
Lemma iprime_rq : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> rqk s' = rqk s.
Proof.
  intros s bits value s' rc E. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.
Lemma iundermine_rq : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> rqk s' = rqk s.
Proof.
  intros s c s' rc E. unfold inflateUndermine_m in E. destruct (inflateStateCheck s); injection E as <- _; reflexivity.
Qed.

 
Lemma land_lnot4_3 : forall r, Z.land (Z.land r (Z.lnot 4)) 3 = Z.land r 3.
Proof. intros r. rewrite <- Z.land_assoc. reflexivity. Qed.
Lemma land_lor4_3 : forall r, Z.land (Z.lor r 4) 3 = Z.land r 3.
Proof. intros r. rewrite Z.land_lor_distr_l. change (Z.land 4 3) with 0. apply Z.lor_0_r. Qed.
 
Lemma carq_set_reqwrap : forall S v,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvW.WBH (is_reqbits S) -> (is_reqbits S = 0 -> v <> 0) ->
  is_reqbits S <= 15 -> (Z.land v 3 = 0 -> v = 0) -> CARq (iset_reqwrap S v).
Proof. intros S v A B C D. exact (conj A (conj B (conj C D))). Qed.
Lemma ivalidate14_carq : forall s c s' rc, Api14.inflateValidate14_m s c = (s', rc) -> CARq s -> CARq s'.
Proof.
  intros s c s' rc E Q. unfold Api14.inflateValidate14_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; exact Q|].
  cbv zeta in E.
  assert (K : forall S1 (b : bool), rqk S1 = rqk s ->
            CARq (if (b && negb (is_reqwrap S1 =? 0))%bool then iset_reqwrap S1 (Z.lor (is_reqwrap S1) 4)
                  else iset_reqwrap S1 (Z.land (is_reqwrap S1) (Z.lnot 4)))).
  { intros S1 b ES. unfold rqk in ES. injection ES as R1 R2. destruct Q as (H1 & H2 & H3 & H4).
    rewrite <- R1 in H2, H4. rewrite <- R2 in H1, H2, H3.
    assert (LOW : is_reqwrap S1 <> 0 -> Z.land (is_reqwrap S1) 3 <> 0) by (intros NZ L; exact (NZ (H4 L))).
    destruct (Z.eqb_spec (is_reqwrap S1) 0) as [Z0|NZ];
      [cbn [negb]; rewrite Bool.andb_false_r; cbv iota| destruct b; cbn [negb andb]].
    -  
      apply carq_set_reqwrap; [exact H1| | exact H3| intros _; rewrite Z0; reflexivity].
      intros Hb. exfalso. exact (H2 Hb Z0).
    -  
      apply carq_set_reqwrap; [exact H1| | exact H3|].
      + intros _ Hz. apply Z.lor_eq_0_iff in Hz. destruct Hz as [_ Hz]. discriminate Hz.
      + intros L. rewrite land_lor4_3 in L. exfalso. exact (LOW NZ L).
    -  
      apply carq_set_reqwrap; [exact H1| | exact H3|].
      + intros _ Hz. apply (LOW NZ). rewrite <- (land_lnot4_3 (is_reqwrap S1)), Hz. reflexivity.
      + intros L. rewrite land_lnot4_3 in L. exfalso. exact (LOW NZ L). }
  destruct (negb (c =? 0) && negb (is_wrap s =? 0)); injection E as <- _;
    lazymatch goal with |- CARq (if (?b && _)%bool then iset_reqwrap ?S1 _ else _) => exact (K S1 b eq_refl) end.
Qed.

Lemma iprime_ikp : forall s bits value s' rc, inflatePrime_m s bits value = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s bits value s' rc E. unfold inflatePrime_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  destruct (bits =? 0); [injection E as <- _; reflexivity|].
  destruct (bits <? 0); [injection E as <- _; reflexivity|].
  destruct (_ || _); injection E as <- _; reflexivity.
Qed.
Lemma ivalidate_ikp : forall s c s' rc, inflateValidate_m s c = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s c s' rc E. unfold inflateValidate_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|]. destruct (_ && _); injection E as <- _; reflexivity.
Qed.
 
Lemma ivalidate14_ikp : forall s c s' rc, Api14.inflateValidate14_m s c = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s c s' rc E. unfold Api14.inflateValidate14_m in E.
  destruct (inflateStateCheck s); [injection E as <- _; reflexivity|].
  cbv zeta in E. destruct (negb (c =? 0) && negb (is_wrap s =? 0)); destruct (_ && _) in E; injection E as <- _; reflexivity.
Qed.
Lemma iundermine_ikp : forall s c s' rc, inflateUndermine_m s c = (s', rc) -> ikp s' = ikp s.
Proof.
  intros s c s' rc E. unfold inflateUndermine_m in E. destruct (inflateStateCheck s); injection E as <- _; reflexivity.
Qed.
