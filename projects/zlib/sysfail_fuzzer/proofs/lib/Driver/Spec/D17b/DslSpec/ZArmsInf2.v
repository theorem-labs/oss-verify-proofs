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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsInf1. 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
 


 
#[local] Abbreviation CARq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq.
Definition gmodeW (s : inflate_state) : Prop :=
  gmode s /\ (is_wbits s = 0 \/ 8 <= is_wbits s <= 23)    
  /\ CARq s.
Lemma OI_D_inf : forall z s, OI_D (ZO_inf z s) = gmodeW s.  Proof. reflexivity. Qed.

 
Lemma carq_eq2 : forall s s', is_reqwrap s' = is_reqwrap s -> is_reqbits s' = is_reqbits s -> CARq s -> CARq s'.
Proof. intros s s' A B. apply CARq_rqk. unfold rqk. rewrite A, B. reflexivity. Qed.

Lemma icheck_wset : forall s, inflateStateCheck (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) = inflateStateCheck s.
Proof. intros s. destruct s; reflexivity. Qed.

 
Lemma iresetkeep_shape : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateResetKeep ivar_ref s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateResetKeep. rewrite Hc. cbv zeta. unfold auxp. cbn [iv_aux ivar_ref].
  eexists _, _. split; [reflexivity|]. split; [| split]; destruct s; reflexivity.
Qed.
Lemma ireset_shape : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateReset ivar_ref s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateReset. rewrite Hc.
  destruct (iresetkeep_shape (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) z ltac:(rewrite icheck_wset; exact Hc))
    as (s' & z' & E & K & R & RW).
  exists s', z'. split; [exact E|].
  split; [rewrite K; destruct s; reflexivity| split; [rewrite R; destruct s; reflexivity| rewrite RW; destruct s; reflexivity]].
Qed.

 
Lemma iresetkeep_shape16 : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateResetKeep ivar_16 s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateResetKeep. rewrite Hc. cbv zeta. unfold auxp. cbn [iv_aux ivar_16].
  eexists _, _. split; [reflexivity|]. split; [| split]; destruct s; reflexivity.
Qed.
Lemma ireset_shape16 : forall s z, inflateStateCheck s = false ->
  exists s' z', inflateReset ivar_16 s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.
Proof.
  intros s z Hc. unfold inflateReset. rewrite Hc.
  destruct (iresetkeep_shape16 (iset_wnext (iset_whave (iset_wsize s 0) 0) 0) z ltac:(rewrite icheck_wset; exact Hc))
    as (s' & z' & E & K & R & RW).
  exists s', z'. split; [exact E|].
  split; [rewrite K; destruct s; reflexivity| split; [rewrite R; destruct s; reflexivity| rewrite RW; destruct s; reflexivity]].
Qed.

 
Lemma ikp_head_facts : forall s s', ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s) -> is_reqbits s' = is_reqbits s ->
  is_reqwrap s' = is_reqwrap s -> gmodeW s -> inf_blks s' = inf_blks s /\ gmodeW s'.
Proof.
  intros s s' E R RW (G & W & RQ). unfold ikp in E. injection E as E1 E2 E3 E4. unfold inf_blks, gmodeW, gmode, pmode.
  rewrite E1, E2, E3, E4.
  split; [reflexivity| split; [reflexivity| split; [exact W| exact (carq_eq2 _ _ RW R RQ)]]].
Qed.

 
Lemma ireset_m_facts : forall (keep : bool) st z st' z' rc,
  (if keep then inflateResetKeep_m st z else inflateReset_m st z) = (st', z', rc) -> gmodeW st -> inf_blks st' = inf_blks st /\ gmodeW st'.
Proof.
  intros keep st z st' z' rc E GW. unfold inflateResetKeep_m, inflateReset_m in E.
  destruct (inflateStateCheck st) eqn:Hc.
  - assert (E' : st' = st).
    { destruct keep; [unfold inflateResetKeep in E| unfold inflateReset in E]; rewrite Hc in E; cbv beta iota in E; congruence. }
    subst st'. split; [reflexivity| exact GW].
  - destruct keep.
    + destruct (iresetkeep_shape st z Hc) as (s2 & z2 & E2 & K & R & RW). rewrite E2 in E. injection E as <- _ _. exact (ikp_head_facts _ _ K R RW GW).
    + destruct (ireset_shape st z Hc) as (s2 & z2 & E2 & K & R & RW). rewrite E2 in E. injection E as <- _ _. exact (ikp_head_facts _ _ K R RW GW).
Qed.

 
 
 
 
Definition RRESET2 (st : inflate_state) (a : inflate_state * zstrm * Z) (F : list N) : Prop :=
  Permutation (inf_blks st) (F ++ inf_blks (fst (fst a))) /\ (gmodeW st -> gmodeW (fst (fst a))).

 
Definition ir2_set (s : inflate_state) (wrap bits : Z) : inflate_state :=
  iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wrap) wrap) bits) bits.


Lemma icheck_wrapbits : forall s w b, inflateStateCheck (ir2_set s w b) = inflateStateCheck s.
Proof. intros s w b. destruct s; reflexivity. Qed.
Lemma icheck_nowin : forall s, inflateStateCheck (iset_window (iset_window_blk s None) (arr_make 0 0)) = inflateStateCheck s.
Proof. intros s. destruct s; reflexivity. Qed.


 


 
Lemma icheck_resetH : forall s w, inflateStateCheck (iset_wrap s w) = inflateStateCheck s.
Proof. intros s w. destruct s; reflexivity. Qed.
Lemma icheck_wbitsH : forall s b, inflateStateCheck (iset_wbits s b) = inflateStateCheck s.
Proof. intros s b. destruct s; reflexivity. Qed.


 
Definition ishapeT (iv : ivariant) : Prop := forall s z, inflateStateCheck s = false ->
  exists s' z', inflateReset iv s z = (s', z', Z_OK) /\ ikp s' = (is_self_blk s, is_window_blk s, HEAD, is_wbits s)
                /\ is_reqbits s' = is_reqbits s /\ is_reqwrap s' = is_reqwrap s.

Lemma inflateResetH_any : forall iv, ishapeT iv -> forall st z (g : zghost), inflateStateCheck st = false ->
  exists s' z' F, InflateSync.inflateResetH iv (hooksD req_fa G0) st z g
      = Prog.MRet ((s', z', Z_OK), mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (map ZF F ++ zg_log g))
    /\ Permutation (inf_blks st) (F ++ inf_blks s') /\ is_mode s' = HEAD /\ is_reqbits s' = is_reqbits st
    /\ is_reqwrap s' = is_reqwrap st
    /\ (is_wbits s' = is_wbits st \/ is_wbits s' = is_reqbits st).
Proof.
  intros iv SH st z [t sc cf lg] Hc. unfold InflateSync.inflateResetH. rewrite Hc.
  destruct (negb (is_wbits st =? is_reqbits st)) eqn:Hch.
  - destruct (is_window_blk st) as [b|] eqn:Hwb.
    + erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| erewrite sbind_run; [apply sret_run| apply zfree_run]]].
      cbv beta zeta. rewrite sret_run.
      lazymatch goal with |- context [inflateReset iv ?x z] => set (s1 := x) end.
      destruct (SH s1 z ltac:(subst s1; rewrite icheck_resetH, icheck_wbitsH, icheck_nowin; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      exists s', z', [b]. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, None, HEAD, is_reqbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold inf_blks. rewrite E1, E2, Hwb.
      split; [cbn [oblk app]; apply perm_swap|]. split; [exact E3|]. split; [exact R'| split; [exact RW'| right; exact E4]].
    + erewrite sbind_run; [| erewrite sbind_run; [apply sret_run| apply sret_run]].
      cbv beta zeta. rewrite sret_run.
      lazymatch goal with |- context [inflateReset iv ?x z] => set (s1 := x) end.
      destruct (SH s1 z ltac:(subst s1; rewrite icheck_resetH, icheck_wbitsH; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
      exists s', z', []. split; [reflexivity|].
      assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, is_reqbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
      assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
      assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
      unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold inf_blks. rewrite E1, E2.
      split; [apply Permutation_refl|]. split; [exact E3|]. split; [exact R'| split; [exact RW'| right; exact E4]].
  - erewrite sbind_run; [| apply sret_run].
    cbv beta zeta. rewrite sret_run.
    lazymatch goal with |- context [inflateReset iv ?x z] => set (s1 := x) end.
    destruct (SH s1 z ltac:(subst s1; rewrite icheck_resetH; exact Hc)) as (s' & z' & E & K & R & RW). rewrite E.
    exists s', z', []. split; [reflexivity|].
    assert (K' : ikp s' = (is_self_blk st, is_window_blk st, HEAD, is_wbits st)) by (rewrite K; subst s1; destruct st; reflexivity).
    assert (R' : is_reqbits s' = is_reqbits st) by (rewrite R; subst s1; destruct st; reflexivity).
    assert (RW' : is_reqwrap s' = is_reqwrap st) by (rewrite RW; subst s1; destruct st; reflexivity).
    unfold ikp in K'. injection K' as E1 E2 E3 E4. unfold inf_blks. rewrite E1, E2.
    split; [apply Permutation_refl|]. split; [exact E3|]. split; [exact R'| split; [exact RW'| left; exact E4]].
Qed.

 


 
Definition RSYNC14 (st : inflate_state) (a : inflate_state * ZRet) (F : list N) : Prop :=
  Permutation (inf_blks st) (F ++ inf_blks (fst a)) /\ (gmodeW st -> gmodeW (fst a)).

Lemma sync_drain_keep14 : forall f s acc,
  is_self_blk (fst (InflateSync.V14.sync_drain f s acc)) = is_self_blk s
  /\ is_window_blk (fst (InflateSync.V14.sync_drain f s acc)) = is_window_blk s
  /\ is_wbits (fst (InflateSync.V14.sync_drain f s acc)) = is_wbits s
  /\ is_reqbits (fst (InflateSync.V14.sync_drain f s acc)) = is_reqbits s
  /\ is_mode (fst (InflateSync.V14.sync_drain f s acc)) = is_mode s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [InflateSync.V14.sync_drain]; [repeat split; reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| repeat split; reflexivity]. cbv zeta.
  lazymatch goal with |- context [InflateSync.V14.sync_drain f ?x ?a] => destruct (IH x a) as (A & B & C & D & E) end.
  rewrite A, B, C, D, E. destruct s; repeat split; reflexivity.
Qed.

Lemma sync_enter_keep14 : forall s,
  is_self_blk (InflateSync.V14.sync_enter s) = is_self_blk s
  /\ is_window_blk (InflateSync.V14.sync_enter s) = is_window_blk s
  /\ is_wbits (InflateSync.V14.sync_enter s) = is_wbits s
  /\ is_reqbits (InflateSync.V14.sync_enter s) = is_reqbits s
  /\ (is_mode (InflateSync.V14.sync_enter s) = is_mode s \/ is_mode (InflateSync.V14.sync_enter s) = SYNC).
Proof.
  intros s. unfold InflateSync.V14.sync_enter.
  destruct (negb (Z.eqb (is_mode s) SYNC)); [| repeat split; try reflexivity; left; reflexivity]. cbv zeta.
  lazymatch goal with |- context [InflateSync.V14.sync_drain ?f ?s2 []] =>
    pose proof (sync_drain_keep14 f s2 []) as KD; destruct (InflateSync.V14.sync_drain f s2 []) as [s3 buf]; cbn [fst] in KD end.
  cbv beta iota. destruct (InflateSync.V14.syncsearch _ _) as [got x].
  destruct KD as (A & B & C & D & E). destruct s3; destruct s; cbn in *. subst.
  repeat split; try reflexivity; right; reflexivity.
Qed.

Lemma sync_drain_rw14 : forall f s acc, is_reqwrap (fst (InflateSync.V14.sync_drain f s acc)) = is_reqwrap s.
Proof.
  induction f as [|f IH]; intros s acc; cbn [InflateSync.V14.sync_drain]; [reflexivity|].
  destruct (Z.leb 8 (is_bits s)); [| reflexivity]. cbv zeta. rewrite IH. destruct s; reflexivity.
Qed.
Lemma sync_enter_rw14 : forall s, is_reqwrap (InflateSync.V14.sync_enter s) = is_reqwrap s.
Proof.
  intros s. unfold InflateSync.V14.sync_enter.
  destruct (negb (Z.eqb (is_mode s) SYNC)); [| reflexivity]. cbv zeta.
  lazymatch goal with |- context [InflateSync.V14.sync_drain ?f ?s2 []] =>
    pose proof (sync_drain_rw14 f s2 []) as KD; destruct (InflateSync.V14.sync_drain f s2 []) as [s3 buf]; cbn [fst] in KD end.
  cbv beta iota. destruct (InflateSync.V14.syncsearch _ _) as [got x].
  destruct s3; destruct s; cbn in *. subst. reflexivity.
Qed.

Lemma mode_check14 : forall s, mode_okb (is_mode s) = true -> inflateStateCheck s = false.
Proof. intros s H. apply (proj1 (gmode_check s)). exact H. Qed.
