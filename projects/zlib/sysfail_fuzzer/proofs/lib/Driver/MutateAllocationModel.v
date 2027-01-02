(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel MutateModel MutateOperands.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
Import -(notations) DslState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Definition requested (mode:N) (offset size:Z) :=
  if (mode=?1)%N then (if offset mod size=?0 then 1 else offset mod size) else size.
Lemma bounds mode off size : 0<=off<65536 -> 0<size ->
  0<=off mod size<65536 /\ 1<=requested mode off size<=size.
Proof.
  intros off_range pos. pose proof (Z.mod_pos_bound off size pos).
  pose proof (Z.mod_le off size ltac:(lia) ltac:(lia)). split;[lia|].
  unfold requested. destruct (mode=?1)%N;[destruct (Z.eqb_spec (off mod size) 0)|];lia.
Qed.

Local Lemma byte_frame d : d_pc d<=d_fe d -> ArmKitPA.mfSA 0 d (snd (A_hsiteS.u8DA d)).
Proof.
  intro bounds. unfold A_hsiteS.u8DA. destruct (Z.leb_spec (d_fe d) (d_pc d));cbn [snd].
  - apply ArmKitPA.mf_reflA;lia.
  - constructor;cbn;try reflexivity;try (exists [];reflexivity);lia.
Qed.
Local Lemma short_frame d : d_pc d<=d_fe d -> ArmKitPA.mfSA 0 d (snd (ArmKitM1SA.u16DA d)).
Proof.
  intro bound. pose proof (byte_frame d bound) as first. unfold ArmKitM1SA.u16DA.
  destruct (A_hsiteS.u8DA d) as [b d1]. cbn [snd] in first.
  pose proof (ArmKitPA.mf_pcA _ _ _ first). pose proof (ArmKitPA.mf_feA _ _ _ first).
  pose proof (byte_frame d1 ltac:(lia)) as second.
  destruct (A_hsiteS.u8DA d1) as [k d2]. cbn [snd] in second |- *.
  eapply (ArmKitPA.mf_transA 0 0 d d1);assumption||lia.
Qed.
Lemma progress d bit mode found dx off len mask dy :
  d_pc d<=d_fe d -> MutateModel.source d=(bit,mode,found,dx) -> MutateOperands.draws dx=(off,len,mask,dy) -> ArmKitPA.mfSA 0 d dy.
Proof.
  intros bound selected. pose proof (MutateModel.source_frame d bit mode found dx bound selected) as src.
  unfold MutateOperands.draws. pose proof (ArmKitPA.mf_pcA _ _ _ src). pose proof (ArmKitPA.mf_feA _ _ _ src).
  pose proof (short_frame dx ltac:(lia)) as f1. destruct (ArmKitM1SA.u16DA dx) as [n1 d1]. cbn [snd] in f1.
  pose proof (ArmKitPA.mf_pcA _ _ _ f1). pose proof (ArmKitPA.mf_feA _ _ _ f1).
  pose proof (short_frame d1 ltac:(lia)) as f2. destruct (ArmKitM1SA.u16DA d1) as [n2 d2]. cbn [snd] in f2.
  pose proof (ArmKitPA.mf_pcA _ _ _ f2). pose proof (ArmKitPA.mf_feA _ _ _ f2).
  pose proof (byte_frame d2 ltac:(lia)) as f3. unfold A_hsiteSA.choiceDA.
  destruct (A_hsiteS.u8DA d2) as [b d3]. cbn [snd] in f3.
  intros same. injection same as _ _ _ <-.
  eapply (ArmKitPA.mf_transA 0 0 d dx);[exact src| |lia|lia].
  eapply (ArmKitPA.mf_transA 0 0 dx d1);[exact f1| |lia|lia].
  eapply (ArmKitPA.mf_transA 0 0 d1 d2);assumption||lia.
Qed.

Section Allocation.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition copy_result bit mode bs n off len mask : option (list Z) -> DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let body:=eval cbv beta iota zeta delta [MutateOperands.after_draws] in
    (MutateOperands.after_draws resv bit mode bs n off len mask) in
    lazymatch body with bindD _ ?k => exact k end).
Lemma oversize bit mode bs n off len mask d s :
  zlength bs=n -> 0<=requested mode off n<=n -> 65536<requested mode off n ->
  MutateOperands.after_draws resv bit mode bs n off len mask d s=mret (DSL_SKIP,d) s.
Proof.
  intros size_ok bound large.
  unfold MutateOperands.after_draws,DslPrimD.dsl_dup. cbv beta zeta. fold (requested mode off n).
  rewrite SU_A27_H.dup_len27U by lia. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N.
  rewrite (proj2 (N.ltb_lt 65536 (Z.to_N (requested mode off n))) ltac:(lia)). reflexivity.
Qed.
Lemma allocate bit mode bs n off len mask :
  zlength bs=n -> Forall (fun b=>0<=b<256) bs ->
  0<=requested mode off n<=n -> requested mode off n<=65536 ->
  let wanted:=requested mode off n in
  MutateOperands.after_draws resv bit mode bs n off len mask =
    bindD (bindD (DslPrimD.dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N wanted))
                  (fun ok=>DslPrimD.ret (if ok then Some (firstn (Z.to_nat wanted) bs) else None)))
          (copy_result bit mode bs n off len mask).
Proof.
  intros size_ok bytes bound cap wanted. unfold MutateOperands.after_draws,DslPrimD.dsl_dup.
  cbv beta zeta. fold (requested mode off n). rewrite SU_A27_H.dup_len27U by lia.
  change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite N.add_0_r.
  rewrite (proj2 (N.ltb_ge 65536 (Z.to_N (requested mode off n))) ltac:(lia)).
  change (65536<?0)%N with false. cbn [orb]. rewrite SU_A27_H.dup_eq27U by exact bytes. reflexivity.
Qed.
End Allocation.
