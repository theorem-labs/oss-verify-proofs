(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrorNullKitSA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DSA := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

 
Lemma gea_nomsg_free_runA : forall garb g (d : DSA), gz_msg g = GzNoMsg ->
  GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) = Prog.MRet (tt, ZHooksS.gs0 d).
Proof. intros garb g d Em. unfold GzErrorS.gz_msg_free_h, gz_msg_freed. rewrite Em. reflexivity. Qed.

 
Lemma gea_malloc_noneA : forall garb n t s32 cfg sys e l,
  DslState.aef_bit s32 (DslState.sched_ext cfg) t = true ->
  ZHooksS.gh_malloc (ZHooksS.hooksS garb) n (ZHooksS.mkGS t s32 cfg sys e l)
  = Prog.MRet (None, ZHooksS.mkGS (DslBytes.m32 (t + 1)) s32 cfg sys DslZlibS.ENOMEM (ZHooksD.ZD t :: l)).
Proof.
  intros garb n t s32 cfg sys e l AB.
  cbv [ZHooksS.hooksS ZHooksS.gh_malloc ZHooksS.tramp_alloc ZHooksS.gs_with ZHooksS.gs_tick ZHooksS.gs_sched32
       ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log].
  rewrite AB. reflexivity.
Qed.

Lemma gea_malloc_someA : forall garb n t s32 cfg sys e l,
  DslState.aef_bit s32 (DslState.sched_ext cfg) t = false ->
  ZHooksS.gh_malloc (ZHooksS.hooksS garb) n (ZHooksS.mkGS t s32 cfg sys e l)
  = Prog.MRet (Some (Z.to_N t, garb t),
               ZHooksS.mkGS (DslBytes.m32 (t + 1)) s32 cfg sys e (ZHooksD.ZA (Z.to_N t) n :: l)).
Proof.
  intros garb n t s32 cfg sys e l AB.
  cbv [ZHooksS.hooksS ZHooksS.gh_malloc ZHooksS.tramp_alloc ZHooksS.gs_with ZHooksS.gs_tick ZHooksS.gs_sched32
       ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log].
  rewrite AB. reflexivity.
Qed.

 
Lemma gea_value_oomA : forall g err s, err <> Z_MEM_ERROR ->
  gz_error_m g err (Some s) None = GzErrorNullKitSA.gzerr_nullA g Z_MEM_ERROR.
Proof.
  intros g err s HE. unfold gz_error_m. rewrite (proj2 (Z.eqb_neq err Z_MEM_ERROR) HE). reflexivity.
Qed.

Lemma gea_value_okA : forall g err s b, err <> Z_MEM_ERROR ->
  gz_error_m g err (Some s) (Some b) = gz_set_errmsg err (GzMsg b (gz_path g ++ [58; 32] ++ s)) g.
Proof.
  intros g err s b HE. unfold gz_error_m. rewrite (proj2 (Z.eqb_neq err Z_MEM_ERROR) HE). reflexivity.
Qed.



Lemma gea_ok_sameA : forall g err b ms,
  let g' := gz_set_errmsg err (GzMsg b ms) g in
  gz_self g' = gz_self g /\ gz_path_blk g' = gz_path_blk g /\ gz_path g' = gz_path g
  /\ gz_in g' = gz_in g /\ gz_out g' = gz_out g /\ gz_strm g' = gz_strm g /\ gz_msg g' = GzMsg b ms.
Proof.
  intros g err b ms g'. subst g'. unfold gz_set_errmsg. cbn. repeat split; reflexivity.
Qed.
