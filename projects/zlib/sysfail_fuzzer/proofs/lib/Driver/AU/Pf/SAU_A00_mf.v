(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA A_hsiteS A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A00_u32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Lemma mf_pcfeA0 : forall k (d d' : DS), mfSA k d d' -> d_pc d' <= d_fe d'.
Proof.
  intros k d d' M.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA _ _ _ M) as P.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ M) as E.
  lia.
Qed.

Lemma u8DA_mfA0 : forall d : DS, d_pc d <= d_fe d -> mfSA 0 d (snd (A_hsiteS.u8DA d)).
Proof.
  intros d H. unfold A_hsiteS.u8DA. destruct (d_fe d <=? d_pc d) eqn:E; cbn [snd].
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA; [lia| exact H].
  - apply Z.leb_gt in E. destruct d; cbn in *.
    constructor; cbn; try reflexivity; try lia; try (exists nil; reflexivity).
Qed.

Lemma u32DSA_mfA0 : forall d : DS, d_pc d <= d_fe d -> mfSA 0 d (snd (A_vop_libA.u32DSA d)).
Proof.
  intros d H. rewrite u32DSA_eqA. cbn [snd].
  pose proof (u8DA_mfA0 d H) as M1.
  pose proof (u8DA_mfA0 _ (mf_pcfeA0 _ _ _ M1)) as M2.
  pose proof (u8DA_mfA0 _ (mf_pcfeA0 _ _ _ M2)) as M3.
  pose proof (u8DA_mfA0 _ (mf_pcfeA0 _ _ _ M3)) as M4.
  refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 0 0 _ _ _ M1 _ ltac:(lia) ltac:(lia)).
  refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 0 0 _ _ _ M2 _ ltac:(lia) ltac:(lia)).
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA 0 0 _ _ _ M3 M4 ltac:(lia) ltac:(lia)).
Qed.

Lemma mf_arm_frameA0 : forall k (d d' : DS), mfSA k d d' -> 0 <= k <= 64 -> arm_frame d d'.
Proof.
  intros k d d' M K. destruct M.
  constructor; try assumption; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; lia.
Qed.
