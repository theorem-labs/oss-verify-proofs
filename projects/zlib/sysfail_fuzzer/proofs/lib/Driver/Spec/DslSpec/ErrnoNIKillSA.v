(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Api14 Deflate Inflate DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzErrorRun StrError GzWrite_m GzPut_m GzFlushM
  GzCloseM GzPrintf_m ZHookAgreeS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS GzPrintfArmS ArmsGz4951S GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIKit ErrnoNIPrim ZArmsD ZArmsGen ZArmsGenS
  ZArmsGenS48 ZArmsModelS.
Import ListNotations.
Open Scope Z_scope.

Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNIKit.
Module PR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ErrnoNIPrim.
Module AG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHookAgreeS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.

Import -(notations) DslBytes DslState DslRun.
Import -(notations) DslZlibS.
Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNIW ErrnoNISA ErrnoNIKitSA ErrnoNIPrimSA ErrnoNIKitLiftSA.
#[local] Abbreviation PStA := ModelA.PStateA.
#[local] Abbreviation BPA := AsanCtrl.aptr.

Lemma ew_lift_okA : forall {A : Type} dmalloc dfree (Pre : Prop) (Post : A -> Prop)
  (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A),
  Pre -> K.sm_errno_ok ZHooksD.G0 Pre Post m -> ErrnoNISA.md_errno_okA (ZHooksS.zliftS dmalloc dfree ZHooksD.G0 m).
Proof.
  intros A dmalloc dfree Pre Post m HP H. unfold ErrnoNISA.md_errno_okA.
  eapply ErrnoNIKitSA.md_rel2_monoA; [eapply ErrnoNIKitLiftSA.zliftS_relA; [exact H | exact ErrnoNIKitSA.nst_slotpA | intros d _; exact HP] | | |].
  - intros d Hd; exact Hd.
  - intros a b E; exact E.
  - intros a d [Hd _]; exact Hd.
Qed.

Lemma zkill_gz_errno_ok_genA : forall dmalloc dfree g, ErrnoNISA.md_errno_okA (@ZArmsD.zkillD_gz PStA BPA dmalloc dfree g).
Proof.
  intros dmalloc dfree g. unfold ZArmsD.zkillD_gz.
  apply ErrnoNIKitSA.md_errno_ok_bindA; [eapply ew_lift_okA; [exact I | apply ErrnoNIW.gzclose_errno_sm] |].
  intros _. apply ErrnoNIPrimSA.md_blind_errno_okA. apply ErrnoNIPrimSA.md_blind_retA.
Qed.

 
Lemma zkill_def_errno_okA : forall dmalloc dfree z ds,
  ErrnoNISA.md_errno_okA (@ZArmsD.zkillD_def ModelA.PStateA AsanCtrl.aptr dmalloc dfree z ds).
Proof.
  intros dmalloc dfree z ds. unfold ErrnoNISA.md_errno_okA, ZArmsD.zkillD_def.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply ErrnoNIKitSA.zliftD_relA; exact ErrnoNIKitSA.nst_slotpA|].
  intros ? ? _. apply ErrnoNIKitSA.md_rel2_retA; auto.
Qed.

Lemma zkill_inf_errno_okA : forall dmalloc dfree z st,
  ErrnoNISA.md_errno_okA (@ZArmsD.zkillD_inf ModelA.PStateA AsanCtrl.aptr dmalloc dfree z st).
Proof.
  intros dmalloc dfree z st. unfold ErrnoNISA.md_errno_okA, ZArmsD.zkillD_inf.
  eapply ErrnoNIKitSA.md_rel2_bindA; [apply ErrnoNIKitSA.zliftD_relA; exact ErrnoNIKitSA.nst_slotpA|].
  intros ? ? _. apply ErrnoNIKitSA.md_rel2_retA; auto.
Qed.

 
Lemma zkill_gz_errno_okA : forall dmalloc dfree g,
  ErrnoNISA.md_errno_okA (@ZArmsD.zkillD_gz ModelA.PStateA AsanCtrl.aptr dmalloc dfree g).
Proof. exact zkill_gz_errno_ok_genA. Qed.
