(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmLockL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RefuseDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation REFUSE A := (@refuseD PState bptr ps_so set_so_ps A).

Lemma armG_refuse : forall {A} X k (d0 : DS) (Q : A -> DS -> assn PState), armG X k d0 (REFUSE A) Q.
Proof. intros A X k d0 Q d _. apply RefuseDFacts.refuseD_P. intros d' s mo (_ & G). exists (dheld d ++ X). exact G. Qed.

Lemma armGH_refuse : forall {A} X k (d0 : DS) H (Q : A -> DS -> assn PState), armGH X k d0 H (REFUSE A) Q.
Proof. intros A X k d0 H Q d _ _. apply RefuseDFacts.refuseD_P. intros d' s mo (_ & G). exists (dheld d ++ X). exact G. Qed.

Lemma armQ_refuse : forall {A} X k (d0 : DS) (Q : A -> DS -> assn PState), armQ X k d0 (REFUSE A) Q.
Proof. intros A X k d0 Q d _. apply RefuseDFacts.refuseD_L. intros d' s mo (_ & QD0 & _). exists (held d ++ X). exact QD0. Qed.

Lemma armQH_refuse : forall {A} X k (d0 : DS) H (Q : A -> DS -> assn PState), armQH X k d0 H (REFUSE A) Q.
Proof. intros A X k d0 H Q d _ _. apply RefuseDFacts.refuseD_L. intros d' s mo (_ & QD0 & _). exists (held d ++ X). exact QD0. Qed.
