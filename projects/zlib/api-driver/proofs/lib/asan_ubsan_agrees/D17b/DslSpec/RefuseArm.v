(*              (          , set-15 step (b)): the refusal DslZlibD.refuseD (patches 13x / 14x / 17x) in the four
   chain forms of the arm proofs (ArmChainP.armG, ArmLockP.armGH, ArmChainL.armQ, ArmLockL.armQH): it never
   returns, so it meets any post (RefuseDFacts). ZArmsDef1 / ZArmsDef2 close their refusal branches with these. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require RefuseDFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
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
