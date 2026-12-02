(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzModeTie GzTieD ZArmsGenS ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzTieKeepRS GzTieKeepWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import GzModeTieKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma KG_mutateS : KG (@DslZlibDS.op_mutateS PState bptr raw_malloc ps_so set_so_ps
                         ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP).
Proof. unfold DslZlibDS.op_mutateS. kg_tac. Qed.

Lemma KTIE27_inst :
  GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d))
    (@DslZlibDS.op_mutateS PState bptr raw_malloc ps_so set_so_ps ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP).
Proof. exact (KG_PT _ KG_mutateS). Qed.

 
Lemma KTIE_inst_of :
  (forall sc, GzTieD.keeps_tie PT (ZArmsGenS48.z_stepS_fin sc 43)) ->
  forall sc k, (k < 59)%N -> k <> 27%N ->
    GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d))
      (ZArmsGenS48.z_stepS_fin sc k).
Proof.
  intros H43 sc k Hk H27.
  assert (Ek : k = N.of_nat (N.to_nat k)) by (symmetry; apply N2Nat.id).
  revert Hk H27. rewrite Ek. generalize (N.to_nat k) as n. clear Ek. intros n Hk H27.
  assert (Hn : (n < 59)%nat) by lia. clear Hk.
  destruct n as [|n]; [exact keeps_tie_0|].
  destruct n as [|n]; [exact keeps_tie_1|].
  destruct n as [|n]; [exact keeps_tie_2|].
  destruct n as [|n]; [exact keeps_tie_3|].
  destruct n as [|n]; [exact keeps_tie_4|].
  destruct n as [|n]; [exact keeps_tie_5|].
  destruct n as [|n]; [exact keeps_tie_6|].
  destruct n as [|n]; [exact keeps_tie_7|].
  destruct n as [|n]; [exact keeps_tie_8|].
  destruct n as [|n]; [exact keeps_tie_9|].
  destruct n as [|n]; [exact keeps_tie_10|].
  destruct n as [|n]; [exact keeps_tie_11|].
  destruct n as [|n]; [exact keeps_tie_12|].
  destruct n as [|n]; [exact keeps_tie_13|].
  destruct n as [|n]; [exact keeps_tie_14|].
  destruct n as [|n]; [exact keeps_tie_15|].
  destruct n as [|n]; [exact keeps_tie_16|].
  destruct n as [|n]; [exact keeps_tie_17|].
  destruct n as [|n]; [exact keeps_tie_18|].
  destruct n as [|n]; [exact keeps_tie_19|].
  destruct n as [|n]; [exact keeps_tie_20|].
  destruct n as [|n]; [exact keeps_tie_21|].
  destruct n as [|n]; [exact keeps_tie_22|].
  destruct n as [|n]; [exact keeps_tie_23|].
  destruct n as [|n]; [exact keeps_tie_24|].
  destruct n as [|n]; [exact keeps_tie_25|].
  destruct n as [|n]; [exact keeps_tie_26|].
  destruct n as [|n]; [exfalso; apply H27; reflexivity|].
  destruct n as [|n]; [exact keeps_tie_28|].
  destruct n as [|n]; [exact keeps_tie_29|].
  destruct n as [|n]; [exact keeps_tie_30|].
  destruct n as [|n]; [exact keeps_tie_31|].
  destruct n as [|n]; [exact keeps_tie_32|].
  destruct n as [|n]; [exact keeps_tie_33|].
  destruct n as [|n]; [exact keeps_tie_34|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_35|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_36|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_37|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_38|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_39|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_40|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_41|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_42|].
  destruct n as [|n]; [exact (H43 sc)|].
  destruct n as [|n]; [exact (GzTieKeepWS.keeps_tie_44 sc)|].
  destruct n as [|n]; [exact (GzTieKeepWS.keeps_tie_45 sc)|].
  destruct n as [|n]; [exact GzTieKeepWS.keeps_tie_46|].
  destruct n as [|n]; [exact GzTieKeepWS.keeps_tie_47|].
  destruct n as [|n]; [exact GzTieKeepWS.keeps_tie_48|].
  destruct n as [|n]; [exact GzTieKeepWS.keeps_tie_49|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_50|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_51|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_52|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_53|].
  destruct n as [|n]; [exact GzTieKeepRS.keeps_tie_54|].
  destruct n as [|n]; [exact GzTieKeepWS.keeps_tie_55|].
  destruct n as [|n]; [exact GzTieKeepWS.keeps_tie_56|].
  destruct n as [|n]; [exact GzTieKeepWS.keeps_tie_57|].
  destruct n as [|n]; [exact keeps_tie_58|].
  exfalso. lia.
Qed.

 
Lemma KTIE_inst : forall sc k, (k < 59)%N -> k <> 27%N ->
  GzTieD.keeps_tie (fun d => (dinv d /\ arm_room d /\ DinvLift.DPRE d) /\ GzModeTie.gz_mode_tie (d_h d))
    (ZArmsGenS48.z_stepS_fin sc k).
Proof. apply KTIE_inst_of. intros sc. exact GzTieKeepRS.keeps_tie_43. Qed.
