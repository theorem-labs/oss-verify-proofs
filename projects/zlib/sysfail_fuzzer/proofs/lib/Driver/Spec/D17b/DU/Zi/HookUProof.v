(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate HookUProof to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require list_basics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
Import ListNotations.
Import ITree.Exc.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

Section P.

  Context {rc : runConstT}.

  Lemma sd_blocks_id : forall (d : dstate bptr DslZlib.zt DslZlib.zobj), sd_blocks d (d_blocks d) = d.
  Proof. intros []; reflexivity. Qed.

  Lemma bptr_eqb_true : forall p q, bptr_eqb p q = true -> p = q.
  Proof.
    intros [[r o] z] [[r' o'] z'] H. unfold bptr_eqb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.aptr_eqb in H. cbn in H.
    apply andb_true_iff in H. destruct H as [H1 H2]. apply andb_true_iff in H1. destruct H1 as [H0 H1].
    apply N.eqb_eq in H0. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
  Qed.

  Lemma bptr_eqb_self : forall p, bptr_eqb p p = true.
  Proof. intros [[r o] z]. unfold bptr_eqb, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.

  Lemma lb_remove_cons_keep : forall p b L, blk_id b <> p -> lb_remove p (b :: L) = b :: lb_remove p L.
  Proof.
    intros p b L NE. unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_True; [reflexivity|].
    cbv beta. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_true in E; contradiction| exact I].
  Qed.

  Lemma lb_remove_cons_drop : forall p b L, blk_id b = p -> lb_remove p (b :: L) = lb_remove p L.
  Proof.
    intros p b L <-. unfold lb_remove. rewrite stdpp.list_basics.list.filter_cons_False; [reflexivity|].
    cbv beta. rewrite bptr_eqb_self. cbn [negb Is_true]. intros [].
  Qed.

  Lemma lb_remove_notin' : forall p L, ~ In p (map blk_id L) -> lb_remove p L = L.
  Proof.
    intros p L. induction L as [|b L IH]; intros H; [reflexivity|].
    cbn [map In] in H. rewrite lb_remove_cons_keep by (intros E; apply H; left; exact E).
    rewrite IH; [reflexivity| intros H'; apply H; right; exact H'].
  Qed.

  Lemma lb_remove_app : forall p L1 L2, lb_remove p (L1 ++ L2) = lb_remove p L1 ++ lb_remove p L2.
  Proof.
    intros p L1 L2. induction L1 as [|b L1 IH]; [reflexivity|].
    cbn [app]. destruct (bptr_eqb (blk_id b) p) eqn:E.
    - apply bptr_eqb_true in E. rewrite !lb_remove_cons_drop by exact E. exact IH.
    - assert (NE : blk_id b <> p) by (intros E'; rewrite E', bptr_eqb_self in E; discriminate).
      rewrite !lb_remove_cons_keep by exact NE. rewrite IH. reflexivity.
  Qed.

  Lemma nodup_app_split {X} : forall (l1 l2 : list X), List.NoDup (l1 ++ l2) -> List.NoDup l2 /\ (forall x, In x l1 -> ~ In x l2).
  Proof.
    induction l1 as [|y l1 IH]; intros l2 H; cbn in H.
    - split; [exact H| intros x []].
    - apply List.NoDup_cons_iff in H. destruct H as [NI H]. destruct (IH l2 H) as [N2 D]. split; [exact N2|].
      intros x [<-|Hx] Hx2; [apply NI, in_or_app; right; exact Hx2| exact (D x Hx Hx2)].
  Qed.

  Lemma bmap_facts : forall bl LBL b blk, lbl_rel bl LBL -> bmap bl LBL b = Some blk ->
    blk_lookup b bl = Some (blk_id blk, blk_size blk) /\ In blk LBL.
  Proof.
    induction bl as [|[b' [p n]] bl IH]; intros [|blk0 LBL] b blk HR HB; cbn in HR, HB; try discriminate; try contradiction.
    destruct HR as (E1 & E2 & HR). cbn [blk_lookup].
    destruct (b' =? b)%N eqn:EB.
    - injection HB as <-. subst p n. split; [reflexivity| left; reflexivity].
    - destruct (IH LBL b blk HR HB) as [L I]. split; [exact L| right; exact I].
  Qed.

End P.

Section Discharge.

  Context {rc : runConstT}.

End Discharge.
