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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BlkDef.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section BlkLogic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

   
  Lemma dblk_hrel : forall (d d' : DS), dblk d -> hrel d d' -> dblk d'.
  Proof. intros d d' H R i z ds E. destruct (R i z ds E) as [j Ej]. exact (H j z ds Ej). Qed.

   
  Lemma dblk_set : forall (d : DS) i e, dblk d ->
    (forall z ds, h_p e = Some (ZO_def z ds) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds) ->
    dblk (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e H He j z ds Hs. destruct d. cbn in Hs.
    destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hs; [exact (He z ds Hs)| exact (H j z ds Hs)].
  Qed.

   
  Lemma dblk_set_nondef : forall (d : DS) i e, dblk d -> (forall z ds, h_p e <> Some (ZO_def z ds)) ->
    dblk (sd_h d (set_nthN i (d_h d) e)).
  Proof.
    intros d i e H Ne. apply dblk_set; [exact H|]. intros z ds E. exfalso. exact (Ne z ds E).
  Qed.

   
  Lemma KR_dblk : forall {A} (m : MD A), KR m -> dT dblk m (fun _ => dblk).
  Proof.
    intros A m H. apply dT_at. intros d0 B0. eapply dT_conseq; [exact (H d0)| intros d ->; apply hrel_refl|].
    intros a d R. exact (dblk_hrel d0 d B0 R).
  Qed.
End BlkLogic.
