(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Notation PS := GzCallConcU.gzc_psegsU.

Section GzZrC2bU.
  Context {rc : runConstT}.

  Lemma owned_disj : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (g : gzst)
      (b1 b2 : N) (k1 k2 : block),
    U.RMalloc_iface.RHEAP st LB m -> gz_in_heap L g LB ->
    In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
    blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
  Proof.
    intros st LB m L g b1 b2 k1 k2 RH (ND & HIN & HID) I1 I2 NE E1 E2.
    destruct (HIN b1 I1) as (k1' & E1' & IL1). rewrite E1 in E1'. injection E1' as <-.
    destruct (HIN b2 I2) as (k2' & E2' & IL2). rewrite E2 in E2'. injection E2' as <-.
    apply (GzCallConcU.gzc_rheap_disjU st LB m k1 k2 RH IL1 IL2).
    intros EI. exact (NE (HID b1 b2 k1 k2 I1 I2 E1 E2 EI)).
  Qed.

   
  Lemma in_blk_distinct : forall g b s x, NoDup (gz_blks g) -> gz_in g = Some (b, s) -> In x (gz_blks g) -> x <> b ->
    True.
  Proof. intros. exact I. Qed.

  Lemma in_not_other : forall g b s, NoDup (gz_blks g) -> gz_in g = Some (b, s) ->
    b <> gz_self g /\ b <> gz_path_blk g
    /\ (forall b' s', gz_out g = Some (b', s') -> b' <> b)
    /\ (forall b' s', gz_msg g = GzMsg b' s' -> b' <> b)
    /\ (forall b', In b' (gz_strm_blks (gz_strm g)) -> b' <> b).
  Proof.
    intros g b s ND E. apply NoDup_ListNoDup in ND. unfold gz_blks in ND. rewrite E in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [N0 ND].
    apply NoDup_cons_iff in ND. destruct ND as [N1 ND].
    apply NoDup_cons_iff in ND. destruct ND as [N2 ND].
    cbn [In] in N0, N1.
    split; [intros H; apply N0; right; left; exact H|].
    split; [intros H; apply N1; left; exact H|].
    split; [intros b' s' Eo H; subst b'; apply N2; rewrite Eo; cbn; left; reflexivity|].
    split.
    - intros b' s' Em H; subst b'. apply N2. apply in_app_iff. right. rewrite Em. apply in_app_iff. left. left. reflexivity.
    - intros b' Hb H; subst b'. apply N2. apply in_app_iff. right. apply in_app_iff. right. exact Hb.
  Qed.
End GzZrC2bU.
