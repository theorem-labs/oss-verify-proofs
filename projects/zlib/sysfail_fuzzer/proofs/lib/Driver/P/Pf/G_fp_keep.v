(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzBmapLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

About GzBmapLawsP.GZ_BMAP_LOOKUP.
About GzBmapLawsP.GZ_RHEAP_NODUP.
About GzCallP.gz_lkeep.

Lemma nodup_mid : forall (l1 l2 l3 l4 : list N) (x : N),
  List.NoDup (l1 ++ l2 ++ l3 ++ [x] ++ l4) -> In x (l1 ++ l2 ++ l3 ++ l4) -> False.
Proof.
  intros l1 l2 l3 l4 x ND H.
  assert (ND' : List.NoDup ((l1 ++ l2 ++ l3) ++ x :: l4)) by (rewrite <- !app_assoc; exact ND).
  apply (NoDup_remove_2 _ _ _ ND'). rewrite <- !app_assoc. exact H.
Qed.

Lemma nodup_map_eq_in : forall (A : Type) (f : block -> A) (l : list block) (a b : block),
  List.NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros A f l. induction l as [|c l IH]; intros a b ND Ha Hb E; [destruct Ha |].
  cbn in ND. apply NoDup_cons_iff in ND. destruct ND as (NI & ND').
  destruct Ha as [<- | Ha]; destruct Hb as [<- | Hb].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hb.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Ha.
  - exact (IH a b ND' Ha Hb E).
Qed.

Lemma in_drop_mid : forall (b : N) (A I O M S : list N), In b (A ++ I ++ O ++ [] ++ S) -> In b (A ++ I ++ O ++ M ++ S).
Proof.
  intros b A I O M S H. rewrite !in_app_iff in H |- *.
  destruct H as [H | [H | [H | [[] | H]]]].
  - left; exact H.
  - right; left; exact H.
  - right; right; left; exact H.
  - right; right; right; right; exact H.
Qed.

Lemma err0_blks : forall g alloc b, List.NoDup (gz_blks g) -> In b (gz_blks (gz_error_m g Z_OK None alloc)) ->
  In b (gz_blks g) /\ gz_msg_freed g <> Some b.
Proof.
  intros g alloc b ND Hb.
  cbn [gz_error_m gz_set_errmsg gz_set_msg gz_set_err gz_blks gz_self gz_path_blk gz_in gz_out gz_msg gz_strm] in Hb.
  split.
  - unfold gz_blks. apply in_drop_mid. exact Hb.
  - unfold gz_msg_freed. unfold gz_blks in ND. destruct (gz_msg g) as [| bm sm] eqn:EM.
    + discriminate.
    + destruct (gz_err g =? Z_MEM_ERROR); [discriminate |].
      intros E. injection E as <-. exact (nodup_mid _ _ _ _ _ ND Hb).
Qed.

Section FpKeep.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Lemma gzmap_keep_err0 : forall (d d1 : DS) (LB LBL LBL1 : list block) (st1 : PState) (m1 : mem) (g : gzst)
      (alloc : option N) (b : N),
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> RHEAP st1 (LB ++ LBL1) m1 ->
    gz_in_heap (Lof d LBL) g LBL -> gz_in_heap (Lof d1 LBL1) (gz_error_m g Z_OK None alloc) LBL1 ->
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> gz_msg_freed g <> Some x ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e) ->
    In b (gz_blks (gz_error_m g Z_OK None alloc)) -> Lof d1 LBL1 b = Lof d LBL b.
  Proof using LOOKUP NODUP.
    intros d d1 LB LBL LBL1 st1 m1 g alloc b R0 R1 RH H0 H1 LK KP Hb.
    destruct H0 as (ND0 & IN0 & _).
    apply NoDup_ListNoDup in ND0.
    destruct (err0_blks g alloc b ND0 Hb) as (Hb0 & NF).
    destruct (IN0 b Hb0) as (k & Lb & Ik).
    pose proof (LOOKUP _ _ _ _ R0 Lb) as E0.
    pose proof (KP b _ E0 NF) as E1.
    destruct H1 as (_ & IN1 & _).
    destruct (IN1 b Hb) as (k1 & L1b & Ik1).
    pose proof (LOOKUP _ _ _ _ R1 L1b) as E1'.
    rewrite E1 in E1'. injection E1' as EI ES.
    pose proof (LK b _ k E0 E1 Lb) as Ik'.
    pose proof (NODUP _ _ _ RH) as NDH. rewrite map_app in NDH. apply NoDup_app_remove_l in NDH.
    assert (EK : k1 = k) by exact (nodup_map_eq_in _ blk_id LBL1 k1 k NDH Ik1 Ik' (eq_sym EI)).
    rewrite L1b, Lb, EK. reflexivity.
  Qed.

  Lemma gzfp_keep_err0 : forall (d d1 : DS) (LB LBL LBL1 : list block) (st1 : PState) (m1 : mem) (p : Z) (g : gzst)
      (alloc : option N) (a : Z),
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> RHEAP st1 (LB ++ LBL1) m1 ->
    gz_in_heap (Lof d LBL) g LBL -> gz_in_heap (Lof d1 LBL1) (gz_error_m g Z_OK None alloc) LBL1 ->
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> gz_msg_freed g <> Some x ->
       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e) ->
    gzfp (Lof d1 LBL1) p (gz_error_m g Z_OK None alloc) a -> gzfp (Lof d LBL) p g a.
  Proof using LOOKUP NODUP.
    intros d d1 LB LBL LBL1 st1 m1 p g alloc a R0 R1 RH H0 H1 LK KP [Ha | (b & k1 & Hb & Hns & L1b & Ra)];
      [left; exact Ha | right].
    pose proof (gzmap_keep_err0 d d1 LB LBL LBL1 st1 m1 g alloc b R0 R1 RH H0 H1 LK KP Hb) as EM.
    destruct H0 as (ND0 & _ & _).
    apply NoDup_ListNoDup in ND0.
    destruct (err0_blks g alloc b ND0 Hb) as (Hb0 & _).
    rewrite L1b in EM.
    exists b, k1. split; [exact Hb0 |]. split; [exact Hns |]. split; [exact (eq_sym EM) | exact Ra].
  Qed.
End FpKeep.
