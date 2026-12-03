(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzWriteRun GzCompRunPf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzReadFrameU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Fl Require GzFlAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).

Lemma nodup_drop_midU : forall (X M S : list N), List.NoDup (X ++ M ++ S) -> List.NoDup (X ++ S).
Proof.
  intros X M. induction M as [|a M IH]; intros S H; [exact H|].
  apply IH. exact (List.NoDup_remove_1 X (M ++ S) a H).
Qed.

 
Lemma blks_nodup_err0U : forall g, List.NoDup (gz_blks g) -> List.NoDup (gz_blks (GzFlAU.gz_err0U g)).
Proof.
  intros g H. unfold gz_blks in *. rewrite GzFlAU.gz_err0U_eq.
  cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm].
  set (A := [gz_self g; gz_path_blk g]) in *.
  set (I := match gz_in g with Some (b, _) => [b] | None => [] end) in *.
  set (O := match gz_out g with Some (b, _) => [b] | None => [] end) in *.
  set (M := match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end) in *.
  set (S := gz_strm_blks (gz_strm g)) in *.
  rewrite (app_assoc A I), (app_assoc (A ++ I) O) in H |- *. cbn [app].
  exact (nodup_drop_midU ((A ++ I) ++ O) M S H).
Qed.

Lemma blks_err0_subU : forall g b, In b (gz_blks (GzFlAU.gz_err0U g)) -> In b (gz_blks g).
Proof.
  intros g b H. unfold gz_blks in *. rewrite GzFlAU.gz_err0U_eq in H.
  cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm] in H.
  set (A := [gz_self g; gz_path_blk g]) in *.
  set (I := match gz_in g with Some (b, _) => [b] | None => [] end) in *.
  set (O := match gz_out g with Some (b, _) => [b] | None => [] end) in *.
  set (M := match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end) in *.
  set (S := gz_strm_blks (gz_strm g)) in *.
  rewrite (app_assoc A I), (app_assoc (A ++ I) O) in H |- *. cbn [app] in H.
  apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left; exact H|].
  right. apply in_or_app. right. exact H.
Qed.

 
Lemma zwh_err0U : forall (m m2 : mem) (d d2 : DS) (LBL LBL2 : list block) (p : Z) (g : gzst),
  GzZrC0U.ZWH m d LBL p g ->
  (forall b0, In b0 (gz_blks (GzFlAU.gz_err0U g)) -> Lof d2 LBL2 b0 = Lof d LBL b0) ->
  (forall a, gzfp (Lof d LBL) p (gz_set_msg GzNoMsg g) a -> ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
     m2 (wa a) = m (wa a)) ->
  rw_cells PS m2 (p + 120) [c4 0] -> rw_cells PS m2 (p + 128) [c8 0] ->
  GzZrC0U.ZWH m2 d2 LBL2 p (GzFlAU.gz_err0U g).
Proof.
  intros m m2 d d2 LBL LBL2 p g HW HL HA N120 N128.
  destruct HW as (Hmd & Hrep & Hhv & Hwh & HIH).
  assert (HL' : forall b0, b0 = gz_self g \/ In b0 (gz_owned (gz_set_msg GzNoMsg g)) -> Lof d2 LBL2 b0 = Lof d LBL b0).
  { intros b0 [E|H0]; apply HL.
    - subst b0. unfold gz_blks. rewrite GzFlAU.gz_err0U_eq. left. reflexivity.
    - unfold gz_owned in H0. rewrite GzFlAU.gz_err0U_eq.
      change (gz_blks (gz_set_msg GzNoMsg (gz_set_err 0 g))) with (gz_self g :: tl (gz_blks (gz_set_msg GzNoMsg g))).
      right. exact H0. }
  pose proof (GzFlAU.gzrep_err0U m m2 (Lof d LBL) (Lof d2 LBL2) p g Hrep HL' HA N120 N128) as Hrep2.
   
  refine (conj _ (conj Hrep2 (conj _ (conj _ _)))).
  - rewrite GzFlAU.gz_err0U_eq. exact Hmd.
  - rewrite GzFlAU.gz_err0U_eq. exact Hhv.
  - destruct Hwh as [W Hs]. split.
    + exact (GzCompRunPf.gz_error_m_wokw6 g Z_OK None None W).
    + rewrite GzFlAU.gz_err0U_eq. intros Hz. destruct (Hs Hz) as (b & s & k & Ein & Ek & RC).
      exists b, s, k. split; [exact Ein|]. split.
      * rewrite (HL b); [exact Ek|].
        unfold gz_blks. rewrite GzFlAU.gz_err0U_eq.
        cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm].
        rewrite Ein. apply in_app_iff. right. apply in_app_iff. left. left. reflexivity.
      * apply (GzReadFrameU.grfu_rw_cells_agree PS m m2 _ _ RC).
        intros a Ha. change (Z.of_nat (cells_size [c8 (gz_ptr_val (blk_addr k) (gz_next_in g))])) with 8 in Ha.
        apply HA; [left; lia| lia| lia].
  - destruct HIH as (ND & HIN & HINJ).
    split; [| split].
    + apply (proj2 (NoDup_ListNoDup _)). apply blks_nodup_err0U. exact (proj1 (NoDup_ListNoDup _) ND).
    + intros b Hb. pose proof (blks_err0_subU g b Hb) as Hb0. destruct (HIN b Hb0) as (k & Ek & Ik).
      exists k. rewrite (HL b Hb). split; [exact Ek|].
      exact (LibBlkMap.bmap_In _ _ _ _ (eq_trans (HL b Hb) Ek)).
    + intros b1 b2 k1 k2 H1 H2 E1 E2 Eid.
      rewrite (HL b1 H1) in E1. rewrite (HL b2 H2) in E2.
      exact (HINJ b1 b2 k1 k2 (blks_err0_subU g b1 H1) (blks_err0_subU g b2 H2) E1 E2 Eid).
Qed.
