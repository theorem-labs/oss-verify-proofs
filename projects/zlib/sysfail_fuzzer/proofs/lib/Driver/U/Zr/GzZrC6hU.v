(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU RMalloc_iface AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Lemma munch_agree : forall (l h : Z) (m m' : mem) (a : Z),
  Frame.munch [(l, h)] m m' -> 0 <= a < 2^64 -> ~ (l <= a < h) -> m' (wa a) = m (wa a).
Proof.
  intros l h m m' a MU Ha Hn. apply MU.
  assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
  rewrite EW. cbn [outside]. split; [lia| exact I].
Qed.

Section GzZrC6hU.
  Context {rc : runConstT}.

  Lemma fp_range : forall (st : PState) (LB LBL : list block) (m : mem) (L : N -> option block) (g : gzst) (a : Z),
    U.RMalloc_iface.RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> gz_blks_fp L (gz_owned g) a -> 0 <= a < ATOP.
  Proof.
    intros st LB LBL m L g a RH (_ & HIN & _) (b & k & Hb & Hk & Hr).
    assert (Ib : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hb).
    destruct (HIN b Ib) as (k' & Ek' & Ik'). rewrite Hk in Ek'. injection Ek' as <-.
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k RH ltac:(apply in_or_app; right; exact Ik'))
      as (H0 & H1 & H2).
    lia.
  Qed.
End GzZrC6hU.

Lemma bytes_prefix : forall (m : mem) A (s : list Z) (N M : nat),
  bytes_at PS m A (zbytes (firstn N s)) -> (M <= N)%nat -> bytes_at PS m A (zbytes (firstn M s)).
Proof.
  intros m A s N M H HMN.
  rewrite <- (firstn_skipn M (firstn N s)) in H. rewrite firstn_firstn in H.
  replace (Init.Nat.min M N) with M in H by lia.
  unfold zbytes in H. rewrite map_app in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma live0 : forall g, gz_avail_in g = 0 -> gz_in_live g = (0, 0).
Proof. intros g H. unfold gz_in_live. destruct (gz_next_in g); [rewrite H; reflexivity| reflexivity]. Qed.

Lemma bufs_true : forall g, gz_size g <> 0 -> gz_bufs g = true.
Proof. intros g H. unfold gz_bufs. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.

Lemma ra232_even : bv_unsigned (Z_to_bv 64 (AddrUS.f_gz_zero + 264)) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
