(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP AddrPS GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_B MallocFacts_inv MallocFacts_inv2 MallocFacts_inv3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma hwdec_inbuf : forall b n : Z, forall a : Z, {GzReadP.in_buf b n a} + {~ GzReadP.in_buf b n a}.
Proof.
  intros b n a. unfold GzReadP.in_buf.
  destruct (Z_le_dec b a) as [H1|H1].
  - destruct (Z_lt_dec a (b + n)) as [H2|H2].
    + left. split; assumption.
    + right. intros (_ & H). exact (H2 H).
  - right. intros (H & _). exact (H1 H).
Defined.

 
Lemma hwdec_range : forall x y : Z, forall a : Z, {x <= a < y} + {~ (x <= a < y)}.
Proof.
  intros x y a.
  destruct (Z_le_dec x a) as [H1|H1].
  - destruct (Z_lt_dec a y) as [H2|H2].
    + left. split; assumption.
    + right. intros (_ & H). exact (H2 H).
  - right. intros (H & _). exact (H1 H).
Defined.

Section CANSEC1. Context {rc : runConstT}.

 
Lemma hhdr_img_c : forall s (LBx : list block) (m : mem) (k : block),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP s LBx m -> In k LBx ->
  blk_addr k + blk_size k <= AddrPS.img_lo \/ AddrPS.img_hi + 4 <= blk_addr k.
Proof.
  intros s LBx m b (st & LB0 & HP & STR & MR & (BLK & AR)) HIN.
  assert (IN0 : In b LB0) by (eapply Permutation.Permutation_in; [apply Permutation.Permutation_sym; exact HP| exact HIN]).
  destruct (MallocFacts_inv.areach_inv _ st LB0 AR) as (L & LS & BL & INV & _ & _ & _ & CR).
  pose proof (MallocFacts_inv3.LB_blk_clear _ st L BL LS INV LB0 CR) as BCL.
  pose proof (MallocFacts_B.bc_region _ _ _ (proj1 (List.Forall_forall _ _) BCL b IN0))
    as (r & Hr & Kr & LO & HI & A16 & UNK).
  destruct (RMalloc_ifaceP.rblock_inside st LB0 m b (MallocFacts_inv2.areach_facts_proof _ _ AR) MR IN0)
    as (r2 & g2 & idx2 & Hr2 & _ & _ & LOB & HIB & _ & R4096 & RA & RIMG).
  rewrite Hr in Hr2. injection Hr2 as E2. subst r2.
  destruct RIMG as [I|I]; [left; lia| right; lia].
Qed.

End CANSEC1.
