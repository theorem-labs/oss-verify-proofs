(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RHeapHdr4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_B MallocFacts_inv MallocFacts_inv2 MallocFacts_inv3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Theorem rheap_hdr4_spec : rheap_hdr4_stmt.
Proof.
  intros s LB m b (st & LB0 & HP & STR & MR & (BLK & AR)) HIN.
  assert (IN0 : In b LB0) by (eapply Permutation.Permutation_in; [apply Permutation.Permutation_sym; exact HP| exact HIN]).
  destruct (MallocFacts_inv.areach_inv _ st LB0 AR) as (L & LS & BL & INV & _ & _ & _ & CR).
  pose proof (MallocFacts_inv3.LB_blk_ok _ st L BL LS INV LB0 CR) as BOK.
  pose proof (MallocFacts_inv3.LB_blk_clear _ st L BL LS INV LB0 CR) as BCL.
  pose proof (MallocFacts_B.bk_slot _ _ (proj1 (List.Forall_forall _ _) BOK b IN0))
    as (g & i & bg & SL & HO & FB & Hi & NF & (off & OFF0 & EA & FIT & K4 & HK)).
  pose proof (MallocFacts_B.bk_size _ _ (proj1 (List.Forall_forall _ _) BOK b IN0)) as BZ.
  pose proof (MallocFacts_B.bc_region _ _ _ (proj1 (List.Forall_forall _ _) BCL b IN0))
    as (r & Hr & Kr & LO & HI & A16 & UNK).
  unfold MallocFacts_B.hdr_known, aadd in HK. cbn [fst snd] in HK.
  destruct HK as (v3 & lo & hi & K3 & _ & K2 & K1 & _).
  unfold conc, get_region in EA. rewrite Hr in EA. unfold UNIT, IB in *.
  pose proof MR as (WF & _ & _ & _ & _ & SH). pose proof WF as (_ & _ & DJ & _).
  split.
  - intros b' IN' _.
    assert (IN0' : In b' LB0) by (eapply Permutation.Permutation_in; [apply Permutation.Permutation_sym; exact HP| exact IN']).
    pose proof (MallocFacts_B.bc_region _ _ _ (proj1 (List.Forall_forall _ _) BCL b' IN0'))
      as (r' & Hr' & Kr' & LO' & HI' & A16' & UNK').
    destruct (N.eq_dec (fst (blk_slot b')) (fst (blk_slot b))) as [EQ|NEQ].
    + rewrite EQ in Hr', UNK'. rewrite Hr in Hr'. injection Hr' as E'. subst r'.
      destruct (Z_le_gt_dec (blk_addr b' + blk_size b') (blk_addr b - 4)) as [L1|L1]; [left; exact L1|].
      destruct (Z_le_gt_dec (blk_addr b) (blk_addr b')) as [L2|L2]; [right; exact L2|].
      exfalso.
      destruct (UNK' (Z.max (blk_addr b - 4) (blk_addr b')) ltac:(lia)) as [h Hh].
      assert (XC : Z.max (blk_addr b - 4) (blk_addr b') - r_base r = snd (blk_slot b) + 16 * off - 4
                \/ Z.max (blk_addr b - 4) (blk_addr b') - r_base r = snd (blk_slot b) + 16 * off - 3
                \/ Z.max (blk_addr b - 4) (blk_addr b') - r_base r = snd (blk_slot b) + 16 * off - 2
                \/ Z.max (blk_addr b - 4) (blk_addr b') - r_base r = snd (blk_slot b) + 16 * off - 1) by lia.
      destruct XC as [E|[E|[E|E]]]; rewrite E in Hh; congruence.
    + pose proof (lr_lo_group _ Kr) as LR. pose proof (lr_lo_group _ Kr') as LR'.
      destruct (DJ _ _ _ _ Hr' Hr NEQ) as [D|D]; [left| right]; lia.
  - intros x Hx.
    destruct (RMalloc_ifaceP.rblock_inside st LB0 m b (MallocFacts_inv2.areach_facts_proof _ _ AR) MR IN0)
      as (r2 & g2 & idx2 & Hr2 & _ & _ & LOB & HIB & _ & R4096 & RA & RIMG).
    rewrite Hr in Hr2. injection Hr2 as E2. subst r2.
    destruct (SH _ _ Hr Kr) as [(W0 & W1 & WV) _].
    assert (Hi' : 0 <= bv_unsigned x - r_base r < round_up_pg (r_len r)) by lia.
    pose proof (WV _ Hi') as Hw.
    replace (r_base r + (bv_unsigned x - r_base r)) with (bv_unsigned x) in Hw by lia.
    rewrite wa_unsigned_id in Hw.
    rewrite ref_wview_overlay in Hw by lia.
    exact Hw.
Qed.
End CANSEC1.
