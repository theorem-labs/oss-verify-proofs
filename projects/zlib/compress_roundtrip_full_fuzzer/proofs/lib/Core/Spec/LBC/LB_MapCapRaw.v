(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_MapCapRaw — the request cap of the angelic plain side at a malloc call (        , team-lead R6-iv,
              ). NEW.

    [raw_malloc_cap]: from raw_malloc_L2's start facts (QI2 X P, ROOMX, the budget) with 1 <= n <= 2^30 (the agrees
    pair's request cap ZL2/RtPairA.PAIR_NMAX) and the reserve PHI P <= 2^28 + 2^24 (the heap instance's PQ2), the
    ledger L of the start gives, at the TIGHT budget Bs = PHI P +     + bigb n - 3 pages (<= LBUDGET2):
    - LB_Raw2's qtree2 at Bs (live's malloc_fbnd8 at Bs, LB_Mmc's count);
    - LB_MapCap.mcapL: at every map-creating mmap of malloc's tree, lcnt + 1 <= NMAX2 and mmap_len <= RCAP3.
    The cap comes from REQ at Bs: gm + BB stays at or above its start until malloc's one munmap (LB_MapCap.mmu,
    gmBB_post), and the start's gm + BB is at least     (LB_MapCap.R63_le_gm), so a request is at most
    PHI P + bigb n - 3 pages. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc
  ubsan_halts.Spec.MallocCtrl ubsan_halts.Spec.Prog ubsan_halts.Spec.KInv Core.Spec.KStep ubsan_halts.Spec.MI_Tree
  ubsan_halts.Spec.MI_Inv ubsan_halts.Spec.MI_Kit ubsan_halts.Spec.MI_Arith ubsan_halts.Spec.MI_List
  ubsan_halts.Spec.MI_Geom ubsan_halts.Spec.MI_Ext ubsan_halts.Spec.MI_TF2 ubsan_halts.Spec.MI_WFree2
  ubsan_halts.Spec.MI_WGroup ubsan_halts.Spec.MI_WSlot ubsan_halts.Spec.MI_WMalloc ubsan_halts.Spec.MI_WEnframe2
  ubsan_halts.Spec.MI_Cnt ubsan_halts.Spec.MI_Sim ubsan_halts.Spec.MI_Contracts Core.Spec.LB_Logic Core.Spec.LB_Kernel
  Core.Spec.LB_Embed Core.Spec.LB_Tables Core.Spec.LB_Inv Core.Spec.LB_Sum Core.Spec.LB_Bound Core.Spec.LB_Tree
  Core.Spec.LB_StmtA Core.Spec.LB_WFree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.Unforced Core.Spec.LB_Raw
  Core.Spec.LB_WMalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Embed2 Core.Spec.LBC.LB_Mmc Core.Spec.LBC.LB_Cnt2 Core.Spec.LBC.LB_Raw2
  Core.Spec.LBC.LB_MapCap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling. Context {CE__ : Ceiling}.

Lemma WFL_of_KL L pbrk mo : KL L pbrk mo -> WFL L.
Proof.
  intros HK. split.
  - pose proof (kl_phase _ _ _ HK) as Ph. destruct (ld_brk L) as [|cur|cur| |]; try exact I.
    + exact (proj2 Ph).
    + destruct Ph as (Ec & _ & _ & Hr). split; [exact Hr|]. rewrite Ec.
      pose proof (bv_unsigned_in_range _ (vm_start_brk (m_vmmaps mo))). lia.
    + destruct Ph as (Ec & _). rewrite Ec. pose proof (bv_unsigned_in_range _ (vm_start_brk (m_vmmaps mo))). lia.
  - intros b l Hr. destruct (kl_brkreg _ _ _ HK b l Hr) as (B1 & _ & B3 & _). unfold PGSZ in *. lia.
Qed.

Lemma bigb_le n : 0 <= n <= 2 ^ 30 -> 0 <= bigb n <= 2 ^ 30 + 4096 + 20.
Proof.
  intros Hn. unfold bigb. destruct (MMAP_THRESHOLD <=? n); [| lia].
  pose proof (round_up_pg_le (n + IB + UNIT) ltac:(unfold IB, UNIT; lia)).
  pose proof (round_up_pg_ge0 (n + IB + UNIT) ltac:(unfold IB, UNIT; lia)). unfold IB, UNIT in *. lia.
Qed.

Theorem raw_malloc_cap X P n s mo : 1 <= n <= 2 ^ 30 -> PHI P <= 2 ^ 28 + 2 ^ 24 -> QI2 X P s mo -> ROOMX X P n ->
  PHI P + R63X X + bigb n <= LBUDGET2 ->
  exists L Bs, KL L (ps_brk s) mo /\ LI L mo /\ LN2 L mo /\ Bs <= LBUDGET2
    /\ qtree2 Bs L (cmalloc (ps_m s) n) (fun _ _ => True) /\ mcapL L (cmalloc (ps_m s) n).
Proof.
  intros Hn HPhi [(st & L & BL & LS & Est & INV & SI & HAQ & HK & HL & HN & HP) [HB0 HNG]] HRX HB.
  pose proof (R63X_eq _ _ HP) as R63E. pose proof (ROOMX_eq X BL P n HP HRX) as HR.
  pose proof (bigb_le n ltac:(lia)) as Hbig.
  set (Bs := PHI P + R63 BL + bigb n - 3 * PGSZ).
  assert (HBB : PHI P + R63 BL + bigb n <= Bs + 3 * PGSZ) by (unfold Bs; lia).
  pose proof (lcnt_le_NG st L BL LS P INV SI HAQ HNG) as HCNT.
  assert (QT : qtree Bs L (cmalloc (ps_m s) n) (fun _ _ => True)).
  { rewrite <- Est.
    eapply (qtree_of_full8 pans0 pupd0 pans0_range (RR := MREL)).
    - exact (malloc_INVL st L BL LS n INV ltac:(lia)).
    - exact (malloc_fbnd8 malloc_core_fq_proof st L BL LS P n Bs INV SI HAQ ltac:(lia) HR HBB).
    - exact (malloc_control pans0 pupd0 pans0_range st n tt).
    - intros; exact I. }
  assert (QT2 : qtree2 Bs L (cmalloc (ps_m s) n) (fun _ _ => True)).
  { apply (qtree2_of_mmc _ Bs L _ MMC_MALLOC QT (mmc_cmalloc _ _)); rewrite MMC_MALLOC_val; lia. }
  pose proof (WFL_of_KL L (ps_brk s) mo HK) as W.
  pose proof (R63_le_gm _ _ _ _ _ INV SI) as G.
  assert (BB0 : 0 <= BB L).
  { destruct W as [W1 W2]. unfold BB. destruct (ld_brk L); try (unfold PGSZ; lia);
      destruct (ld_brkreg L) as [[b l]|] eqn:Hr; try lia; destruct (W2 b l eq_refl); lia. }
  exists L, Bs. split; [exact HK|]. split; [exact HL|]. split; [exact HN|].
  split; [unfold Bs, PGSZ in *; lia|]. split; [exact QT2|].
  apply (mcap_of_qtree Bs (gm L + BB L) _ L _ MMC_MALLOC QT (mmu_cmalloc _ _)).
  - rewrite MMC_MALLOC_val. lia.
  - rewrite MMC_MALLOC_val. lia.
  - exact W.
  - intros _. lia.
  - unfold Bs, RCAP3, PGSZ in *. lia.
Qed.

End WithCeiling.
