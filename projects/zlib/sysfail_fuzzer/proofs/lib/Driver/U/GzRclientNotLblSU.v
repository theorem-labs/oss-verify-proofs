(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import F_malloc_free MallocHINV MallocFacts_A Malloc_iface InitMem F_malloc_top Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMallocKit_B RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_inv2 MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzRclientNotLblS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section GzRclientNotLblSU.
  Context {rc : runConstT}.

  Lemma gz_rclient_not_lbl_SU : GzRclientNotLblS.GZ_RCLIENT_NOT_LBL GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rclientU.
  Proof using.
    intros s LB LBL m sp a HR SP RC.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR) as NDI.
    destruct HR as (st & LB0 & HP & _ & MR & [_ AR]).
    pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
    assert (IN0 : forall b, In b (LB ++ LBL) -> In b LB0).
    { intros b Hb. eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hb]. }
     
    assert (GEO : forall b, In b LB0 -> exists r, (s_regions st) !! (fst (blk_slot b)) = Some r /\ r_kind r = RKGroup
              /\ r_base r + 16 <= blk_addr b /\ 0 <= blk_size b
              /\ blk_addr b + blk_size b + 4 <= r_base r + round_up_pg (r_len r)
              /\ r_base r + round_up_pg (r_len r) <= ATOP
              /\ (r_base r + round_up_pg (r_len r) <= AddrUS.img_lo \/ AddrUS.img_hi <= r_base r)).
    { intros b IN.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.rblock_inside st LB0 m b MF MR IN)
        as (r & g & idx & Hr & Hk & SL & LOB & HIB & BZ & R4 & RCT & RI1).
      pose proof (proj1 (List.Forall_forall _ _) (mf_blocks _ _ MF) b IN) as [BS BR _].
      destruct BS as (g' & idx' & SL' & _ & _ & _ & (off & OFF0 & EA & FIT)). rewrite SL in SL'.
      inversion SL'; subst g' idx'. clear SL'.
      pose proof (mf_slots _ _ MF (blk_slot b) g idx SL) as (bb & Hm & Efst & Esnd & IDX).
      change (get_meta_rec (strip st) g) with (get_meta_rec st g) in Hm, Esnd, IDX.
      pose proof (mf_gmeta _ _ MF g bb Hm) as FG. change (get_meta_rec (strip st) g) with (get_meta_rec st g) in FG.
      cbv zeta in FG.
      destruct FG as (_ & _ & _ & LI & _ & _ & _ & _ & (r' & Hr' & _ & B0 & _ & SPAN) & S16 & _).
      change (s_regions (strip st)) with (s_regions st) in Hr'. rewrite <- Efst in Hr'. rewrite Hr in Hr'.
      inversion Hr'; subst r'. clear Hr'.
      rewrite (conc_region' st (blk_slot b) r Hr) in EA.
      unfold sstart_of in Esnd, SPAN. rewrite Hm in Esnd, SPAN. cbn [default from_option id snd] in Esnd, SPAN.
      unfold UNIT, IB in *. rewrite Esnd in EA.
      assert (SK : 0 <= get_stride (get_meta_rec st g) * idx) by (apply Z.mul_nonneg_nonneg; lia).
      assert (SKL : get_stride (get_meta_rec st g) * idx + get_stride (get_meta_rec st g)
                    <= get_stride (get_meta_rec st g) * (m_last_idx (get_meta_rec st g) + 1)).
      { rewrite Z.mul_add_distr_l, Z.mul_1_r. apply Z.add_le_mono_r. apply Z.mul_le_mono_nonneg_l; lia. }
      exists r. repeat split; try assumption; lia. }
     
    pose proof MR as ((_ & _ & RDISJ & _) & _).
    assert (GAP : forall b1 b2, In b1 LB0 -> In b2 LB0 -> blk_slot b1 <> blk_slot b2 ->
              blk_addr b1 + blk_size b1 < blk_addr b2 \/ blk_addr b2 + blk_size b2 < blk_addr b1).
    { intros b1 b2 H1 H2 NE.
      destruct (N.eq_dec (fst (blk_slot b1)) (fst (blk_slot b2))) as [EQ|NEQ].
      - destruct (GzRclientNotLblS.blk_gap_IB _ _ _ AR b1 b2 H1 H2 EQ NE) as [G|G]; unfold IB in G; lia.
      - destruct (GEO b1 H1) as (r1 & Hr1 & K1 & L1 & Z1 & T1 & _).
        destruct (GEO b2 H2) as (r2 & Hr2 & K2 & L2 & Z2 & T2 & _).
        destruct (RDISJ _ _ _ _ Hr1 Hr2 NEQ) as [D|D];
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocRep.lr_lo_group in D by assumption; lia. }
    assert (SLOT : forall b1 b2, In b1 LB0 -> In b2 LB0 -> blk_slot b1 = blk_slot b2 -> b1 = b2).
    { intros b1 b2 H1 H2 E. exact (GzRclientNotLblS.nl_nodup_map_eq blk_slot LB0 b1 b2 (mf_nodup _ _ MF) H1 H2 E). }
    intros [(k & Hk & Ka) | (k & Hk & Ea)].
    - assert (Hk0 : In k LB0) by (apply IN0; apply in_or_app; right; exact Hk).
      destruct (GEO k Hk0) as (rk & Hrk & Kk & Lk & Zk & Tk & Ak & Ik).
      destruct RC as [RC|[RC|(b & Hb & Ba)]].
      + lia.
      + destruct RC as [RC _]. destruct Ik as [Ik|Ik]; lia.
      + assert (Hb0 : In b LB0) by (apply IN0; apply in_or_app; left; exact Hb).
        destruct (decide (blk_slot b = blk_slot k)) as [E|E].
        * pose proof (SLOT b k Hb0 Hk0 E) as ->. exact (GzRclientNotLblS.nl_id_split LB LBL k NDI Hb Hk).
        * destruct (GAP b k Hb0 Hk0 E) as [G|G]; lia.
    - assert (Hk0 : In k LB0) by (apply IN0; exact Hk).
      destruct (GEO k Hk0) as (rk & Hrk & Kk & Lk & Zk & Tk & Ak & Ik).
      destruct RC as [RC|[RC|(b & Hb & Ba)]].
      + lia.
      + destruct RC as [RC _]. destruct Ik as [Ik|Ik]; lia.
      + assert (Hb0 : In b LB0) by (apply IN0; apply in_or_app; left; exact Hb).
        destruct (decide (blk_slot b = blk_slot k)) as [E|E].
        * pose proof (SLOT b k Hb0 Hk0 E) as ->. lia.
        * destruct (GAP b k Hb0 Hk0 E) as [G|G]; lia.
  Qed.
End GzRclientNotLblSU.
