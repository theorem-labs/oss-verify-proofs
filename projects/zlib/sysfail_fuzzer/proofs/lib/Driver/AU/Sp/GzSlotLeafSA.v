(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.

Section GzSlotLeafSA.
  Context {rc : runConstT}.

   
  Lemma shbase_of_rtA : forall m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> shbase_ok psegsAUS m.
  Proof. intros m H. destruct H as (H1 & _). exact H1. Qed.    

  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  #[local] Abbreviation gzrepA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gzrepA gz_defrep gz_infrep).

   
  Lemma gzrepA_boundsA : forall m L p g, gzrepA m L p g -> 0 <= p /\ p + 248 <= 2^64 /\ gz_ranges g.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     Hs & Hc & L1 & L2 & L3 & L4 & Hr & _).
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    split; [lia| split; [lia| exact Hr]].
  Qed.

  Lemma gzrepA_gzeof_cellsA : forall m L p g, gzrepA m L p g -> 0 < p ->
    GzqLeaf.gzeof_cells psegsAUS m p (gz_mode g) (gz_past g).
  Proof.
    intros m L p g HR P0. pose proof (gzrepA_boundsA m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges in Hr. unfold GzqLeaf.gzeof_cells.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
    split.
    - pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 1 Hc) as X. cbn in X. exact X.
    - pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 17 1 Hc) as X. cbn in X. exact X.
  Qed.

  Lemma gzrepA_gztell_cellsA : forall m L p g, gzrepA m L p g -> 0 < p ->
    GzqLeaf.gztell_cells psegsAUS m p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g).
  Proof.
    intros m L p g HR P0. pose proof (gzrepA_boundsA m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges, gz_s32, gz_s64 in Hr. unfold GzqLeaf.gztell_cells, gz_s32.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [tauto|]. split; [tauto|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 3 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 17 1 Hc) as X; cbn in X; exact X|].
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 22 1 Hc) as X; cbn in X; exact X.
  Qed.

   
  Lemma gzrepA_gzerror_cellsA : forall m L p g, gzrepA m L p g -> 0 < p ->
    exists msg, GzqLeaf.gzerror_cells psegsAUS m p (gz_mode g) (gz_err g) msg.
  Proof.
    intros m L p g HR P0. pose proof (gzrepA_boundsA m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    exists (bv_unsigned (Z_to_bv 64 ma)).
    unfold gz_ranges, gz_s32 in Hr. unfold GzqLeaf.gzerror_cells, gz_s32.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
    split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 23 1 Hc) as X; cbn in X; exact X|].
    rewrite Z_to_bv_bv_unsigned.
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 25 1 Hc) as X; cbn in X; exact X.
  Qed.

  

  Lemma gzrepA_gzoffset_cellsA : forall m L p g, gzrepA m L p g -> 0 < p ->
    GzqLeaf.gzoffset_cells psegsAUS m p (gz_mode g) (gz_fd g) (gz_avail_in g).
  Proof.
    intros m L p g HR P0. pose proof (gzrepA_boundsA m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges, gz_s32, gz_u32 in Hr. unfold GzqLeaf.gzoffset_cells, gz_s32.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [tauto|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 4 2 Hc) as X; cbn in X; exact X|].
    pose proof (GzqRepCellsP.rw_cells_slice psegsAUS m p _ 27 1 Hc) as X; cbn in X; exact X.
  Qed.

   
  Lemma gzrepA_blkA : forall m L p g, gzrepA m L p g -> gz_blkA m p.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & Hr & HRest & HB & HM & HAp & HBlk).
    exact HBlk.
  Qed.

  

  Lemma gz_fp_of_heapA : forall (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface)
      Lay RNG st LB m (L : N -> option ablk3) g (LBL : list ablk3) p,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI Lay RNG st LB m ->
    (forall k, In k LBL -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock k) LB) ->
    gzrepA m L p g -> gz_in_heapA L g LBL -> gz_fpA RNG p.
  Proof.
    intros AI Lay RNG st LB m L g LBL p HP SUB HR IH.
    assert (SELF : exists k, L (gz_self g) = Some k /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr k = p
                             /\ 248 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size k).
    { destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hs & _). exact Hs. }
    destruct SELF as (k & Hk & HA & Hn).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_in_heapA_blk L g LBL (gz_self g) k IH
                  (or_introl eq_refl) Hk) as KIN.
    pose proof (SUB k KIN) as INH.
    destruct k as [[pk Ak] nk].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size in HA, Hn. cbn in HA, Hn. subst Ak.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock in INH. cbn in INH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pk p nk HP INH)
      as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    unfold gz_fpA. split.
    - eapply ExecF.rng_sub'; [exact BRNG| lia].
    - eapply ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma gz_slot_leafA : forall (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface)
      Lay RNG st LB m (L : N -> option ablk3) g (LBL : list ablk3) p,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI Lay RNG st LB m ->
    (forall k, In k LBL -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock k) LB) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    gzrepA m L p g -> gz_in_heapA L g LBL -> 0 < p ->
    GzqLeaf.gzeof_cells psegsAUS m p (gz_mode g) (gz_past g)
    /\ GzqLeaf.gztell_cells psegsAUS m p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g)
    /\ (exists msg, GzqLeaf.gzerror_cells psegsAUS m p (gz_mode g) (gz_err g) msg)
    /\ shbase_ok psegsAUS m /\ gz_blkA m p /\ gz_fpA RNG p.
  Proof.
    intros AI Lay RNG st LB m L g LBL p HP SUB RT HR IH P0.
    split; [exact (gzrepA_gzeof_cellsA m L p g HR P0)|].
    split; [exact (gzrepA_gztell_cellsA m L p g HR P0)|].
    split; [exact (gzrepA_gzerror_cellsA m L p g HR P0)|].
    split; [exact (shbase_of_rtA m RT)|].
    split; [exact (gzrepA_blkA m L p g HR)|].
    exact (gz_fp_of_heapA AI Lay RNG st LB m L g LBL p HP SUB HR IH).
  Qed.

   
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Lemma gz_handle_invA_parts : forall m L p g,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv gz_whinv m L p g ->
    gzrepA m L p g /\ (gz_mode g = GZ_READ -> gz_rhinv m L p g)
    /\ (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ gz_whinv m L p g).
  Proof. intros m L p g H. exact H. Qed.
End GzSlotLeafSA.
