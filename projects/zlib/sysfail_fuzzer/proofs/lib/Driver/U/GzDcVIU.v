(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzErrorS GzRunFacts GzErrorRun GzReadFacts GzReadRunPf
  GzReadCP0 StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc InflatePadOk InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzKeepSeqP GzFpResultInstP ZliftSRefileP GzDcL0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzAvailPfU GzDecompWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP TrampSysStmt GzBmapLawsInstP GzRpresFreshP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRpresFreshU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHead GzHeader Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RHeapHdr4Proof RMalloc_ifaceP GzRpresFreshU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU ZiStmtZcEQU ZiStmtZcEQWU ZiCopyViewU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcRGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcRU GzDcIU GzDcLU GzDcVU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDecompWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsInstP GzDpostSeqP TrampSysStmt.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation DEFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation RCLP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
#[local] Abbreviation RHEAPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Abbreviation RCLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_range.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation blks_dg2c_cases := GzDcVU.blks_dg2c_cases.
#[local] Abbreviation blks_dg2c_nodup := GzDcVU.blks_dg2c_nodup.
#[local] Abbreviation blks_nd_facts := GzDcVU.blks_nd_facts.
#[local] Abbreviation blks_parts := GzDcVU.blks_parts.
#[local] Abbreviation bmap_app_front := GzDcVU.bmap_app_front.
#[local] Abbreviation cells_from_rw := GzDcVU.cells_from_rw.
#[local] Abbreviation gz_cells_lo26_size := GzDcVU.gz_cells_lo26_size.
#[local] Abbreviation heap_widen := GzDcVU.heap_widen.
#[local] Abbreviation in_blks_app_l := GzDcVU.in_blks_app_l.
#[local] Abbreviation in_in_blks := GzDcVU.in_in_blks.
#[local] Abbreviation inbuf_empty := GzDcVU.inbuf_empty.
#[local] Abbreviation inbuf_reslice := GzDcVU.inbuf_reslice.
#[local] Abbreviation mapped_readable := GzDcVU.mapped_readable.
#[local] Abbreviation nodup_app_neq := GzDcVU.nodup_app_neq.
#[local] Abbreviation out_in_blks := GzDcVU.out_in_blks.
#[local] Abbreviation pad_place_of := GzDcVU.pad_place_of.
#[local] Abbreviation rclr_sub := GzDcVU.rclr_sub.
#[local] Abbreviation rhinv_hasdef := GzDcVU.rhinv_hasdef.
#[local] Abbreviation rw_cells_bytes_swap := GzDcVU.rw_cells_bytes_swap.
#[local] Abbreviation rw_cells_readable := GzDcVU.rw_cells_readable.
#[local] Abbreviation rw_cells_writable := GzDcVU.rw_cells_writable.
#[local] Abbreviation wa_val := GzDcVU.wa_val.
#[local] Abbreviation zs_cells_after := GzDcVU.zs_cells_after.
#[local] Abbreviation bmap_ids := GzDcVU.bmap_ids.
#[local] Abbreviation bmap_lookup := GzDcVU.bmap_lookup.

Section DcInflU.
  Context {rc : runConstT}.
  #[local] Abbreviation ZCPREU := (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU
                                     GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
                                     GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U).
  #[local] Abbreviation ZCPOSTCU := (GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU
                                       GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                                       GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU).
  Variables (Dz Tz : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : word) (j : list byte) (m1 : mem) (b0 : Z) (W : Z -> Prop).
  Hypothesis PRE0 : ZCPREU Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
  Variable ra1 : word.
  Hypothesis PRE1 : ZCPREU (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
  Hypothesis HG0 : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0.
  Variables (s10 s11 : word).
   
  Variable POUT : Z -> Z -> Prop.
  #[local] Abbreviation HX_tab_c := (@GzDcVU.HX_tab_c rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W PRE0 POUT).
  #[local] Abbreviation cells_kept := (GzDcVU.cells_kept sp).
  #[local] Abbreviation cpost_widen := (@GzDcVU.cpost_widen rc LB lo B).
  #[local] Abbreviation fp_listed := (GzDcVU.fp_listed p).
  #[local] Abbreviation frame_kept2 := (@GzDcVU.frame_kept2 rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j PRE0 HDz).
  #[local] Abbreviation heap_below := (@GzDcVU.heap_below rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0 HDz).
  #[local] Abbreviation ids0 := (@GzDcVU.ids0 rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0).
  #[local] Abbreviation inv_heap := (@GzDcVU.inv_heap rc Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT).
  #[local] Abbreviation inv_lr := (@GzDcVU.inv_lr rc Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT).
  #[local] Abbreviation pre0_facts := (@GzDcVU.pre0_facts rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0).
  #[local] Abbreviation repc_cursor := (GzDcVU.repc_cursor p).
  #[local] Abbreviation repc_gzrep := (GzDcVU.repc_gzrep p).
  #[local] Abbreviation rr_keep := (GzDcVU.rr_keep LB sp).
  #[local] Abbreviation spk_val := (@GzDcVU.spk_val rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0 HDz).
  #[local] Abbreviation zpre_next_w := (@GzDcVU.zpre_next_w rc).
  #[local] Abbreviation cpost_trans := (@GzDcVU.cpost_trans rc).
  #[local] Abbreviation cpost_shrink := (@GzDcVU.cpost_shrink rc).
  #[local] Abbreviation xsys_below := (@GzDcVU.xsys_below rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0).
  #[local] Abbreviation ma_fresh := (@GzDcVU.ma_fresh rc Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0 HDz).
  #[local] Abbreviation repc := (GzDcVU.repc p).
  #[local] Abbreviation INVC := (@GzDcVU.INVC rc Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT).
  #[local] Abbreviation Xc := (GzDcVU.Xc d0 LB LBL0 sp p g0 W).
  #[local] Abbreviation Xe := (GzDcVU.Xe d0 LBL0 p g0).
  #[local] Abbreviation Fr := (GzDcVU.Fr LB LBL0 sp).
  #[local] Abbreviation frc := (GzDcVU.frc ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j).
  #[local] Abbreviation outf := (GzDcVU.outf sp tp B b0 W POUT).
  Definition XIU (L : N -> option block) (HA : Z -> option Z) (ist : InflateState.inflate_state) (outp cap : Z)
      (a : Z) : Prop :=
    exists i zr h, GzDcRU.infl_XU L HA (p + 136) ist outp cap i zr h a.
  Hypothesis HDI : 0 <= ZiStmtDU.ZI_STACK_U /\ ZiStmtDU.ZI_STACK_U + 96 <= Dz.
  Hypothesis INFQ : GzDcRGU.infl_stmt_gU POUT.
   
  Hypothesis HPOUT_w : forall o c, POUT o c ->
    (o + c <= AddrUS.img_lo \/ AddrUS.img_hi <= o) \/ ZiStmtZcEQWU.zi_out_rw_ok o c.
  Hypothesis HPOUT_sub : forall o c o' c', POUT o c -> o <= o' -> o' + c' <= o + c -> POUT o' c'.
  Hypothesis HRELRO : forall m1 m2 : mem, GzCallConcU.gzc_prelro0U m1 ->
    (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcU.gzc_prelro0U m2.
  Hypothesis HWdec : forall a : Z, {W a} + {~ W a}.
  Hypothesis HHDR_IMG : forall s (LBx : list block) (m : mem) (k : block), RHEAPP s LBx m -> In k LBx ->
    blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi + 4 <= blk_addr k.

  Lemma infl_call_c : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g -> Z.of_nat (length acc) < had ->
    DState.d_alloc_n d + ZiStmt2DU.ZI2_TICKS < 2^31 ->
    exists (bi : N) (ii : list Z) (q : Z) (kin : block),
      gz_in g = Some (bi, ii) /\ gz_next_in g = GpBuf q /\ Lof d LBL bi = Some kin /\ 0 <= q
      /\ exists HA : Z -> option Z,
      ZCPREU ZiStmtDU.ZI_STACK_U ZiStmt2DU.ZI2_TICKS m st d LB LBL (wz GzDecompWalkU.GD_88) spk tp fc lo B
      /\ implM PS (ZHooksS.zliftZC raw_malloc raw_free (ZiStmtHkU.hi_req ZiStmtHkU.HI_ZC) ZHooksD.G0
                     (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist
                                  (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z)
                                  ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) st
           (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
              ZiStmtZcEQU.zi_hook_postEU
                (GzDcRU.infl_XU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist (b0 + Z.of_nat (length acc))
                   (had - Z.of_nat (length acc)) ist' zr hd') d st LB LBL m
                (wz GzDecompWalkU.GD_88) spk gp tp (wz p) (wz ret) (wz (p + 136)) (wz had) (wz (-1))
                (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 lo B (ZIface.zr_rc zr) d' st'
                (GzDcRU.infl_PU HA (p + 136) (blk_addr kin + q) (GzReadM.gz_in_bytes g) (b0 + Z.of_nat (length acc))
                   (had - Z.of_nat (length acc)) ist ist' zr hd')
                ms')
           (MS (mkR (wz GzDecompWalkU.GD_88) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136))
                    (wz ZIface.Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4))
                    (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6)
               F (wz ZiStmt2DU.U_INFLATE) fc None m (seg_rom PS))
      /\ (forall i zr h x, TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= x < TrampSysStmt.SYS_END AddrUS.d_fabsent ->
            ~ GzDcRU.infl_XU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist (b0 + Z.of_nat (length acc))
                (had - Z.of_nat (length acc)) i zr h x).
  Proof using HDI HDz HHDR_IMG HPOUT_sub HPOUT_w INFQ PRE0.
    intros had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HAI HLT TK.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof RHv as RHv'. destruct RHv' as (_ & _ & BUF & _ & _ & AIN & NIN & _).
    destruct BUF as [(Z0 & _)|(SZp & bi & ii & bo & oo & Ei & Lii & Eo & Loo)]; [lia|].
    destruct (NIN HAI) as (q & Eq & Q0 & Q1).
    pose proof HEAP as (NDs & HIN & INJ).
    destruct (HIN bi (in_in_blks g bi ii Ei)) as (kin & Lkin & Hkin).
    assert (Hkin' : In kin (LB ++ LBL)) by (apply in_or_app; right; exact Hkin).
    destruct (blks_parts g bi ii bo oo NDg Ei Eo) as (Nio & STRM).
    assert (Nsi : gz_self g <> bi).
    { intros E. pose proof NDg as N'. unfold gz_blks in N'. rewrite Ei in N'. cbn [app] in N'.
      apply NoDup_cons_iff in N' as (NI & _). apply NI. rewrite E. right. left. reflexivity. }
     
    pose proof REP as REP'.
    destruct REP' as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & Hc & L1 & L2 & L3 & L4
                      & RG & RST & BF & MD & AP).
    destruct RST as (_ & _ & _ & BUFS & _).
    assert (Ebufs : gz_bufs g = true)
      by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    destruct (BUFS Ebufs) as (BIN & _).
    rewrite Ei in BIN. unfold gz_in_live in BIN. rewrite Eq in BIN.
    rewrite (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)) in BIN. cbn [fst snd] in BIN.
    destruct BIN as (BIi & R1 & R2 & j1 & j2 & RC).
    destruct BIi as (kin' & Lk' & Eia & Hsz). rewrite Lkin in Lk'. injection Lk' as <-.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m kin RH Hkin') as (K1 & K2 & K3 & K4 & K5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RHeapHdr4Proof.rheap_hdr4_spec st (LB ++ LBL) m kin RH Hkin') as (HAP & HMP).
    pose proof (HHDR_IMG st (LB ++ LBL) m kin RH Hkin') as HIMG.
    assert (LIN : ZIface.zlength (GzReadM.gz_in_bytes g) <= gz_avail_in g).
    { unfold GzReadM.gz_in_bytes, ZIface.zlength. rewrite Ei, Eq.
      pose proof (firstn_le_length (Z.to_nat (gz_avail_in g)) (skipn (Z.to_nat q) ii)) as Hf. lia. }
     
    assert (PAD : InflPadPlace.pad_place PS m (blk_addr kin + q)).
    { apply pad_place_of; [lia| lia|].
      intros x Hx. destruct (Z_lt_le_dec x (blk_addr kin)) as [Lx|Lx].
      - apply (mapped_readable m (blk_addr kin - 4) 4 x HMP); lia.
      - apply (rw_cells_readable m ia _ x RC). cbn [cells_size csize].
        first [solve [clear - Lx Hx Eia R1 R2; lia] | lia]. }
    assert (PIMG : blk_addr kin + q + ZIface.zlength (GzReadM.gz_in_bytes g) <= AddrUS.img_lo
                   \/ AddrUS.img_hi <= blk_addr kin + q - 4)
      by (destruct HIMG as [H|H]; [left| right]; lia).
     
    assert (APK : forall b' k', In b' (gz_blks g) -> b' <> bi -> Lof d LBL b' = Some k' ->
                    forall x, blk_addr kin + q - 4 <= x < blk_addr kin + q ->
                    ~ (blk_addr k' <= x < blk_addr k' + blk_size k')).
    { intros b' k' Hb' Nb Lk x Hx Rx.
      assert (NE : blk_id k' <> blk_id kin)
        by (intros Eid; exact (Nb (INJ b' bi k' kin Hb' (in_in_blks g bi ii Ei) Lk Lkin Eid))).
      assert (Hk'' : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)).
      destruct (Z_lt_le_dec x (blk_addr kin)) as [Lx|Lx].
      - assert (Nk : k' <> kin) by (intros ->; exact (NE eq_refl)).
        destruct (HAP k' Hk'' Nk) as [H|H]; first [solve [clear - Hx Lx Rx H; lia] | lia].
      - destruct (GzCallConcU.gzc_rheap_disjU st (LB ++ LBL) m k' kin RH Hk'' Hkin' NE) as [H|H];
          first [solve [clear - Hx Lx Rx H Hsz Eia R1 R2; lia] | lia]. }
    assert (STB : forall b', In b' (inf_blks ist) -> In b' (gz_blks g) /\ b' <> bo /\ b' <> bi /\ b' <> gz_self g).
    { intros b' Hb'. assert (Hb'' : In b' (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb').
      split; [|exact (STRM b' Hb'')].
      unfold gz_blks. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
      exact Hb''. }
    assert (PADAP : forall x, blk_addr kin + q - 4 <= x < blk_addr kin + q ->
                      ~ fp_strm (p + 136) x /\ ~ fp_blks (Lof d LBL) (inf_blks ist) x).
    { intros x Hx. split.
      - intros Hs. cbv [fp_strm] in Hs. change (Z.of_N _) with 112 in Hs.
        destruct BI as (ks & Lks & Eks & Hks).
        refine (APK (gz_self g) ks _ Nsi Lks x Hx _); [unfold gz_blks; left; reflexivity| lia].
      - intros (b' & k' & Hb' & Lk & Rx). destruct (STB b' Hb') as (Hb'' & _ & Nb & _).
        exact (APK b' k' Hb'' Nb Lk x Hx Rx). }
     
    destruct (repc_cursor m (Lof d LBL) g _ _ REP (rhinv_hasdef g RHv)) as (CNO & CAO).
    assert (OUTB : exists junk, rw_cells PS m (b0 + Z.of_nat (length acc))
                                  [CB (Z.to_nat (had - Z.of_nat (length acc))) junk]).
    { destruct OUT as (junk & OBy). exists junk.
      change [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]
        with ([CB (length acc) (zbytes acc)] ++ [CB (Z.to_nat (had - Z.of_nat (length acc))) junk]) in OBy.
      apply GzDcVU.rw_cells_split_g in OBy as (_ & OB2).
      match type of OB2 with rw_cells _ _ ?A _ => replace A with (b0 + Z.of_nat (length acc)) in OB2 by (cbn; lia) end.
      exact OB2. }
    destruct OUTB as (junk & OUTB).
    assert (HOUT2 : RCLR (LB ++ LBL) (bv_unsigned spk) (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc))).
    { apply (rclr_sub _ _ b0 had); [exact RR| lia| lia| lia]. }
    assert (HOUTAP : forall x, b0 + Z.of_nat (length acc) <= x < b0 + Z.of_nat (length acc) + (had - Z.of_nat (length acc)) ->
               ~ fp_strm (p + 136) x /\ ~ fp_blks (Lof d LBL) (inf_blks ist) x
               /\ ~ (blk_addr kin + q - 4 <= x < blk_addr kin + q + ZIface.zlength (GzReadM.gz_in_bytes g))
               /\ ~ ZiStmtHkU.hi_X ZiStmtHkU.HI_ZC x).
    { intros x Hx. assert (Hx' : b0 <= x < b0 + had) by lia.
      split; [|split; [|split]].
      - intros Hs. apply (OAP x Hx'). cbv [fp_strm] in Hs. change (Z.of_N _) with 112 in Hs. lia.
      - intros (b' & k' & Hb' & Lk & Rx). destruct (STB b' Hb') as (Hb'' & Nbo & _ & Nbs).
        destruct (OB x Hx' b' k' Hb'' Nbs Lk Rx) as (oo' & Eo'). rewrite Eo in Eo'. injection Eo' as E1 _.
        exact (Nbo (eq_sym E1)).
      - intros Hin. destruct (Z_lt_le_dec x (blk_addr kin)) as [Lx|Lx].
        + destruct (CL x Hx') as (C1 & _).
          assert (KB : blk_addr kin < bv_unsigned spk)
            by (apply (heap_below st (LB ++ LBL) m (blk_addr kin) RH); exists kin; split; [exact Hkin'| lia]).
          destruct C1 as [C|[C|(k' & Hk' & Rk)]].
          * lia.
          * destruct HIMG as [H|H]; lia.
          * assert (Nk : k' <> kin) by (intros ->; lia).
            destruct (HAP k' Hk' Nk) as [H|H]; lia.
        + assert (Rx : blk_addr kin <= x < blk_addr kin + blk_size kin) by lia.
          destruct (OB x Hx' bi kin (in_in_blks g bi ii Ei) (fun E => Nsi (eq_sym E)) Lkin Rx) as (oo' & Eo').
          rewrite Eo in Eo'. injection Eo' as E1 _. exact (Nio (eq_sym E1)).
      - cbn [ZiStmtHkU.hi_X ZiStmtHkU.HI_ZC]. unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK. intros Hz.
        unfold ZiStmtZcEQWU.zi_out_rw_ok in OF3.
        first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    assert (PRE : ZCPREU ZiStmtDU.ZI_STACK_U ZiStmt2DU.ZI2_TICKS m st d LB LBL (wz GzDecompWalkU.GD_88)
                    spk tp fc lo B).
    { apply P1; [lia| lia| unfold ZiStmt2DU.ZI2_TICKS; lia| exact TK|]. vm_compute. reflexivity. }
    destruct (GzDcRU.infl_at_repU INFQ ZiStmtDU.ZI_STACK_U ZiStmt2DU.ZI2_TICKS m st d LB LBL (wz GzDecompWalkU.GD_88)
                spk gp tp t0 t1 t2 (wz p) (wz ret) a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3))
                (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6 F fc lo B p g z ist q (blk_addr kin + q)
                (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) junk PRE (Z.le_refl _) (Z.le_refl _)
                (repc_gzrep _ _ _ _ _ REP) (heap_widen _ _ LB LBL HEAP) RHv HS HAI
                (ex_intro _ bi (ex_intro _ ii (ex_intro _ kin (conj Ei (conj Lkin (conj Eq eq_refl)))))) PAD PIMG PADAP
                CNO CAO OUTB ltac:(lia) ltac:(split; [lia| apply (HPOUT_sub _ _ _ _ OF3p); lia]) HOUT2 ltac:(lia) HOUTAP)
      as (HA & IMP).
    exists bi, ii, q, kin. split; [exact Ei|]. split; [exact Eq|]. split; [exact Lkin|]. split; [exact Q0|].
    exists HA. split; [exact PRE|]. split; [exact IMP|].
    intros i zr h x Hx Hxi. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Hx.
    unfold GzDcRU.infl_XU, ZiStmtHkU.zi2X_h in Hxi.
    destruct Hxi as [Hs|[(b' & k' & Hb' & Lk & Rx)|[Ho|[(Hhp & _)|Hz]]]].
    - cbv [fp_strm] in Hs. change (Z.of_N _) with 112 in Hs.
      destruct BI as (ks & Lks & Eks & Hks).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m ks RH
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lks)))) as (_ & _ & _ & _ & Kks). lia.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k' RH
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk)))) as (_ & _ & _ & _ & Kk). lia.
    -  
      destruct (CL x ltac:(lia)) as (_ & NX). apply NX. unfold GzCallP.gz_xsys. left.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
    - exact (Hhp eq_refl).
    - cbn [ZiStmtHkU.hi_X ZiStmtHkU.HI_ZC] in Hz. unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK in Hz. lia.
  Qed.

   
  Lemma cpost_drop_xsys : forall (LBLx : list block) (X Y : Z -> Prop) stx (mx : mem) st' d' (m' : mem) LBL' fc',
    RHEAPP stx (LB ++ LBLx) mx ->
    ZCPOSTCU spk tp LB LBLx (fun a => X a \/ Y a) lo mx st' d' m' LBL' fc' B ->
    (forall a, Y a -> GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) ->
    ZCPOSTCU spk tp LB LBLx X lo mx st' d' m' LBL' fc' B.
  Proof using PRE0.
    intros LBLx X Y stx mx st' d' m' LBL' fc' RHx H HY.
    destruct pre0_facts as (_ & _ & Etp & _).
    destruct H as [DP [XP [ND IDS]]].
    destruct DP as (MI & STK & AUX & RH & LR & RP & SC & ER & SR & LV).
    refine (conj (conj MI (conj STK (conj AUX (conj RH (conj LR (conj _ (conj SC (conj ER (conj SR _)))))))))
              (conj XP (conj ND IDS))).
    - exact (USpPres.rpres_weaken _ _ _ _ _ _ mx m' RP (Z.le_refl _) (fun b Hb => Hb)
               (fun a Ha => match Ha with
                            | or_introl (or_introl Hx) => or_introl Hx
                            | or_introl (or_intror Hy) => or_intror (HY a Hy)
                            | or_intror Hs => or_intror Hs end)).
    - intros k Hk. destruct (LV k Hk) as [Hk'|HX]; [left; exact Hk'| right]. intros a Ha.
      destruct (HX a Ha) as [Hx|Hy]; [exact Hx|]. exfalso.
      apply (GzCallConcU.gzc_heap_apart_xsysU stx (LB ++ LBLx) mx a RHx
               (ex_intro _ k (conj (in_or_app _ _ _ (or_intror Hk)) Ha))).
      pose proof (HY a Hy) as Hs. rewrite Etp in Hs. exact Hs.
  Qed.

   
  Lemma oldkeep_app_fresh : forall (d d1 : DS) (nb : list (N * (bptr * Z))),
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b) -> GzKeepSeqP.gz_oldkeep d d1.
  Proof using.
    intros d d1 nb EB FR x e Hx Hl. rewrite EB in Hl.
    assert (NIn : ~ In x (map fst nb)) by (intros Hin; pose proof (FR x Hin); lia).
    rewrite (ZliftSRefileP.rf_lookup_app_notin x nb _ NIn) in Hl. exact Hl.
  Qed.

  

  Lemma prelro_after : forall st (LBx : list block) (m m' : mem) (X Xh : Z -> Prop),
    GzCallConcU.gzc_prelro0U m -> RHEAPP st LBx m ->
    (forall a, Xh a -> GzCallP.gz_in_blks LBx a) ->
    USpPres.rpres LBx (bv_unsigned spk)
      (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) m m' ->
    (forall a, X a -> Xh a \/ W a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) ->
    GzCallConcU.gzc_prelro0U m'.
  Proof using HRELRO HWdec PRE0.
    intros st LBx m m' X Xh PR RH HXh RP HX.
    destruct pre0_facts as (_ & _ & Etp & _).
    pose (mm := fun x : word => if HWdec (bv_unsigned x) then m x else m' x).
    assert (PRm : GzCallConcU.gzc_prelro0U mm).
    { refine (GzCallConcU.gzc_prelro_rpresU st LBx (bv_unsigned spk) Xh m mm PR RH HXh _).
      intros a Ha Hc Hn.
      assert (E : mm (Mem.wa a) = m (Mem.wa a)).
      { unfold mm. rewrite wa_val by exact Ha. destruct (HWdec a) as [Hw|Hw]; [reflexivity|].
        refine (proj1 (RP a Ha Hc _)). intros [Hx|Hs].
        - destruct (HX a Hx) as [H|[H|H]].
          + exact (Hn (or_introl H)).
          + exact (Hw H).
          + apply Hn. right. rewrite Etp in H. exact H.
        - apply Hn. right. rewrite Etp in Hs. exact Hs. }
      split; [exact E|]. intros Wv. unfold wview in *. rewrite E. exact Wv. }
    apply (HRELRO mm m' PRm). intros x Hx. unfold mm. destruct (HWdec (bv_unsigned x)) as [Hw|Hw]; [contradiction| reflexivity].
  Qed.

   
  Lemma xi_parts : forall L HA ist outp cap a, XIU L HA ist outp cap a ->
    fp_strm (p + 136) a \/ fp_blks L (inf_blks ist) a \/ (outp <= a < outp + cap)
    \/ ZcHookU.zc_X a.
  Proof using.
    intros L HA ist outp cap a (i & zr & h & H). unfold GzDcRU.infl_XU, ZiStmtHkU.zi2X_h in H.
    destruct H as [H|[H|[H|[(Hh & _)|H]]]].
    - left. exact H.
    - right. left. exact H.
    - right. right. left. exact H.
    - exfalso. exact (Hh eq_refl).
    - right. right. right. exact H.
  Qed.

   
  Lemma strm_blk_ok : forall g b, List.NoDup (gz_blks g) -> In b (gz_strm_blks (gz_strm g)) ->
    In b (gz_blks g) /\ b <> gz_self g.
  Proof using.
    intros g b ND Hb.
    assert (Hb' : In b (gz_blks g)).
    { unfold gz_blks. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; right.
      exact Hb. }
    split; [exact Hb'|]. intros ->.
    refine (nodup_app_neq [gz_self g; gz_path_blk g] _ (gz_self g) (gz_self g) ND _ _ eq_refl); [left; reflexivity|].
    apply in_or_app; right. apply in_or_app; right. apply in_or_app; right. exact Hb.
  Qed.

   
  Lemma zcx_xsys : forall a, ZcHookU.zc_X a -> GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a.
  Proof using.
    intros a Ha. right. right. unfold ZcHookU.zc_X in Ha. unfold SchedRepSU.sched_fpSU. left. lia.
  Qed.

  

  Lemma infl_ctl_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (nb : list (N * (bptr * Z))) (NL : list block),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      spk tp LB LBL (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL (NL ++ LBL) ->
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
    (forall (D T : Z) (ra' : word), 0 <= D -> D + 96 <= Dz -> 0 <= T -> DState.d_alloc_n d1 + T < 2^31 ->
       bv_unsigned ra' mod 2 = 0 -> ZCPREU D T m' st1 d1 LB (NL ++ LBL) ra' spk tp fc' lo B)
    /\ ZCPOSTCU spk tp LB LBL0 Xc lo m1 st1 d1 m' (NL ++ LBL) fc' B
    /\ (forall k, In k LBL0 -> In k (NL ++ LBL) \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> Xe a))
    /\ GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d0 d1 LBL0 (NL ++ LBL)
    /\ rw_cells PS m' (bv_unsigned sp + -96) frc
    /\ (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (NL ++ LBL) a)
    /\ DState.d_alloc_n d0 <= DState.d_alloc_n d1.
  Proof using HDz HPOUT_w HRELRO HWdec PRE0 PRE1.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL INV HS CP1 LK1 EB Esc Ecf AMa FRS.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof (inv_lr m st d LBL fc g had acc INV) as LR.
    destruct ids0 as (_ & LT0 & R0).
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    destruct pre0_facts as (HAT & Hlo & Etp & HSB).
    pose proof spk_val as Ek. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof CP1 as CP1'. destruct CP1' as [DP1 [_ [ND1 _]]].
    destruct DP1 as (_ & _ & _ & RHn & LR1 & RP1 & _ & _ & _ & LV1).
    pose proof PRE1 as [DPE _]. destruct DPE as (RH1 & _).
    set (XI1 := XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                  (had - Z.of_nat (length acc))) in *.
    set (Xh := fun a => fp_strm (p + 136) a \/ fp_blks (Lof d LBL) (inf_blks ist) a).
    assert (XHp : forall a, Xh a -> gzfp (Lof d LBL) p g a).
    { intros a [Hs|(b' & k' & Hb' & Lk & Ra)].
      - left. cbv [fp_strm] in Hs. change (Z.of_N _) with 112 in Hs. lia.
      - right. assert (Hb'' : In b' (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb').
        destruct (strm_blk_ok g b' NDg Hb'') as (Hb3 & Ns).
        exists b', k'. split; [exact Hb3|]. split; [exact Ns|]. split; [exact Lk| exact Ra]. }
    assert (XHl : forall a, Xh a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (in_blks_app_l LB LBL a (fp_listed d LBL g a SB (XHp a Ha)))).
    assert (XHb : forall a, Xh a -> a < bv_unsigned spk)
      by (intros a Ha; exact (heap_below st (LB ++ LBL) m a RH (XHl a Ha))).
    assert (HIMGX : forall a, GzCallP.gz_in_blks (LB ++ LBL) a -> a < AddrUS.img_lo \/ AddrUS.img_hi <= a).
    { intros a (k & Hk & Ra).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH Hk) as (_ & _ & _ & _ & K5). lia. }
    assert (XPART : forall a, XI1 a -> Xh a \/ (b0 <= a < b0 + had) \/ ZcHookU.zc_X a).
    { intros a Ha. destruct (xi_parts _ _ _ _ _ a Ha) as [H|[H|[H|H]]].
      - left. left. exact H.
      - left. right. exact H.
      - right. left. lia.
      - right. right. exact H. }
     
    assert (TLS : forall i, 0 <= i < 8 -> ~ XI1 (bv_unsigned tp - 48 + i)).
    { intros i Hi Hx. rewrite Etp in Hx. unfold GzCallConcU.gzc_RATPU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP in Hx.
      rewrite unsigned_lit in Hx by lia.
      destruct (XPART _ Hx) as [H|[H|H]].
      - destruct (HIMGX _ (XHl _ H)) as [H'|H']; lia.
      - apply (OF6 _ H). rewrite Etp. unfold GzCallConcU.gzc_RATPU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP. rewrite unsigned_lit by lia. lia.
      - unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQWU.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    split.
    { intros D T ra' HD0 HD HT0 HT Hra.
      pose proof (P1 (Dz - 96) 0 ra' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hra) as P0.
      pose proof P0 as [_ XP0]. destruct XP0 as (_ & _ & _ & _ & _ & PR0 & _).
      assert (PR1 : GzCallConcU.gzc_prelro0U m').
      { refine (prelro_after st (LB ++ LBL) m m' XI1 Xh PR0 RH XHl RP1 _).
        intros a Ha. destruct (XPART a Ha) as [H|[H|H]]; [left; exact H| right; left; exact (OF5 a H)|].
        right; right. exact (zcx_xsys a H). }
      exact (zpre_next_w (Dz - 96) 0 D T m st d LB LBL ra' ra' spk tp fc lo B XI1 st1 d1 m' (NL ++ LBL) fc' P0 CP1
               PR1 TLS ltac:(lia) Hra Esc Ecf AMa HT). }
    split.
    { pose proof (cpost_trans spk tp LB LBL0 LBL (NL ++ LBL) Xc XI1 lo B m1 m m' st st1 d d1 fc fc' CPc CP1) as CT.
      pose proof (cpost_widen spk tp LBL0 _ (fun a => (Xc a \/ Xh a) \/ ZcHookU.zc_X a) m1 st1 d1 m' (NL ++ LBL) fc'
                    CT ltac:(intros a [Ha|Ha]; [left; left; exact Ha|];
                             destruct (XPART a Ha) as [H|[H|H]];
                             [left; right; exact H| left; left; right; left; exact (OF5 a H)| right; exact H])) as CT1.
      pose proof (cpost_drop_xsys LBL0 (fun a => Xc a \/ Xh a) ZcHookU.zc_X st0 m1 st1 d1 m' (NL ++ LBL) fc' RH1 CT1
                    zcx_xsys) as CT2.
      apply (cpost_shrink spk tp LB LBL0 (NL ++ LBL) Xc Xh lo B m1 m' st1 d1 fc' CT2).
      intros a Ha. destruct (FP a (XHp a Ha)) as [He|Hn]; [left; left; exact He| right].
      split.
      - exact (GzRpresFreshU.gz_rclient_freshU st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH (XHl a Ha) Hn
                 (XHb a Ha)).
      - intros HL. apply Hn. exact (in_blks_app_l LB LBL0 a HL). }
    split.
    { intros k Hk. destruct (BK0 k Hk) as [H|H]; [left; apply in_or_app; right; exact H| right; exact H]. }
    split.
    { assert (NDL1 : List.NoDup (map blk_id LBL)).
      { pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RH) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
      exact (GzKeepSeqP.gz_lkeep_trans d0 d d1 LBL0 LBL (NL ++ LBL) LK0 LK1
               (oldkeep_app_fresh d d1 nb EB (fun b Hb => proj1 (FRS b Hb))) LT0 AN R0 LR NDL1). }
    split.
    { refine (frame_kept2 (LB ++ LBL) XI1 m m' RP1 _ FR).
      intros a Ha. destruct (XPART a Ha) as [H|[H|H]]; [left; exact (XHb a H)| exact (OF8 a H)|].
      left. unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQWU.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    split.
    { intros a Ha. destruct (SB a Ha) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
    lia.
  Qed.

   
  Lemma infl_hnd_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (nb : list (N * (bptr * Z))) (NL : list block) ri,
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      spk tp LB LBL (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
    List.NoDup (map fst nb) -> LibBlkMap.lbl_rel nb NL ->
    Permutation (map fst nb ++ inf_blks ist) (inf_blks (fst (fst ri))) ->
    (forall a, gzfp (Lof d1 (NL ++ LBL)) p (GzDcL0.dg2c g ri) a -> Xe a \/ ~ GzCallP.gz_in_blks (LB ++ LBL0) a)
    /\ gz_in_heap (Lof d1 (NL ++ LBL)) (GzDcL0.dg2c g ri) (NL ++ LBL)
    /\ (forall a, b0 <= a < b0 + had -> forall b s k, gz_msg (GzDcL0.dg2c g ri) = GzMsg b s ->
          Lof d1 (NL ++ LBL) b = Some k -> ~ (blk_addr k <= a < blk_addr k + blk_size k))
    /\ (forall a, b0 <= a < b0 + had -> forall b k, In b (gz_blks (GzDcL0.dg2c g ri)) ->
          b <> gz_self (GzDcL0.dg2c g ri) -> Lof d1 (NL ++ LBL) b = Some k ->
          blk_addr k <= a < blk_addr k + blk_size k -> exists oo, gz_out (GzDcL0.dg2c g ri) = Some (b, oo))
    /\ (forall a, b0 <= a < b0 + had -> RCLP (LB ++ NL ++ LBL) (bv_unsigned spk) a
                                     /\ ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
    /\ RCLR (LB ++ NL ++ LBL) (bv_unsigned spk) b0 had.
  Proof using HDz PRE0.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri INV HS CP1 EB FRS NDnb LRnb PERM.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    pose proof CP1 as CP1'. destruct CP1' as [DP1 [_ [ND1 _]]].
    destruct DP1 as (_ & _ & _ & RHn & LR1 & RP1 & _ & _ & _ & LV1).
    pose proof (GzBmapLawsInstP.rheap_nodup_U st1 (LB ++ NL ++ LBL) m' RHn) as NDA'.
    assert (NDNL : List.NoDup (map blk_id (NL ++ LBL)))
      by (pose proof NDA' as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
     
    assert (OLDID : forall b, In b (gz_blks g) -> ~ In b (map fst nb)).
    { intros b Hb Hin. pose proof (INCg b Hb) as Hb'. apply in_map_iff in Hb'. destruct Hb' as (x & Ex & Hx).
      rewrite Forall_forall in LTd. pose proof (LTd x Hx) as Hlt. rewrite Ex in Hlt. pose proof (FRS b Hin). lia. }
    assert (LOLD : forall b, ~ In b (map fst nb) -> Lof d1 (NL ++ LBL) b = Lof d LBL b).
    { intros b NIn. rewrite EB. exact (LibBlkMap.bmap_app_new nb NL (DState.d_blocks d) LBL b LRnb NIn). }
    assert (LNEW : forall b k, In b (map fst nb) -> Lof d1 (NL ++ LBL) b = Some k -> In k NL).
    { intros b k Hin Lk. destruct (bmap_app_front nb NL (DState.d_blocks d) LBL b LRnb Hin) as (k' & Ek & Hk').
      rewrite EB in Lk. rewrite Ek in Lk. injection Lk as <-. exact Hk'. }
     
    assert (NEWAP : forall k a, In k NL -> blk_addr k <= a < blk_addr k + blk_size k ->
                      forall k0, In k0 (LB ++ LBL) -> ~ (blk_addr k0 <= a < blk_addr k0 + blk_size k0)).
    { intros k a Hk Ra k0 Hk0 Ra0.
      assert (NE : blk_id k0 <> blk_id k).
      { apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        - exact (GzFpResultInstP.nodup_map_app_neq blk_id LB (NL ++ LBL) k0 k NDA' Hk0 (in_or_app _ _ _ (or_introl Hk))).
        - intros Eid. exact (GzFpResultInstP.nodup_map_app_neq blk_id NL LBL k k0 NDNL Hk Hk0 (eq_sym Eid)). }
      assert (Hk0' : In k0 (LB ++ NL ++ LBL)).
      { apply in_app_or in Hk0. apply in_or_app. destruct Hk0 as [Hk0|Hk0]; [left; exact Hk0|].
        right. apply in_or_app. right. exact Hk0. }
      assert (Hk' : In k (LB ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hk).
      destruct (GzCallConcU.gzc_rheap_disjU st1 (LB ++ NL ++ LBL) m' k0 k RHn Hk0' Hk' NE); lia. }
     
    assert (OUTNEW : forall k a, In k NL -> blk_addr k <= a < blk_addr k + blk_size k -> b0 <= a < b0 + had -> False).
    { intros k a Hk Ra Ha. destruct (CL a Ha) as (C1 & _).
      assert (Hk' : In k (LB ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hk).
      destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL) a) as [(k0 & Hk0 & Ra0)|NIB].
      - exact (NEWAP k a Hk Ra k0 Hk0 Ra0).
      - exact (GzRpresFreshU.gz_rclient_freshU st1 (LB ++ LBL) (LB ++ NL ++ LBL) m' (bv_unsigned spk) a RHn
                 (ex_intro _ k (conj Hk' Ra)) NIB (heap_below st1 (LB ++ NL ++ LBL) m' a RHn (ex_intro _ k (conj Hk' Ra)))
                 C1). }
    split.
    { intros a [Hp|(b & k & Hb & Ns & Lk & Ra)]; [exact (FP a (or_introl Hp))|].
      destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
      - pose proof (LNEW b k Hin Lk) as Hk.
        destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL0) a) as [(k0 & Hk0 & Ra0)|Hn]; [| right; exact Hn].
        apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        + exfalso. exact (NEWAP k a Hk Ra k0 (in_or_app _ _ _ (or_introl Hk0)) Ra0).
        + destruct (BK0 k0 Hk0) as [HkL|HXe]; [| left; exact (HXe a Ra0)].
          exfalso. exact (NEWAP k a Hk Ra k0 (in_or_app _ _ _ (or_intror HkL)) Ra0).
      - destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb) as [Hb'|Hb']; [contradiction|].
        rewrite (LOLD b NIn) in Lk. apply FP. right. exists b, k. split; [exact Hb'|]. split; [exact Ns| split; assumption]. }
    split.
    { split.
      - apply NoDup_ListNoDup. apply (blks_dg2c_nodup g ri z ist (map fst nb) HS PERM NDnb NDg).
        intros b Hb Hb'. exact (OLDID b Hb' Hb).
      - split.
        + intros b Hb. destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
          * destruct (bmap_app_front nb NL (DState.d_blocks d) LBL b LRnb Hin) as (k & Ek & Hk).
            exists k. split; [rewrite EB; exact Ek| apply in_or_app; left; exact Hk].
          * destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb) as [Hb'|Hb']; [contradiction|].
            destruct HEAP as (_ & HIN & _). destruct (HIN b Hb') as (k & Lk & Hk).
            exists k. split; [rewrite (LOLD b NIn); exact Lk| apply in_or_app; right; exact Hk].
        + intros b1 b2 k1 k2 _ _ L1 L2 Eid.
          assert (Ek : k1 = k2)
            by exact (GzFpResultInstP.nodup_map_eq blk_id (NL ++ LBL) k1 k2 NDNL (LibBlkMap.bmap_In _ _ _ _ L1)
                        (LibBlkMap.bmap_In _ _ _ _ L2) Eid).
          subst k2. exact (GzFpResultInstP.bmap_inj _ _ b1 b2 k1 LR1 ND1 NDNL L1 L2). }
    split.
    { intros a Ha b s k Em Lk. change (gz_msg g = GzMsg b s) in Em.
      assert (Hb : In b (gz_blks g))
        by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_msg g b s Em)).
      rewrite (LOLD b (OLDID b Hb)) in Lk. exact (MA a Ha b s k Em Lk). }
    split.
    { intros a Ha b k Hb Ns Lk Ra. change (exists oo, gz_out g = Some (b, oo)). change (b <> gz_self g) in Ns.
      destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
      - exfalso. exact (OUTNEW k a (LNEW b k Hin Lk) Ra Ha).
      - destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb) as [Hb'|Hb']; [contradiction|].
        rewrite (LOLD b NIn) in Lk. exact (OB a Ha b k Hb' Ns Lk Ra). }
    split.
    { intros a Ha. destruct (CL a Ha) as (C1 & C2). split; [|exact C2].
      apply (GzCallConcU.gzc_rclient_monoU (LB ++ LBL) (LB ++ NL ++ LBL) (bv_unsigned spk) (bv_unsigned spk) a C1
               (Z.le_refl _)).
      intros (k & Hk & Hka). exists k. split; [|exact Hka].
      apply in_app_or in Hk. apply in_or_app. destruct Hk as [Hk|Hk]; [left; exact Hk|].
      right. apply in_or_app. right. exact Hk. }
    { apply (rr_keep LBL (NL ++ LBL) b0 had RR). intros k Hk H1 H2.
      exists k. split; [apply in_or_app; right; apply in_or_app; right; exact Hk| split; assumption]. }
  Qed.

   
  Lemma out_not_strm : forall g bo oo, List.NoDup (gz_blks g) -> gz_out g = Some (bo, oo) ->
    ~ In bo (gz_strm_blks (gz_strm g)).
  Proof using.
    intros g bo oo ND Eo Hb. unfold gz_blks in ND. rewrite Eo in ND.
    apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND as (NI & _). apply NI. apply in_or_app. right. exact Hb.
  Qed.

   
  Lemma infl_out_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (NL : list block) (out : list Z) (junk' : list byte),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      spk tp LB LBL (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    rw_cells PS m' (b0 + Z.of_nat (length acc))
      [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat ((had - Z.of_nat (length acc)) - ZIface.zlength out)) junk'] ->
    ZIface.zlength out <= had - Z.of_nat (length acc) ->
    exists junk2 : list byte, rw_cells PS m' b0 [CB (length (acc ++ out)) (zbytes (acc ++ out));
                                              CB (Z.to_nat (had - Z.of_nat (length (acc ++ out)))) junk2].
  Proof using HPOUT_w PRE0.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' NL out junk' INV HS CP1 ON LO.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & _ & _ & _ & _).
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    pose proof CP1 as CP1'. destruct CP1' as [DP1 _]. destruct DP1 as (_ & _ & _ & _ & _ & RP1 & _).
    destruct OUT as (junk & OBy).
    change [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]
      with ([CB (length acc) (zbytes acc)] ++ [CB (Z.to_nat (had - Z.of_nat (length acc))) junk]) in OBy.
    apply GzDcVU.rw_cells_split_g in OBy as (OB1 & _).
    assert (OB1' : rw_cells PS m' b0 [CB (length acc) (zbytes acc)]).
    { apply (cells_kept (LB ++ LBL) _ m m' b0 _ RP1 OB1). intros a Ha. cbn [cells_size csize] in Ha.
      assert (Ha' : b0 <= a < b0 + had) by lia.
      destruct (CL a Ha') as (C1 & C2). split; [exact C1|]. intros [Hx|Hs]; [|exact (C2 Hs)].
      destruct (xi_parts _ _ _ _ _ a Hx) as [H|[(b' & k' & Hb' & Lk & Ra)|[H|H]]].
      - apply (OAP a Ha'). cbv [fp_strm] in H. change (Z.of_N _) with 112 in H. lia.
      - assert (Hb'' : In b' (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb').
        destruct (strm_blk_ok g b' NDg Hb'') as (Hb3 & Ns).
        destruct (OB a Ha' b' k' Hb3 Ns Lk Ra) as (oo & Eo). exact (out_not_strm g b' oo NDg Eo Hb'').
      - lia.
      - unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQWU.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia]. }
    exists junk'.
    assert (J : rw_cells PS m' b0 ([CB (length acc) (zbytes acc)] ++
                  [CB (length out) (Stdio.to_bytes out);
                   CB (Z.to_nat ((had - Z.of_nat (length acc)) - ZIface.zlength out)) junk'])).
    { apply GzDcVU.rw_cells_app_g; [exact OB1'|].
      match goal with |- rw_cells _ _ ?A _ => replace A with (b0 + Z.of_nat (length acc)) by (cbn; lia) end.
      exact ON. }
    apply (rw_cells_bytes_swap m' b0 _ _ J).
    - pose proof J as J'. unfold Step.rw_cells, Cells.cells_at in J'. destruct J' as [[W1 _] _].
      cbn [cells_wf cell_wf app] in W1 |- *. destruct W1 as (W1 & W2 & W3 & _).
      split; [unfold zbytes; rewrite map_length; reflexivity|]. split; [|exact I].
      rewrite W3. unfold ZIface.zlength. rewrite app_length. f_equal. lia.
    - cbn [cells_bytes cbytes app]. unfold zbytes, Stdio.to_bytes. rewrite map_app, !app_nil_r, <- app_assoc.
      reflexivity.
    - cbn [cells_size csize app]. unfold ZIface.zlength. rewrite app_length. lia.
  Qed.

   
  Lemma owned_kept : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) b' k',
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    In b' (gz_blks g) -> b' <> gz_self g -> ~ In b' (gz_strm_blks (gz_strm g)) ->
    (forall oo, gz_out g <> Some (b', oo)) -> Lof d LBL b' = Some k' ->
    forall a, blk_addr k' <= a < blk_addr k' + blk_size k' ->
      RCLP (LB ++ LBL) (bv_unsigned spk) a
      /\ ~ (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
              (had - Z.of_nat (length acc)) a
            \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a).
  Proof using PRE0.
    intros had acc g m st d LBL fc z ist HA b' k' INV HS Hb Ns Nst No Lk a Ra.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & _ & _ & _ & _).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct pre0_facts as (_ & _ & Etp & _).
    pose proof HEAP as (_ & _ & INJ).
    destruct REP as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & AP).
    assert (Hk : In k' (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk)).
    assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by (exists k'; split; [exact Hk| exact Ra]).
    assert (Ho : In b' (gz_owned g)).
    { pose proof Hb as Hb0. change (gz_blks g) with (gz_self g :: gz_owned g) in Hb0.
      destruct Hb0 as [E|Hb0]; [exfalso; exact (Ns (eq_sym E))| exact Hb0]. }
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr; right; right; exact IB|].
    intros [Hx|Hs].
    - destruct (xi_parts _ _ _ _ _ a Hx) as [H|[(b2 & k2 & Hb2 & L2 & Ra2)|[H|H]]].
      + cbv [fp_strm] in H. change (Z.of_N _) with 112 in H.
        destruct (AP b' k' Ho Lk); lia.
      + assert (Hb2' : In b2 (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb2).
        destruct (strm_blk_ok g b2 NDg Hb2') as (Hb3 & _).
        assert (NE : blk_id k2 <> blk_id k').
        { intros Eid. pose proof (INJ b2 b' k2 k' Hb3 Hb L2 Lk Eid) as E. subst b2. exact (Nst Hb2'). }
        destruct (GzCallConcU.gzc_rheap_disjU st (LB ++ LBL) m k2 k' RH
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ L2))) Hk NE); lia.
      + destruct (OB a ltac:(lia) b' k' Hb Ns Lk Ra) as (oo & Eo). exact (No oo Eo).
      + destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k' RH Hk) as (_ & _ & _ & _ & K5).
        unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQWU.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia].
    - rewrite Etp in Hs. exact (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a RH IB Hs).
  Qed.

   
  Lemma state_pre_kept : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    forall a, p <= a < p + 136 ->
      RCLP (LB ++ LBL) (bv_unsigned spk) a
      /\ ~ (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
              (had - Z.of_nat (length acc)) a
            \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a).
  Proof using PRE0.
    intros had acc g m st d LBL fc z ist HA INV HS a Ha.
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & _ & _ & _ & _).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct pre0_facts as (_ & _ & Etp & _).
    destruct REP as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & AP).
    assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by exact (in_blks_app_l LB LBL a (SB a ltac:(lia))).
    split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr; right; right; exact IB|].
    intros [Hx|Hs].
    - destruct (xi_parts _ _ _ _ _ a Hx) as [H|[(b2 & k2 & Hb2 & L2 & Ra2)|[H|H]]].
      + cbv [fp_strm] in H. change (Z.of_N _) with 112 in H. lia.
      + assert (Hb2' : In b2 (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb2).
        destruct (strm_blk_ok g b2 NDg Hb2') as (Hb3 & Ns2).
        assert (Ho : In b2 (gz_owned g)).
        { pose proof Hb3 as Hb0. change (gz_blks g) with (gz_self g :: gz_owned g) in Hb0.
          destruct Hb0 as [E|Hb0]; [exfalso; exact (Ns2 (eq_sym E))| exact Hb0]. }
        destruct (AP b2 k2 Ho L2); lia.
      + apply (OAP a ltac:(lia)). lia.
      + destruct IB as (k & Hk & Rk).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k RH Hk) as (_ & _ & _ & _ & K5).
        unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQWU.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia].
    - rewrite Etp in Hs. exact (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a RH IB Hs).
  Qed.

   
  Lemma infl_rep_c : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state) (HA : Z -> option Z) (d1 : DS) (st1 : PState)
      (m' : mem) (fc' : bv 32) (nb : list (N * (bptr * Z))) (NL : list block) ri (bi : N) (ii : list Z) (q : Z)
      (kin : block),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g ->
    gz_in g = Some (bi, ii) -> gz_next_in g = GpBuf q -> Lof d LBL bi = Some kin ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      spk tp LB LBL (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)))
      lo m st1 d1 m' (NL ++ LBL) fc' B ->
    DState.d_blocks d1 = nb ++ DState.d_blocks d ->
    (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
    List.NoDup (map fst nb) -> LibBlkMap.lbl_rel nb NL ->
    GzDcRU.infl_PU HA (p + 136) (blk_addr kin + q) (GzReadM.gz_in_bytes g) (b0 + Z.of_nat (length acc))
      (had - Z.of_nat (length acc)) ist (fst (fst ri)) (snd (fst ri)) (snd ri) m'
      (LibBlkMap.bmap (DState.d_blocks d1) (NL ++ LBL)) nb [] ->
    GzReadRunPf.dinv (GzDcL0.dg2c g ri) ->
    0 <= ZIface.zr_consumed (snd (fst ri)) ->
    (exists j1 j2 j3 : list byte, rw_cells PS m' (p + 148) [CB 4 j1] /\ rw_cells PS m' (p + 172) [CB 4 j2]
       /\ rw_cells PS m' (p + 228) [CB 4 j3]) ->
    repc m' (Lof d1 (NL ++ LBL)) (GzDcL0.dg2c g ri) (b0 + Z.of_nat (length (GzDcL0.dacc acc ri)))
      (had - Z.of_nat (length (GzDcL0.dacc acc ri))).
  Proof using HPOUT_w PRE0.
    intros had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri bi ii q kin INV HS HAI Ei Eq Lkin CP1 EB FRS NDnb LRnb
      IP DINV KPOS (j1 & j2 & j3 & PA1 & PA2 & PA3).
    destruct (HX_tab_c had acc g m st d LBL fc INV) as (NDg & INCg & NDd & LTd & A0d).
    pose proof (inv_heap m st d LBL fc g had acc INV) as RH.
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & BK0 & LK0 & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct OF as (OF1 & OF2 & OF3 & OF4 & OF5 & OF6 & OF7 & OF8).
    pose proof OF3 as OF3p. apply HPOUT_w in OF3.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof CP1 as CP1'. destruct CP1' as [DP1 [_ [ND1 _]]].
    destruct DP1 as (_ & _ & _ & RHn & LR1 & RP1 & _ & _ & _ & LV1).
    pose proof (GzBmapLawsInstP.rheap_nodup_U st1 (LB ++ NL ++ LBL) m' RHn) as NDA'.
    assert (NDNL : List.NoDup (map blk_id (NL ++ LBL)))
      by (pose proof NDA' as N'; rewrite map_app in N'; exact (NoDup_app_remove_l _ _ N')).
    assert (OLDID : forall b, In b (gz_blks g) -> ~ In b (map fst nb)).
    { intros b Hb Hin. pose proof (INCg b Hb) as Hb'. apply in_map_iff in Hb'. destruct Hb' as (x & Ex & Hx).
      rewrite Forall_forall in LTd. pose proof (LTd x Hx) as Hlt. rewrite Ex in Hlt. pose proof (FRS b Hin). lia. }
    assert (LOLD : forall b, ~ In b (map fst nb) -> Lof d1 (NL ++ LBL) b = Lof d LBL b).
    { intros b NIn. rewrite EB. exact (LibBlkMap.bmap_app_new nb NL (DState.d_blocks d) LBL b LRnb NIn). }
    destruct IP as (_ & PERM & SR & CUR & (junk' & ON) & KR & LO & _ & _).
    match type of LO with ?Lf _ <= _ =>
      change Lf with (fun l : list Z => Z.of_nat (length l)) in CUR, ON, LO; cbv beta in CUR, ON, LO end.
    pose proof RHv as RHv'. destruct RHv' as (MODE & _ & BUF & _ & _ & AIN & NIN & _).
    destruct BUF as [(Z0 & _)|(SZp & bi' & ii' & bo & oo & Ei' & Lii & Eo & Loo)]; [lia|].
    rewrite Ei in Ei'. injection Ei' as <- <-.
    destruct (NIN HAI) as (q' & Eq' & Q0 & Q1). rewrite Eq in Eq'. injection Eq' as <-.
    destruct (blks_nd_facts g NDg) as (NPS & NPST & NPO & NMSG & NIN_).
    destruct (NIN_ bi ii Ei) as (NBS & NBST & NBO).
    assert (LIN : Z.of_nat (length (GzReadM.gz_in_bytes g)) = gz_avail_in g).
    { unfold GzReadM.gz_in_bytes. rewrite Ei, Eq.
      rewrite firstn_length_le; [lia| rewrite skipn_length; lia]. }
    pose proof DINV as (RHE' & _ & _). destruct RHE' as (RH' & _).
    pose proof RH' as RH''. destruct RH'' as (_ & _ & _ & _ & _ & AIN' & _).
    change (0 <= gz_avail_in g - ZIface.zr_consumed (snd (fst ri)) <= gz_size g) in AIN'.
    pose proof (GzReadM.gz_rhinv_want g RHv) as (_ & SZB).
    pose proof REP as REP'.
    destruct REP' as (pa & ma & ia & oa & nx & sr & jk & hw & ef & rs & fn & ni & q1 & q2 & q3 & q4 & BI & Hc & L1 & L2 & L3 & L4
                      & RG & RST & BF & MD & AP).
    destruct RST as (PB & PC & MSGOK & BUFS & SOK).
    assert (Ebufs : gz_bufs g = true)
      by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    destruct (BUFS Ebufs) as (BIN & BOUT).
    rewrite Ei in BIN. unfold gz_in_live in BIN. rewrite Eq in BIN.
    rewrite (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)) in BIN. cbn [fst snd] in BIN.
    destruct BIN as (BIi & R1 & R2 & jb1 & jb2 & RC).
    destruct BIi as (kin' & Lk' & Eia & Hsz). rewrite Lkin in Lk'. injection Lk' as <-.
    assert (EOL : gz_out_live g = (0, 0)) by (unfold gz_out_live; rewrite MODE, HV; reflexivity).
    rewrite Eo, EOL in BOUT. cbn [fst snd] in BOUT.
    destruct BOUT as (BOi & _ & _ & jo1 & jo2 & ROC).
    destruct BOi as (ko & Lko & Eoa & Hosz).
    assert (Eni' : gz_next_in (GzDcL0.dg2c g ri) = GpBuf (q + ZIface.zr_consumed (snd (fst ri))))
      by (unfold GzDcL0.dg2c; cbn; rewrite Eq; reflexivity).
     
    assert (PA1' : rw_cells PS m' (p + 136 + 12) [CB 4 j1]) by (replace (p + 136 + 12) with (p + 148) by lia; exact PA1).
    assert (PA2' : rw_cells PS m' (p + 136 + 36) [CB 4 j2]) by (replace (p + 136 + 36) with (p + 172) by lia; exact PA2).
    assert (PA3' : rw_cells PS m' (p + 136 + 92) [CB 4 j3]) by (replace (p + 136 + 92) with (p + 228) by lia; exact PA3).
    destruct (zs_cells_after m' _ HA (p + 136) _ _ _ _ _ _ j1 j2 j3 SR CUR PA1' PA2' PA3') as (zr1 & zr2 & Lz1 & Lz2 & ZC).
    rewrite LIN in ZC.
    replace (b0 + Z.of_nat (length acc) + Z.of_nat (length (ZIface.zr_output (snd (fst ri)))))
      with (b0 + Z.of_nat (length (GzDcL0.dacc acc ri))) in ZC
      by (unfold GzDcL0.dacc; rewrite app_length; lia).
    replace (had - Z.of_nat (length acc) - Z.of_nat (length (ZIface.zr_output (snd (fst ri)))))
      with (had - Z.of_nat (length (GzDcL0.dacc acc ri))) in ZC
      by (unfold GzDcL0.dacc; rewrite app_length; lia).
    exists pa, ma, ia, oa, nx, sr, jk, hw, ef, rs, fn, (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri))),
      q1, q2, zr1, zr2.
    split.
    { destruct BI as (ks & Lks & Eks & Hks). exists ks.
      change (gz_self (GzDcL0.dg2c g ri)) with (gz_self g).
      rewrite (LOLD (gz_self g) (OLDID (gz_self g) ltac:(unfold gz_blks; left; reflexivity))).
      split; [exact Lks| split; assumption]. }
    split.
    { rewrite <- (firstn_skipn 26 (gz_cells (GzDcL0.dg2c g ri) pa ma ia oa nx sr jk hw ef rs fn
                     (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri)))
                     (b0 + Z.of_nat (length (GzDcL0.dacc acc ri))) (had - Z.of_nat (length (GzDcL0.dacc acc ri)))
                     q1 q2 zr1 zr2)).
      apply GzDcVU.rw_cells_app_g.
      - change (firstn 26 (gz_cells (GzDcL0.dg2c g ri) pa ma ia oa nx sr jk hw ef rs fn
                             (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri)))
                             (b0 + Z.of_nat (length (GzDcL0.dacc acc ri))) (had - Z.of_nat (length (GzDcL0.dacc acc ri)))
                             q1 q2 zr1 zr2))
          with (firstn 26 (gz_cells g pa ma ia oa nx sr jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                             (had - Z.of_nat (length acc)) q1 q2 q3 q4)).
        rewrite <- (firstn_skipn 26 (gz_cells g pa ma ia oa nx sr jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                                      (had - Z.of_nat (length acc)) q1 q2 q3 q4)) in Hc.
        apply GzDcVU.rw_cells_split_g in Hc as (HF & _).
        apply (cells_kept (LB ++ LBL) _ m m' p _ RP1 HF).
        intros a Ha. rewrite gz_cells_lo26_size in Ha.
        exact (state_pre_kept had acc g m st d LBL fc z ist HA INV HS a ltac:(lia)).
      - rewrite gz_cells_lo26_size. change (Z.of_nat 136) with 136.
        cbn [skipn gz_cells].
        destruct (gz_avail_in (GzDcL0.dg2c g ri) =? 0); [exact ZC|].
        rewrite Eni'. cbn [gz_ptr_val].
        replace (ia + (q + ZIface.zr_consumed (snd (fst ri)))) with (blk_addr kin + q + ZIface.zr_consumed (snd (fst ri)))
          by lia.
        exact ZC. }
    split; [exact L1|]. split; [exact L2|]. split; [exact Lz1|]. split; [exact Lz2|].
    split.
    { destruct RG as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16 & G17 & G18 & G19
                      & G20 & G21 & G22 & G23).
      refine (conj G1 (conj G2 (conj G3 (conj G4 (conj G5 (conj G6 (conj G7 (conj G8 (conj G9 (conj G10 (conj G11 (conj G12
                (conj G13 (conj G14 (conj G15 (conj G16 (conj G17 (conj G18 (conj G19 (conj _ (conj G21 (conj G22 G23)))))))))))))))))))))).
      unfold gz_u32. change (gz_avail_in (GzDcL0.dg2c g ri)) with (gz_avail_in g - ZIface.zr_consumed (snd (fst ri))).
      lia. }
    split.
    { split.
      { change (gz_path_blk (GzDcL0.dg2c g ri)) with (gz_path_blk g). change (gz_path (GzDcL0.dg2c g ri)) with (gz_path g).
        destruct PB as (kp & Lkp & Epa & Hpsz). exists kp.
        rewrite (LOLD _ (OLDID _ ltac:(unfold gz_blks; right; left; reflexivity))).
        split; [exact Lkp| split; assumption]. }
      split.
      { destruct PB as (kp & Lkp & Epa & Hpsz).
        apply (cells_kept (LB ++ LBL) _ m m' pa _ RP1 PC). intros a Ha. cbn [cells_size csize] in Ha.
        exact (owned_kept had acc g m st d LBL fc z ist HA (gz_path_blk g) kp INV HS
                 ltac:(unfold gz_blks; right; left; reflexivity) NPS NPST (fun oo E => NPO _ _ E eq_refl) Lkp a
                 ltac:(lia)). }
      split.
      { unfold msg_ok in MSGOK |- *.
        change (gz_msg (GzDcL0.dg2c g ri)) with (gz_msg g). change (gz_err (GzDcL0.dg2c g ri)) with (gz_err g).
        revert MSGOK. destruct (gz_msg g) as [|bm sm] eqn:Em; intros MSGOK; [exact MSGOK|].
        destruct MSGOK as (NE & (km & Lkm & Ema & Hmsz) & CM).
        destruct (NMSG bm sm ltac:(first [exact Em | reflexivity])) as (NMS & NMST & NMO).
        assert (Hbm : In bm (gz_blks g))
          by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_msg g bm sm Em)).
        split; [exact NE|]. split.
        - exists km. rewrite (LOLD bm (OLDID bm Hbm)). split; [exact Lkm| split; assumption].
        - apply (cells_kept (LB ++ LBL) _ m m' ma _ RP1 CM). intros a Ha. cbn [cells_size csize] in Ha.
          exact (owned_kept had acc g m st d LBL fc z ist HA bm km INV HS Hbm NMS NMST (fun oo E => NMO _ _ E eq_refl) Lkm a
                   ltac:(lia)). }
      split.
      { intros _. split.
        - change (gz_in (GzDcL0.dg2c g ri)) with (gz_in g). rewrite Ei.
          unfold gz_in_live. rewrite Eni'.
          change (gz_avail_in (GzDcL0.dg2c g ri)) with (gz_avail_in g - ZIface.zr_consumed (snd (fst ri))).
          assert (RC' : rw_cells PS m' ia [CB (Z.to_nat q) jb1;
                          CB (Z.to_nat (q + gz_avail_in g - q)) (zbytes (gz_slice ii q (q + gz_avail_in g)));
                          CB (length ii - Z.to_nat (q + gz_avail_in g)) jb2]).
          { apply (cells_kept (LB ++ LBL) _ m m' ia _ RP1 RC). intros a Ha. cbn [cells_size csize] in Ha.
            exact (owned_kept had acc g m st d LBL fc z ist HA bi kin INV HS (in_in_blks g bi ii Ei) NBS NBST
                     (fun oo E => NBO _ _ E eq_refl) Lkin a ltac:(lia)). }
          assert (BI2 : blk_is (Lof d1 (NL ++ LBL)) bi ia (Z.of_nat (length ii))).
          { exists kin. rewrite (LOLD bi (OLDID bi (in_in_blks g bi ii Ei))). split; [exact Lkin| split; assumption]. }
          destruct (gz_avail_in g - ZIface.zr_consumed (snd (fst ri)) =? 0) eqn:EA; cbn [fst snd].
          + destruct (inbuf_empty m' ia ii q (gz_avail_in g) jb1 jb2 Q0 ltac:(lia) ltac:(lia) RC') as (j1' & j2' & RC2).
            split; [exact BI2|]. split; [lia|]. split; [lia|]. exists j1', j2'. exact RC2.
          + apply Z.eqb_neq in EA.
            destruct (inbuf_reslice m' ia ii q (gz_avail_in g) (ZIface.zr_consumed (snd (fst ri))) jb1 jb2 Q0
                        ltac:(lia) ltac:(lia) RC') as (j1' & j2' & RC2).
            split; [exact BI2|]. split; [lia|]. split; [lia|]. exists j1', j2'. exact RC2.
        - change (gz_out (GzDcL0.dg2c g ri)) with (gz_out g). rewrite Eo.
          assert (EOL' : gz_out_live (GzDcL0.dg2c g ri) = (0, 0)).
          { unfold gz_out_live. change (gz_mode (GzDcL0.dg2c g ri)) with (gz_mode g).
            change (gz_have (GzDcL0.dg2c g ri)) with (gz_have g). rewrite MODE, HV. reflexivity. }
          rewrite EOL'. cbn [fst snd].
          assert (Hbo : In bo (gz_blks g)) by exact (out_in_blks g bo oo Eo).
          split.
          { exists ko. rewrite (LOLD bo (OLDID bo Hbo)). split; [exact Lko| split; assumption]. }
          split; [lia|]. split; [lia|].
          pose proof HEAP as (_ & _ & INJ).
          pose proof (out_not_strm g bo oo NDg Eo) as NOS.
          assert (NBOS : bo <> gz_self g).
          { intros E. pose proof NDg as N'. unfold gz_blks in N'. rewrite Ei, Eo in N'. cbn [app] in N'.
            apply NoDup_cons_iff in N' as (NI & _). apply NI. rewrite <- E. right. right. left. reflexivity. }
          assert (Hko : In ko (LB ++ LBL)) by (apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lko)).
          assert (Ho : In bo (gz_owned g)).
          { pose proof Hbo as H'. change (gz_blks g) with (gz_self g :: gz_owned g) in H'.
            destruct H' as [E'|H']; [exfalso; exact (NBOS (eq_sym E'))| exact H']. }
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m ko RH Hko) as (K1 & _ & _ & K4 & K5).
          assert (KXg : forall x, oa <= x < oa + Z.of_nat (length oo) ->
                    ~ (b0 + Z.of_nat (length acc) <= x < b0 + Z.of_nat (length acc) + (had - Z.of_nat (length acc))) ->
                    RCLP (LB ++ LBL) (bv_unsigned spk) x
                    /\ ~ (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist (b0 + Z.of_nat (length acc))
                            (had - Z.of_nat (length acc)) x
                          \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp x)).
          { intros x Hx Nx.
            assert (IBx : GzCallP.gz_in_blks (LB ++ LBL) x) by (exists ko; split; [exact Hko| lia]).
            split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr; right; right; exact IBx|].
            intros [Hxi|Hs].
            - destruct (xi_parts _ _ _ _ _ x Hxi) as [H|[(b2 & k2 & Hb2 & Lk2 & Ra2)|[H|H]]].
              + cbv [fp_strm] in H. change (Z.of_N _) with 112 in H. destruct (AP bo ko Ho Lko); lia.
              + assert (Hb2' : In b2 (gz_strm_blks (gz_strm g))) by (rewrite HS; exact Hb2).
                destruct (strm_blk_ok g b2 NDg Hb2') as (Hb3 & _).
                assert (NE : blk_id k2 <> blk_id ko).
                { intros Eid. pose proof (INJ b2 bo k2 ko Hb3 Hbo Lk2 Lko Eid) as E. subst b2. exact (NOS Hb2'). }
                destruct (GzCallConcU.gzc_rheap_disjU st (LB ++ LBL) m k2 ko RH
                            (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk2))) Hko NE); lia.
              + exact (Nx H).
              + unfold ZcHookU.zc_X, DUSImg.PAEF_BLOCK in H. try (unfold ZiStmtZcEQWU.zi_out_rw_ok in OF3).
          first [solve [destruct OF3 as [OF3|(RW1 & RW2 & RW3 & RW4 & RW5 & RW6)]; [lia| clear RW4 RW5 RW6; lia]] | lia].
            - destruct pre0_facts as (_ & _ & Etp & _). rewrite Etp in Hs.
              exact (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m x RH IBx Hs). }
          assert (PBY : forall x, oa <= x < oa + Z.of_nat (length oo) ->
                          (exists b, Mem.mrd PS m' (Mem.wa x) = Some b) /\ wview PS m' (Mem.wa x) <> None).
          { intros x Hx.
            destruct (Z_lt_le_dec x (b0 + Z.of_nat (length acc))) as [Lx|Lx];
              [|destruct (Z_lt_le_dec x (b0 + Z.of_nat (length acc) + (had - Z.of_nat (length acc)))) as [Ux|Ux]].
            2:{ split; [apply (rw_cells_readable m' _ _ x ON)| apply (rw_cells_writable m' _ _ x ON)];
                cbn [cells_size csize]; lia. }
            all: destruct (KXg x Hx ltac:(lia)) as (C1 & C2).
            all: destruct (RP1 x ltac:(lia) C1 C2) as (Ex & Wx).
            all: match type of ROC with rw_cells _ _ _ ?cs =>
                   assert (Hxo : oa <= x < oa + Z.of_nat (cells_size cs))
                     by (cbn [cells_size csize]; first [solve [clear - Hx; lia] | lia]) end.
            all: split; [destruct (rw_cells_readable m oa _ x ROC Hxo) as (bx & Bx);
                         exists bx; unfold Mem.mrd in Bx |- *; rewrite Ex; exact Bx
                        | exact (Wx (rw_cells_writable m oa _ x ROC Hxo))]. }
          destruct (cells_from_rw m' oa (length oo) ltac:(lia) ltac:(lia) PBY) as (bs & RB).
          exists (@nil byte). exists bs. apply (rw_cells_bytes_swap m' oa _ _ RB).
          + pose proof RB as RB'. unfold Step.rw_cells, Cells.cells_at in RB'. destruct RB' as [[Wb _] _].
            cbn [cells_wf cell_wf] in Wb |- *. destruct Wb as (Wb & _).
            split; [reflexivity|]. split; [reflexivity|]. split; [rewrite Wb; lia| exact I].
          + cbn [cells_bytes cbytes]. reflexivity.
          + cbn [cells_size csize]. lia. }
      { unfold gz_strm_ok. change (gz_strm (GzDcL0.dg2c g ri)) with (GzInf (ZIface.zr_strm (snd (fst ri))) (fst (fst ri))).
        exists HA. exact SR. } }
    split; [exact BF|]. split; [exact MD|].
    intros b k Hb Lk.
    assert (ND' : List.NoDup (gz_blks (GzDcL0.dg2c g ri))).
    { apply (blks_dg2c_nodup g ri z ist (map fst nb) HS PERM NDnb NDg). intros b2 Hb2 Hb2'. exact (OLDID b2 Hb2' Hb2). }
    assert (Hb' : In b (gz_blks (GzDcL0.dg2c g ri)))
      by (change (gz_blks (GzDcL0.dg2c g ri)) with (gz_self g :: gz_owned (GzDcL0.dg2c g ri)); right; exact Hb).
    assert (Nbs : b <> gz_self g).
    { intros E. change (gz_blks (GzDcL0.dg2c g ri)) with (gz_self g :: gz_owned (GzDcL0.dg2c g ri)) in ND'.
      apply NoDup_cons_iff in ND' as (NI & _). apply NI. rewrite <- E. exact Hb. }
    destruct BI as (ks & Lks & Eks & Hks).
    destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|NIn].
    - destruct (bmap_app_front nb NL (DState.d_blocks d) LBL b LRnb Hin) as (k' & Ek & Hk').
      rewrite EB in Lk. rewrite Ek in Lk. injection Lk as <-.
      assert (Hks' : In ks LBL) by exact (LibBlkMap.bmap_In _ _ _ _ Lks).
      assert (NE : blk_id k' <> blk_id ks)
        by exact (GzFpResultInstP.nodup_map_app_neq blk_id NL LBL k' ks NDNL Hk' Hks').
      destruct (GzCallConcU.gzc_rheap_disjU st1 (LB ++ NL ++ LBL) m' k' ks RHn
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hk'))))
                  (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hks')))) NE); lia.
    - destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM Hb') as [Hb2|Hb2]; [contradiction|].
      rewrite (LOLD b NIn) in Lk.
      assert (Ho : In b (gz_owned g)).
      { pose proof Hb2 as H'. change (gz_blks g) with (gz_self g :: gz_owned g) in H'.
        destruct H' as [E'|H']; [exfalso; exact (Nbs (eq_sym E'))| exact H']. }
      exact (AP b k Ho Lk).
  Qed.

  

  Lemma blk_rw4 : forall s (LBx : list block) (m : mem) A,
    RHEAPP s LBx m -> (forall a, A <= a < A + 4 -> GzCallP.gz_in_blks LBx a) ->
    exists j, rw_cells PS m A [CB 4 j].
  Proof using.
    intros s LBx m A RHx IB.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    destruct (IB A ltac:(lia)) as (k & Hk & Hka).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof s LBx m k RHx Hk) as (K1 & _ & _ & K4 & _).
    destruct (IB (A + 3) ltac:(lia)) as (k3 & Hk3 & Hka3).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof s LBx m k3 RHx Hk3) as (_ & _ & _ & K4' & _).
    apply (cells_from_rw m A 4); [lia| cbn; lia|].
    intros x Hx. destruct (IB x ltac:(cbn in Hx; lia)) as (kx & Hkx & Hkxa).
    destruct (ZiCopyViewU.rheap_block_bytes s LBx m kx x 1 RHx Hkx ltac:(lia) ltac:(lia) ltac:(lia))
      as (WA & bs & Lbs & BA).
    change (Z.to_nat 1) with 1%nat in Lbs.
    assert (RC : rw_cells PS m x [CB (length bs) bs]).
    { apply ZiCopyViewU.cb_of_bytes; [exact BA| rewrite Lbs; exact WA]. }
    rewrite Lbs in RC.
    split; [apply (rw_cells_readable m x _ x RC)| apply (rw_cells_writable m x _ x RC)]; cbn [cells_size csize]; lia.
  Qed.

   
  Lemma HX_infl_c : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g -> Z.of_nat (length acc) < had ->
    DState.d_alloc_n d + ZiStmt2DU.ZI2_TICKS < 2^31 ->
    exists (HA : Z -> option Z) (inp outp : Z),
      ZCPREU ZiStmtDU.ZI_STACK_U ZiStmt2DU.ZI2_TICKS m st d LB LBL (wz GzDecompWalkU.GD_88) spk tp fc lo B
      /\ implM PS (ZHooksS.zliftZC raw_malloc raw_free (ZiStmtHkU.hi_req ZiStmtHkU.HI_ZC) ZHooksD.G0
                     (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist
                                  (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z)
                                  ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) st
           (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
              ZiStmtZcEQU.zi_hook_postEU
                (GzDcRU.infl_XU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist outp (had - Z.of_nat (length acc))
                   ist' zr hd') d st LB LBL m
                (wz GzDecompWalkU.GD_88) spk gp tp (wz p) (wz ret) (wz (p + 136)) (wz had) (wz (-1))
                (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 lo B (ZIface.zr_rc zr) d' st'
                (GzDcRU.infl_PU HA (p + 136) inp (GzReadM.gz_in_bytes g) outp (had - Z.of_nat (length acc)) ist ist' zr hd')
                ms')
           (MS (mkR (wz GzDecompWalkU.GD_88) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136))
                    (wz ZIface.Z_NO_FLUSH) a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4))
                    (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6)
               F (wz ZiStmt2DU.U_INFLATE) fc None m (seg_rom PS))
      /\ (forall i zr h x, TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= x < TrampSysStmt.SYS_END AddrUS.d_fabsent ->
            ~ GzDcRU.infl_XU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA (p + 136) ist outp (had - Z.of_nat (length acc))
                i zr h x)
      /\ (forall ri d1 st1 m' fc' nb NL,
            GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
              GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
              spk tp LB LBL (XIU (LibBlkMap.bmap (DState.d_blocks d) LBL) HA ist outp (had - Z.of_nat (length acc)))
              lo m st1 d1 m' (NL ++ LBL) fc' B ->
            GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d1 LBL (NL ++ LBL) ->
            DState.d_blocks d1 = nb ++ DState.d_blocks d ->
            DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
            DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
            DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + ZiStmt2DU.ZI2_TICKS ->
            (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d1) ->
            List.NoDup (map fst nb) -> LibBlkMap.lbl_rel nb NL ->
            GzReadRunPf.dinv (GzDcL0.dg2c g ri) ->
            GzDcRU.infl_PU HA (p + 136) inp (GzReadM.gz_in_bytes g) outp (had - Z.of_nat (length acc)) ist
              (fst (fst ri)) (snd (fst ri)) (snd ri) m' (LibBlkMap.bmap (DState.d_blocks d1) (NL ++ LBL)) nb [] ->
            0 <= ZIface.zr_consumed (snd (fst ri)) ->
            INVC m' st1 d1 (NL ++ LBL) fc' (GzDcL0.dg2c g ri) had (GzDcL0.dacc acc ri)).
  Proof using HDI HDz HG0 HHDR_IMG HPOUT_sub HPOUT_w HRELRO HWdec INFQ PRE0 PRE1.
    intros had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HAI HLT TK.
    destruct (infl_call_c had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HAI HLT TK)
      as (bi & ii & q & kin & Ei & Eq & Lkin & Q0 & HA & PRE & RUN & TAB).
    exists HA, (blk_addr kin + q), (b0 + Z.of_nat (length acc)).
    split; [exact PRE|]. split; [exact RUN|]. split; [exact TAB|].
    intros ri d1 st1 m' fc' nb NL CP1 LK1 EB Esc Ecf Esys AM FRS NDnb LRnb DINV IP KPOS.
    destruct AM as (AMa & _).
    pose proof INV as INV0.
    destruct INV0 as (P1 & CP & BK & LK & FP & FR & SB & AN & REP & HEAP & OUT & OAP & LA & B0 & B0H & RHv & JR & WQ & UI
                      & MO & RW & SW & CL & MA & SZ & HW & OB & OF & HV & RR & MK).
    destruct (infl_ctl_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL INV HS CP1 LK1 EB Esc Ecf AMa FRS)
      as (P1' & CP' & BK' & LK' & FR' & SB' & AN').
    pose proof IP as IP'. destruct IP' as (_ & PERM & _ & _ & (junk' & ON) & _ & LO & _ & _).
    match type of LO with ?Lf _ <= _ =>
      change Lf with (fun l : list Z => Z.of_nat (length l)) in ON, LO; cbv beta in ON, LO end.
    destruct (infl_hnd_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri INV HS CP1 EB FRS NDnb LRnb PERM)
      as (FP' & HEAP' & MA' & OB' & CL' & RR').
    destruct (infl_out_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' NL (ZIface.zr_output (snd (fst ri))) junk'
                INV HS CP1 ON LO) as (junk2 & OUT').
     
    assert (PADS : exists j1 j2 j3 : list byte, rw_cells PS m' (p + 148) [CB 4 j1] /\ rw_cells PS m' (p + 172) [CB 4 j2]
                     /\ rw_cells PS m' (p + 228) [CB 4 j3]).
    { pose proof CP1 as CP1'. destruct CP1' as [DP1 _]. destruct DP1 as (_ & _ & _ & RHn & _).
      assert (IBS : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ NL ++ LBL) a).
      { intros a Ha. destruct (SB' a Ha) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
      destruct (blk_rw4 st1 _ m' (p + 148) RHn (fun a Ha => IBS a ltac:(lia))) as (j1 & R1).
      destruct (blk_rw4 st1 _ m' (p + 172) RHn (fun a Ha => IBS a ltac:(lia))) as (j2 & R2).
      destruct (blk_rw4 st1 _ m' (p + 228) RHn (fun a Ha => IBS a ltac:(lia))) as (j3 & R3).
      exists j1, j2, j3. split; [exact R1| split; [exact R2| exact R3]]. }
    pose proof (infl_rep_c had acc g m st d LBL fc z ist HA d1 st1 m' fc' nb NL ri bi ii q kin INV HS HAI Ei Eq Lkin CP1 EB
                  FRS NDnb LRnb IP DINV KPOS PADS) as REP'.
     
    assert (MK' : forall b, In b (gz_blks g0) -> In b (gz_blks (GzDcL0.dg2c g ri)) ->
                    Lof d1 (NL ++ LBL) b = Lof d0 LBL0 b).
    { intros b H0 H1. pose proof (HG0 b H0) as Hlt.
      destruct (blks_dg2c_cases g ri z ist (map fst nb) b HS PERM H1) as [Hn|Hg].
      - exfalso. pose proof (FRS b Hn). lia.
      - assert (NIn : ~ In b (map fst nb)) by (intros Hn; pose proof (FRS b Hn); lia).
        rewrite EB. rewrite <- (MK b H0 Hg). exact (LibBlkMap.bmap_app_new nb NL (DState.d_blocks d) LBL b LRnb NIn). }
    destruct DINV as ((RH2 & MO2) & SZ2 & (RW2 & WQ2 & UI2)).
    split; [exact P1'|]. split; [exact CP'|]. split; [exact BK'|]. split; [exact LK'|]. split; [exact FP'|].
    split; [exact FR'|]. split; [exact SB'|]. split; [exact AN'|]. split; [exact REP'|]. split; [exact HEAP'|].
    split; [exists junk2; exact OUT'|]. split; [exact OAP|].
    split; [unfold GzDcL0.dacc; rewrite app_length; lia|]. split; [exact B0|]. split; [exact B0H|].
    split; [exact RH2|]. split; [exact JR|]. split; [exact WQ2|]. split; [exact UI2|]. split; [exact MO2|].
    split; [exact RW2|]. split; [rewrite Esys; exact SW|]. split; [exact CL'|]. split; [exact MA'|].
    split; [exact SZ|]. split; [exact HW|]. split; [exact OB'|]. split; [exact OF|]. split; [exact HV|].
    split; [exact RR'|]. exact MK'.
  Qed.

  

  Lemma HX_inflU : forall (Q : Z -> (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop)
      (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (a : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) (tk : Z) (sy1 : SysState.sysS) (e1 : Z)
      (l1 : list ZHooksD.zev)
      (K : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header -> ZHooksS.gzhooks ZHooksS.zgS ->
           ZIface.SM ZHooksS.zgS (Z * list Z * gzst))
      (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
    INVC m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g -> Z.of_nat (length acc) < had ->
    DState.d_alloc_n d + ZiStmt2DU.ZI2_TICKS < 2^31 ->
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
      (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero
      (ZHooksS.gs0 d) = Prog.MRet (a, ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l1) ->
    (forall l, K a (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
               = Prog.MRet (a2', ZHooksS.mkGS tk2 (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 (l2 ++ l))) ->
    GzReadRunPf.dinv (GzDcL0.dg2c g a) -> 0 <= ZIface.zr_consumed (snd (fst a)) ->
    (forall (d1 : DS) (st1 : PState) (m1' : mem) (LBL1 : list block) (fc1 : bv 32)
            (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word) (F1 : bvmap 5 word),
       DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy1) e1 ->
       INVC m1' st1 d1 LBL1 fc1 (GzDcL0.dg2c g a) had (GzDcL0.dacc acc a) ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K a) d1) st1 (Q had)
         (GzDcLU.head_ms p spk gp tp s10 s11 had ret (wz GzDecompWalkU.GD_88) u0 u1 u2 (wz (GzDcL0.drc a)) ua1 ua2 ua3
            ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 fc1 m1' GzDecompWalkU.GD_88)) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                                (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z)
                                                ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                                  (fun ri => K ri hk)) d) st (Q had)
      (MS (mkR (wz GzDecompWalkU.GD_88) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136)) (wz ZIface.Z_NO_FLUSH)
               a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
               s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_inflate) fc None m (seg_rom psegsUS)).
  Proof using HDI HDz HG0 HHDR_IMG HPOUT_sub HPOUT_w HRELRO HWdec INFQ PRE0 PRE1.
    intros Q had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F a tk sy1 e1 l1 K a2' tk2 sy2 e2
      l2 INV HS HA0 HLT TKI RUN KRUN DV KZ KC.
    destruct (HX_infl_c had ret acc g m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HS HA0 HLT TKI)
      as (HA & inp & outp & PRE & HC & HSYS & HPOST).
    set (L := LibBlkMap.bmap (DState.d_blocks d) LBL) in *.
    set (cap := had - Z.of_nat (length acc)) in *.
    eapply (GzDcIU.infl_stepU ZiStmtDU.ZI_STACK_U ZiStmt2DU.ZI2_TICKS (XIU L HA ist outp cap) d st LB LBL m
              (wz GzDecompWalkU.GD_88) spk gp tp (wz p) (wz ret) (wz (p + 136)) (wz had) (wz (-1))
              (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 fc lo B
              (GzDcRU.infl_XU L HA (p + 136) ist outp cap)
              (GzDcRU.infl_PU HA (p + 136) inp (GzReadM.gz_in_bytes g) outp cap ist)
              ist (GzReadM.gz_in_bytes g) cap z _ K (Q had) _ a tk sy1 e1 l1 a2' tk2 sy2 e2 l2 PRE).
    - intros i zr h x Hx. exists i, zr, h. exact Hx.
    - exact HSYS.
    - intros i zr h m' L' nb fr (E & _). exact E.
    - exact HC.
    - exact RUN.
    - exact KRUN.
    - intros d1 st1 ms1 HG Ean Esc Ecf Edt _.
      destruct a as [[ist' zr] hd'].
      destruct HG as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & FR' & fc' & m' & nb & NL
                      & Ems & CP & LK & EB & ES & EC & ESY & _ & EAL & EIDS & ND & LR & HP).
      pose proof (HPOST ((ist', zr), hd') d1 st1 m' fc' nb NL CP LK EB ES EC ESY EAL EIDS ND LR DV HP KZ) as INV1.
      subst ms1.
      replace (ret_pc (wz GzDecompWalkU.GD_88)) with (wz GzDecompWalkU.GD_88)
        by (symmetry; apply ret_pc_even; [unfold GzDecompWalkU.GD_88; lia | vm_compute; reflexivity]).
      exact (KC d1 st1 m' (NL ++ LBL) fc' u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 FR' Ean Esc Ecf Edt INV1).
  Qed.

End DcInflU.
