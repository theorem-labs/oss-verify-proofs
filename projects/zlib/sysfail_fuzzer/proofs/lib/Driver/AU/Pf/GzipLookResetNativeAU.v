(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookResetKitAU GzipLookResetStatementAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_irwA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateCarDef InflateCarrier InflateSync InflateCarReq InflateCarrier14 InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKeepSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_rkKitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_pureA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwPureA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA1WS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdEndA5S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za GzRepsCAU.HKA_ZC).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf GzRepsCAU.HKA_ZC).
Section IrwA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z). Hypothesis FISHZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFreeIshzSAU.AFREE_ISHZ AI.

  Theorem call : GzipLookResetStatementAU.inflateReset_stmtA_cur AI RESV.
  Proof.
    unfold GzipLookResetStatementAU.inflateReset_stmtA_cur.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv z ist s' S W h0 PRE same_width SQR SAt CQ CW PVB APT FPS.
    pose proof PRE as PRE0.
    destruct PRE as (HP & RV & HCI & LREL & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT & SP16
                     & SZ0 & TP & RA2 & FRM & FSTK & FSTKS & FIMG & FIMGS).
    set (Lm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_irwStmt.IR_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS, SZ0.

    assert (SZ144 : stk_shz0 psegsAUS m (bv_unsigned sp) (144 + AM_STK)).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in LOH.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (bv_unsigned sp - (144 + 8192)) (144 + 8192)); [| | | | | exact SZ0]; lia. }

    assert (PREP : A_irwStmt.zi_preA m lo sp ra fc (144 + AM_STK)).
    { unfold A_irwStmt.zi_preA. unfold HIGHMEM_LO in LOH.
      refine (conj MI (conj RT (conj ST (conj _ (conj _ (conj _ (conj _ (conj SP16 (conj SZ144 (conj RA2 FRM)))))))))).
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. lia.
      - lia.
      - unfold HIGHMEM_LO. lia.
      - lia. }
    assert (FPP : A_irwStmt.zi_fpA RNG m Lm pv ist sp (144 + AM_STK)).
    { unfold A_irwStmt.zi_fpA. refine (conj FIMG (conj FIMGS (conj _ FPS))).
      eapply rng_sub; [exact FSTK| |]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia. }
    destruct (GzipLookResetKitAU.rk_open_atA RNG m Lm HA pv z ist lo sp ra fc 144 s' S W h0 ltac:(lia) ltac:(reflexivity) SQR SAt
                PREP APT FPP)
      as (AS & nS & mw & GEO & FPA & WAP & INS & AS1 & AS2 & SZW & ZO & MWR & AWN & WSR & ST0 & W60).
    clear PREP FPP.
    pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
    pose proof (ZiSeqR.seqr_reqwrap _ _ SQR) as ERQ. pose proof (ZiSeqR.seqr_reqbits _ _ SQR) as ERB.
    pose proof SAt as (ZSR & GZ & SC & _ & _ & _ & _ & RG & BLK & WRb & APt & IV & SH).
    pose proof ZSR as (_ & _ & _ & ZOP & ZTI & _ & ZDT & ZAD & _ & (ni & ai & no & ao & rs & CNI & CAI & _ & _ & _)
                       & RTI & RTO & RAD & RDT & _).
    pose proof IV as (S16 & SI & SH47 & SMA & PVI & PVM & WEQ & WIV & _).
    pose proof SH as (SZP & SZS & SZWN). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SZS, SH47.
    pose proof WRb as (WS & _ & _). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS.
    pose proof RG as RG0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_rangesA in RG0.
    assert (RMD : HEAD <= is_mode s' <= SYNC) by tauto.
    clear RG0. unfold HEAD, SYNC in RMD.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiUpdU.seq_core3 ist s' SQ) as (EMD & ESB & EWB).
    assert (EWBI : is_wbits s' = is_wbits ist)
      by (destruct SQ as (E & _); unfold InflateIeq.icoreq in E; injection E; intros; first [assumption| symmetry; assumption]).
    assert (CK : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC. apply orb_false_iff.
      split; apply Z.ltb_ge; lia. }
    assert (RZA : 0 < ZA0 < 2 ^ 64) by (vm_compute; intuition congruence).
    assert (RZF : 0 < ZF0 < 2 ^ 64) by (vm_compute; intuition congruence).
    assert (ZFE : ZF0 mod 2 = 0) by (vm_compute; intuition congruence).
    assert (WD : InflateIeq.WDW ist)
      by (destruct SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WD & _); exact WD).

    assert (WRR : 0 <= is_reqwrap ist <= 7) by (pose proof (proj1 CW); lia).
    assert (WBR : 0 <= is_reqbits ist <= 15)
      by (destruct CQ as (QB & _ & Q15 & _); unfold InflateInvW.WBH in QB; lia).
    assert (WBI : 0 <= is_wbits s' <= 23) by (destruct WD as (W1 & _); rewrite EWBI; exact W1).
    set (rqw := is_reqwrap ist) in *. set (rqb := is_reqbits ist) in *.

    pose proof (ISLayout.isl_wbits _ _ _ _ _ _ _ SC) as C68. pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as C88.
    pose proof (A_pureA.isl_reqwrapP _ _ _ _ SC) as C20. pose proof (isl_reqbitsW _ _ _ _ SC) as C64.
    cbn [is_wbits is_reqwrap is_reqbits iset_head ISLayout.q_window] in C68, C88, C20, C64.
    rewrite ERQ in C20. rewrite ERB in C64.
    assert (RW0 : 0 <= W < 2 ^ 64).
    { destruct (Z.eq_dec W 0) as [->|NW]; [lia|]. destruct (WIV NW) as (WB & WL & _ & WH & WT & _).
      pose proof (Z.pow_pos_nonneg 2 (is_wbits s') ltac:(lia) ltac:(lia)). lia. }
    assert (CELLS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells m pv S (zs_total_in z) (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z) (zs_adler z)
                      (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s') (is_dmax s')
                      (is_total s') h0 (is_hold s') (is_bits s')
                      (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                      (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                      (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s')
                      (is_whave s') (is_wnext s') W).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_cells.
      refine (conj ZTI (conj _ (conj ZAD (conj SZP (conj AWN (conj ST0 (conj _ (conj _ (conj _ SZS))))))))).
      - A_irwPureA.peelR ZO Z40 (pv + 48). A_irwPureA.peelR ZO Z48 (pv + 56). A_irwPureA.peelR ZO Z56 (pv + 64).
        A_irwPureA.peelR ZO Z64 (pv + 72).
        A_irwPureA.rwc (pv + 48); [exact Z40|]. A_irwPureA.rwc (pv + 56); [exact Z48|].
        A_irwPureA.rwc (pv + 64); [exact Z56|]. A_irwPureA.rwc (pv + 72); [exact Z64|].
        A_irwPureA.rwc (pv + 80); [exact ZO|]. A_irwPureA.rwc (pv + 88); [exact ZOP| exact ZDT].
      - eapply A_isyncKitA.cell_rw_C4I; [exact C20| exact WS| lia| lia].
      - A_irwPureA.rwc (S + 68); [eapply A_isyncKitA.cell_rw_C4I; [exact C64| exact WS| lia| lia]|].
        A_irwPureA.rwc (S + 72); [eapply A_isyncKitA.cell_rw_C4I; [exact C68| exact WS| lia| lia]| exact W60].
      - eapply A_isyncKitA.cell_rw_C8I; [exact C88| exact WS| lia| lia]. }
    assert (VALS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_vals (zs_total_in z) (zs_total_out z) mw ZA0 ZF0 0 (zs_adler z) (is_mode s') rqw rqb
                     (is_wbits s') W).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irStmtS.airA_vals. repeat split; lia. }

    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (SP := bv_unsigned sp) in *. clearbody SP. subst sp tp.
    pose proof GEO as (_ & _ & SPH & G4 & PV0 & PV8z & _).
    assert (PVB47 : pv + 112 <= 2 ^ 47) by (clear - PVM; unfold amem_rng, HIGHMEM_LO, SHB in PVM; lia).

    assert (PBLK : exists bP, In (to_ablock bP) (map to_ablock (LB ++ LBL) ++ FK) /\ ab3_addr bP <= pv
                              /\ pv + 112 <= ab3_addr bP + ab3_size bP).
    { destruct PVB as (b0 & Hb0 & B1 & B2). exists b0. split; [| lia].
      apply in_or_app; left. apply in_map. exact Hb0. }
    assert (SBLK : exists bS, In (to_ablock bS) (map to_ablock (LB ++ LBL) ++ FK) /\ ab3_addr bS <= S
                              /\ S + 7176 <= ab3_addr bS + ab3_size bS).
    { pose proof (in_inv INS) as [E|INS'].
      - injection E as E1 E2. lia.
      - destruct (ivl_blkR _ _ _ _ INS') as (b & blk & _ & E & -> & E2). exists blk. split; [| lia].
        apply in_or_app; left. apply in_map. apply in_or_app; right. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bmapA_In _ _ _ _ E). }

    assert (NF : W=0 \/ is_wbits s'=rqb) by (right; rewrite EWBI; exact same_width).
      assert (KEEPW : match is_window_blk ist with Some _ => is_wbits ist = rqb | None => True end).
      { destruct (is_window_blk ist) eqn:E; [| exact I]. destruct NF as [W0|EQ].
        - exfalso. apply WEQ in W0. rewrite EWB in W0. try rewrite E in W0. discriminate W0.
        - rewrite <- EWBI. exact EQ. }
      assert (KEEPH : is_wbits ist = is_reqbits ist \/ is_window_blk ist = None).
      { destruct NF as [W0|EQ]; [right; apply WEQ in W0; rewrite EWB in W0; exact W0| left; rewrite <- EWBI; exact EQ]. }
      assert (DISJ : is_wbits s' = rqb \/ W = 0) by (destruct NF as [X|X]; [right; exact X| left; exact X]).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2U.irh_run_keep req_zc G0 ist z (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) CK KEEPH) as RUN.
      change (is_reqwrap ist) with rqw in RUN. change (is_reqbits ist) with rqb in RUN.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_reset_model ist z rqw rqb CK) in RUN.
      apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_zc G0
                      (fun hk => InflateSync.inflateResetH_m hk ist z) d _ _ RNG s _ _ RUN)).
      cbn [zg_log zg_tick rev].
      apply (A_i2wKitA.implMDA_nolog_retA RESV). cbv beta iota.
      replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
      eapply (A_irF.airA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok RNG FR fc SP lo pv S _ m (zs_total_in z)
                (zs_total_out z) mw ZA0 ZF0 0 (zs_data_type z) (zs_adler z)
                (is_mode s') (is_last s') (is_wrap s' mod 2 ^ 32) (is_havedict s') (is_flags s') (is_dmax s') (is_total s')
                h0 (is_hold s') (is_bits s')
                (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_lencode s'))
                (ISLayout.codeptr_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.DISTFIX_A S (is_distcode s'))
                (S + 1384 + 4 * is_next s') (is_sane s') (is_back s') rqw rqb (is_wbits s') (is_wsize s') (is_whave s')
                (is_wnext s') W
                ra gp (wz RATP_A) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                GEO FPA ST MI RT SZW WSR CELLS VALS DISJ).
      intros m1 b0 b1 b2 c1 c2 c3 c4 c5 c6 c7 b3 b4 b5 b6 MU WM MI1 RT1 ST1 SZ1 CELLS1.
      destruct CELLS1 as (TI1 & TOZ1 & AD1 & SZP1 & ST1' & RQ1 & WB1 & WIN1 & SZS1).
      set (Wst := [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108);
                   (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)]).
      destruct (GzipLookResetKitAU.rk_memA m m1 Lm HA pv z ist s' S W h0 AS nS lo SP 144 Wst SAt GEO ltac:(lia) ltac:(reflexivity)
                  WAP SZ144 INS AS1 AS2
                  ltac:(unfold Wst; repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil) MU SZ1)
        as (MUt & SZt & KS & KP & AW & SHW).
      unfold GzipLookResetStatementAU.irw_post_curA. cbv beta iota zeta.
      assert (FRZ : A_irwStmt.ir2_frA ist (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post ist rqw rqb) = []).
      { unfold A_irwStmt.ir2_frA. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p. destruct (is_window_blk ist); reflexivity. }
      rewrite FRZ. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA app].
      replace (sd_blocks d (d_blocks d)) with d by (destruct d; reflexivity).
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
      exists b0, b1, b2, c1, c2, c3, c4, c5, c6, c7, b3, b4, b5, b6, FR, fc, m1.
      rewrite (MState.unsigned_lit SP) by lia.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split.
      {
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
        destruct PBLK as (bP & IP & BP1 & BP2). destruct SBLK as (bS & IS & BS1 & BS2).
        unfold HIGHMEM_LO in LOH.
        constructor; [left; left; cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia|].
        constructor; [cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK;
                      apply shwin_rangeR; [reflexivity| lia| exact SP16| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LOS; lia| lia]|].
        do 4 (constructor; [apply (blk_rangeR AI _ _ bP); [exact IP| cbn [fst snd]; lia| cbn [fst snd]; lia]|]).
        do 8 (constructor; [apply (blk_rangeR AI _ _ bS); [exact IS| cbn [fst snd]; lia| cbn [fst snd]; lia]|]).
        constructor. }
      split; [reflexivity|].
      split.
      { eapply A_i2wKitA.aef_cells_munchA; [exact AEF| exact MU| exact WM|].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_rkKitAS.shStkF 144 SP ltac:(lia) ltac:(reflexivity) SP16 ltac:(unfold HIGHMEM_LO in LOH; lia)
                      ltac:(lia)) as (_ & _ & SHA & _).
        clear - SHA PVI SI LOA AL LOS. intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
        cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
      split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
      split.
      {
        unfold stk_shz0, A_irwStmt.IR_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
        unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZt, SZ0.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_rkKitAS.shStkF 144 SP ltac:(lia) ltac:(reflexivity) SP16 ltac:(unfold HIGHMEM_LO in LOH; lia)
                      ltac:(lia)) as (_ & _ & SHA & SHB2).
        assert (SZlo : shz0 psegsAUS m1 (SP - (144 + 8192)) 4096).
        { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia
                                       | eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (SP - (144 + 8192)) (144 + 8192));
                                           [| | | | | exact SZ0]; lia|].
          intros a Ha. pose proof (A_irwPureA.sh_lowR a ltac:(lia)) as A1.
          pose proof (A_irwPureA.sh_ltR a (SP - 144 - 4096) ltac:(lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia))
            as A2.
          apply (A_pureA.munch_atP _ m m1 _ MU); [lia|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
          unfold amem_rng, HIGHMEM_LO, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in PVM, SMA.
          unfold HIGHMEM_LO in LOH. clear - Ha A1 A2 SHA SHB2 PVM SMA LOS LOH.
          cbn [outside]. repeat split; try exact I; lia. }
        replace (144 + 8192) with (4096 + (144 + 4096)) by reflexivity.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS m1 (SP - (4096 + (144 + 4096))) 4096 (144 + 4096));
          [lia| lia| lia| clear - SP16; Z.div_mod_to_equations; lia| clear - SP16; Z.div_mod_to_equations; lia| lia
          | exact SZlo|].
        replace (SP - (4096 + (144 + 4096)) + 4096) with (SP - (144 + 4096)) by lia. exact SZt. }
      split.
      { intros a Ha HC NX. pose proof (A_i2wKitA.aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPA.
        split; [| intros X; apply WM; exact X].
        apply (A_pureA.munch_atP _ m m1 _ MUt Ha). apply A_irwPureA.outside_appR.
        - unfold A_irwStmt.strm_ivlsIA. cbn [outside]. split; [intros R; apply NX; left; exact R|].
          apply blk_outsideR. intros R; apply NX; right; exact R.
        - cbn [outside]. split; [lia| exact I]. }
      split; [unfold Z_OK; lia|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; apply Permutation_refl|].
      split.
      {
        exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post s' rqw rqb), W, 0.
        split; [exact (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_seq ist s' rqw rqb SQ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_wdw ist rqw rqb WD WBR KEEPW))
                            (rqp_ir2W _ _ _ _))|].
        split; [| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; reflexivity].
        set (z' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiResetU.zrk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_set ist rqw rqb) z).
        assert (EZ : zs_total_in z' = 0 /\ zs_total_out z' = 0 /\ zs_msg z' = MSG_NULL /\ zs_data_type z' = 0
                     /\ zs_adler z' = (if rqw =? 0 then zs_adler z else Z.land rqw 1))
          by exact (zrk_ir2W ist rqw rqb z).
        destruct EZ as (EZ1 & EZ2 & EZ3 & EZ4 & EZ5).

        A_irwPureA.peelR TOZ1 C40z (pv + 56). apply A_irwPureA.cb16_c8zR in C40z.
        A_irwPureA.peelR C40z TO0 (pv + 48). rename C40z into MS0.
        A_irwPureA.peelR TOZ1 X56 (pv + 64). A_irwPureA.peelR TOZ1 X64 (pv + 72). A_irwPureA.peelR TOZ1 X72 (pv + 80).
        A_irwPureA.peelR TOZ1 X80 (pv + 88). rename TOZ1 into DT1.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irkStmtS.airk_state0 in ST1'.
        destruct ST1' as (Q0 & Q24 & Q48 & Q96 & Q120 & Q160 & Q7160).
        A_irwPureA.peelR Q0 K0 (S + 8). A_irwPureA.peelR Q0 K8 (S + 12). A_irwPureA.peelR Q0 K12 (S + 16).
        rename Q0 into K16.
        A_irwPureA.peelR Q24 K24 (S + 28). A_irwPureA.peelR Q24 K28 (S + 32). rename Q24 into K32.
        A_irwPureA.peelR Q48 K48 (S + 56). rename Q48 into K56. A_irwPureA.peelR Q96 K96 (S + 104). rename Q96 into K104.
        A_irwPureA.peelR Q120 K120 (S + 128). rename Q120 into K128. rename Q160 into K160.
        A_irwPureA.peelR Q7160 K7160 (S + 7164). rename Q7160 into K7164.
        A_irwPureA.peelR WB1 K64 (S + 68). A_irwPureA.peelR WB1 K68 (S + 72). A_irwPureA.peelR WB1 K72 (S + 76).
        A_irwPureA.peelR WB1 K76 (S + 80). rename WB1 into K80.
        rename RQ1 into K20.
        apply A_isyncKitA.c4_cellA in K8; [| lia]. apply A_isyncKitA.c4_cellA in K12; [| lia].
        apply A_isyncKitA.c4_cellA in K16; [| lia]. apply A_isyncKitA.c4_cellA in K20; [| lia].
        apply A_isyncKitA.c4_cellA in K24; [| lia]. apply A_isyncKitA.c4_cellA in K28; [| lia].
        apply A_isyncKitA.c4_cellA in K32; [| lia].
        apply A_isyncKitA.c8_cellA in K48; [| lia]. apply A_isyncKitA.c8_cellA in K56; [| lia].
        apply A_isyncKitA.c4_cellA in K64; [| lia]. apply A_isyncKitA.c4_cellA in K68; [| lia].
        apply A_isyncKitA.c4_cellA in K72; [| lia]. apply A_isyncKitA.c4_cellA in K76; [| lia].
        apply A_isyncKitA.c4_cellA in K80; [| lia].
        apply A_isyncKitA.c8_cellA in K96; [| lia]. apply A_isyncKitA.c4_cellA in K104; [| lia].
        apply A_isyncKitA.c8_cellA in K120; [| lia]. apply A_isyncKitA.c8_cellA in K128; [| lia].
        apply A_isyncKitA.c8_cellA in K160; [| lia].
        apply A_isyncKitA.c4_cellA in K7160; [| lia]. apply A_isyncKitA.c4_cellA in K7164; [| lia].
        replace (S + 1384) with (S + 1384 + 4 * 0) in K120, K128, K160 by ring.
        apply (GzipLookResetKitAU.srep_infA_at_updA m m1 Lm HA pv z z' s' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_post s' rqw rqb) S W h0 0 SAt).
        - intros x Hx. apply KS; [lia| unfold Wst; cbn [outside]; repeat split; try exact I; lia].
        - exact AW.
        - exact WM.
        - eapply (A_irwPureA.zsrepA_upd_dtR _ _ _ m m1 pv S z _ ni ai ZSR).
          + intros x Hx. apply KP; lia.
          + rewrite Z.add_0_r in CNI. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [exact CNI|]. intros x Hx. cbn in Hx. apply KP; lia.
          + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.rw_cells_keepK; [exact CAI|]. intros x Hx. cbn in Hx. apply KP; lia.
          + rewrite EZ1. exact TI1.
          + rewrite EZ2. exact TO0.
          + exists 0. rewrite EZ3. split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.zmsg_infA; left; split; reflexivity| exact MS0].
          + rewrite EZ4. exact DT1.
          + rewrite EZ5. exact AD1.
          + rewrite EZ4. lia.
          + rewrite EZ1. lia.
          + rewrite EZ2. lia.
          + rewrite EZ5. destruct (rqw =? 0); [exact RAD|]. change 1 with (Z.ones 1).
            rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound rqw (2 ^ 1) ltac:(lia)). lia.
        - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.gzh_addrA. cbn. reflexivity.
        - eapply (A_isyncKitA.isl_fupdWA m m1 Wst S _ (iset_head s' h0) _ SC); [lia| lia| exact KS|].
          clear - K8 K12 K16 K20 K24 K28 K32 K48 K56 K64 K68 K72 K76 K80 K96 K104 K120 K128 K160 K7160 K7164.
          unfold Wst, ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
          A_isyncKitA.fupdW_goA ltac:(first [exact K8| exact K12| exact K16| exact K20| exact K24| exact K28| exact K32
                                            | exact K48| exact K56| exact K64| exact K68| exact K72| exact K76| exact K80
                                            | exact K96| exact K104| exact K120| exact K128| exact K160| exact K7160
                                            | exact K7164]).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2_ranges s' rqw rqb RG WRR WBR).
        - apply isk_invA_ir2R; [exact IV| exact WBR|]. intros NW. destruct NF as [W0|EQ]; [contradiction| exact EQ].
        - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.isk_shA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [exact SZP1| split; [exact SZS1| exact SHW]]. }
      split; [intros CR; exact (InflateCarrier14.car_resetH _ _ _ _ _ _ _ _ _ RUN CR CQ CW)|].
      split; [intros _; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiReset2Rep.ir2p; reflexivity|].
      split; [intros E; exfalso; apply E; reflexivity|].
      split; [exact (carq_ir2W ist rqw rqb eq_refl eq_refl CQ)|].

      split; [intros x Hx; apply KP; clear - Hx; lia|].
      exact (conj MUt WM).
  Qed.
End IrwA.
