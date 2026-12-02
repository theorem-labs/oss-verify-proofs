(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslRun.
Import -(notations) DslState DslRun.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader InflateState DeflateState ZApiMisc DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS ZSerDI.
Import -(notations) DslZlibS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_minv PA_minvW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ser_kindsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_def_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_serkdTSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Notation RBR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof (only parsing).

Section SerDefSU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
   
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU LIB.
  Hypothesis LR_VM : LR_VM_lawSU LIB.
   
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
   
  Hypothesis SREP_DEF_ZS : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, zsrep m pv S z.
  Hypothesis SREP_DEF_RDI : forall m L HA pv z ds, srep_def m L HA pv z ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
   
  Hypothesis ZD : zd_libDU srep_def trep.
  Hypothesis ZD2 : zd_lib2DU srep_def trep.

  Theorem ser_def_siteSU_gen : ser_def_stmtSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS LIB
                                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP.
  Proof using LR_FRAME_S LR_VM srep_def_frame trep_frame trep_fp SREP_DEF_ZS SREP_DEF_RDI ZD ZD2.
    unfold ser_def_stmtSU, ser_stmtSU.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    assert (OD : exists z ds, o = ZO_def z ds /\ stream = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS (d_t d) n z ds)
      by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; eauto).
    destruct OD as (z & ds & -> & ->).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in ALO, AAB.
    pose proof SB as (_ & _ & _ & (junk & SW0)).
    assert (SW : rw_cells psegsUS m U_serkdTSU.SERWU [CB (Z.to_nat 32768) junk]) by exact SW0.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
     
    set (e := nthN i (d_h d) h_empty) in *.
    assert (INE : In e (d_h d)) by (unfold e; rewrite nthN_nth; apply nth_In; rewrite (vw_h_len _ WF); lia).
    assert (NR : 0 <= n < 2^64)
      by (pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & X); rewrite NTH in X; exact X).
    pose proof LR as (HA & LRX).
    pose proof LRX as ((_ & _) & (TR & SLR) & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    destruct ZTI as (_ & _ & GZNUL & _).    
    pose proof (SLR (N.to_nat i) ltac:(lia)) as SRi. rewrite <- !nthN_nth in SRi. fold e in SRi. rewrite NTH in SRi.
    set (pv := nthN i (pws c) 0) in *.
    set (L := bmap (d_blocks d) LBL) in *.
    destruct SRi as (_ & HPV & (blk & Hblk & EPV & SZ0) & SREP).
    assert (HPV' : 0 < pv < 2^64) by exact HPV.
    assert (SZ : 16 + 112 <= blk_size blk) by exact SZ0.
    set (LB := ac_lb F ++ LA ++ LBL) in *.
    assert (INBLK : In blk LB)
      by (unfold LB; apply in_or_app; right; apply in_or_app; left;
          apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lib_arena_sub;
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.pay_arena_sub _ _ Hblk)).
    pose proof (RBR _ _ _ _ HP INBLK) as (B1 & B2 & B3 & B4 & B5).
    assert (LBLH : forall a, in_block LBL a -> 0 < a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)).
    { intros a (b & Hb & Hr). assert (HbL : In b LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; exact Hb).
      pose proof (RBR _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    destruct (SREP_DEF_ZS m L HA pv z ds SREP) as (Sz & ZS).
    assert (W13 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.dslp_win13 ds = false)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdNoGuardU.rdi_win13_false ds z (SREP_DEF_RDI m L HA pv z ds SREP)).
    assert (FPLO : forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < ac_lo F).
    { intros a [Ha|Ha].
      - assert (Ha' : pv <= a < pv + 112) by exact Ha. clear - Ha' EPV SZ B1 B4 CE. lia.
      - pose proof (LBLH a ltac:(eapply fp_blks_in_block; exact Ha)) as LH. clear - LH CE. lia. }
    assert (BLKLO : forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= ac_lo F).
    { intros b bk Hb. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.bmap_In _ _ _ _ Hb) as HbL.
      assert (HbL' : In bk LB) by (unfold LB; apply in_or_app; right; apply in_or_app; right; exact HbL).
      pose proof (RBR _ _ _ _ HP HbL') as (Q1 & Q2 & Q3 & Q4 & Q5). clear - Q4 CE. lia. }
    assert (TRL : forall a, tfp (d_t d) LA HA a -> 0 <= a < ac_lo F).
    { intros a TF. destruct (trep_fp _ _ _ _ _ TR TF) as [IH|(b & Hb & Hr)].
      + unfold ihdr_range, PDSL_STATICS in IH. lia.
      + assert (HbL : In b LB)
          by (unfold LB; apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.lib_arena_sub; exact Hb).
        pose proof (RBR _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5). clear - Q1 Q4 Hr CE. lia. }
    assert (GZN : ds_gzhead ds <> 0 -> (forall l, gzh_name (DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                          /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)).
    { intros NZ. destruct (GZNUL e z ds INE ltac:(rewrite NTH; reflexivity)) as [G0|(HIn & NUL)]; [contradiction| exact NUL]. }
     
    assert (EQS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS (d_t d) n z ds
                  = ([] ++ ser_def_raw_SU.kd_out1SU n z) ++
                    (ZSerPub.ser_pending (deflatePending14_m ds)
                     ++ DslState.ser_u64 (deflateBound_gm (DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) (ds_gzhead ds)) ds 0)
                     ++ DslZlib.ser_window (deflateGetDictionary_m ds))).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS, ZSerPub.ser_def_pub, ZSerPub.ser_zhead, ser_def_raw_SU.kd_out1SU.
      cbn [app]. rewrite <- ?app_assoc. reflexivity. }
    unfold wz in *. unfold PS_cells0SU in S0.
    epose proof (ser_def_raw_SU.kd_s1SU _ (ac_sp F) (ac_lo F) (ac_sp F + SU_S_OFF) pv n Sz z [] m FR fc) as HEAD.
    eapply evt_mono.
    { eapply HEAD.
      - exact MEMI.
      - exact ST.
      - clear - ALO. lia.
      - exact A16.
      - exact RAE.
      - clear - A16. unfold SU_S_OFF. Z.div_mod_to_equations. lia.
      - unfold SU_S_OFF. lia.
      - clear - AAB AB47. unfold SU_S_OFF. lia.
      - unfold SU_S_OFF. lia.
      - exact S0.
      - clear - HPV'. lia.
      - rewrite EPV. clear - B2. Z.div_mod_to_equations. lia.
      - clear - EPV SZ B4 CE. lia.
      - clear - CE AL. lia.
      - exact ZS.
      - exact NR.
      - intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j1 j2 MI' ST' FR' SC' MU' WM'.
         
        assert (SREP' : srep_def m' L HA pv z ds)
          by (eapply srep_def_frame; [exact SREP|]; intros a Ha; pose proof (FPLO a Ha) as Hal; apply MU'; rewrite wa_unsigned by lia; cbn; unfold SU_S_OFF; lia).
        assert (TR' : trep m' (d_t d) LA HA)
          by (eapply trep_frame; [exact TR|]; intros a Ha; pose proof (TRL a Ha) as Hal; apply MU'; rewrite wa_unsigned by lia; cbn; unfold SU_S_OFF; lia).
        assert (SW' : rw_cells psegsUS m' U_serkdTSU.SERWU [CB (Z.to_nat 32768) junk])
          by (eapply rw_cells_transport; [exact SW| exact MU'| exact WM'| cbn; unfold U_serkdTSU.SERWU, SU_S_OFF in *; lia]).
        assert (MUA : munch [(ac_lo F, ac_sp F); (ac_sp F + SU_S_OFF, ac_sp F + SU_S_OFF + 20); (U_serkdTSU.SERWU, U_serkdTSU.SERWU + 32768)] m m')
          by (eapply munch_weaken; [| exact MU']; unfold sub_fp; cbn [outside]; intros ? HX; decompose [and] HX; repeat split; try exact I; lia).
        eapply (U_serkdTSU.kd_tailSU srep_def srep_def_frame trep tfp trep_frame (zd_pending _ _ ZD) (zd_bound _ _ ZD) (zd2_getdict _ _ ZD2) d)
          with (SPF := ac_sp F) (lo := ac_lo F) (A := ac_sp F + SU_S_OFF) (pv := pv) (L := L) (HA := HA) (t := d_t d) (LA := LA)
               (z := z) (ds := ds) (m0 := m) (m := m') (junk := junk).
        + exact MI'.
        + exact ST'.
        + unfold ZD_STACK_U. clear - ALO. lia.
        + exact A16.
        + clear - AAB AB47. lia.
        + exact FRM.
        + exact RAE.
        + clear - A16. unfold SU_S_OFF. Z.div_mod_to_equations. lia.
        + unfold SU_S_OFF. lia.
        + clear - AAB AB47. unfold SU_S_OFF. lia.
        + unfold SU_S_OFF. lia.
        + exact FR'.
        + exact SC'.
        + exact SREP'.
        + exact TR'.
        + exact TRL.
        + exact GZN.
        + exact FPLO.
        + exact BLKLO.
        + exact SW'.
        + unfold U_serkdTSU.SERWU. lia.
        + unfold U_serkdTSU.SERWU in *. lia.
        + intros a Ha. split; intros X.
          * unfold fp_strm in X. change (Z.of_N DslZlib.SIZEOF_z_stream) with 112 in X. unfold U_serkdTSU.SERWU in Ha.
            clear - X Ha EPV SZ B1 B4 B5 HPV'. lia.
          * pose proof (LBLH a ltac:(eapply fp_blks_in_block; exact X)). unfold U_serkdTSU.SERWU in Ha. lia.
        + exact MUA.
        + exact WM'.
        + clear - W13. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.dslp_win13 in W13. apply Z.ltb_ge in W13. exact W13. }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & fc' & m'' & -> & FRM'
                    & MU & WM & MI' & ST' & SW'' & SC').
    set (W := [(ac_lo F, ac_sp F); (ac_sp F + SU_S_OFF, ac_sp F + SU_S_OFF + 20)]) in *.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648)) by (subst W; unfold SU_S_OFF, SU_V_OFF; repeat constructor; cbn; lia).
    assert (MUW : munch (SERW_IV :: W) m m'').
    { eapply munch_weaken; [| exact MU]. unfold sub_fp, SERW_IV. subst W. intros x HX. cbn [outside] in HX |- *.
      destruct HX as (H1 & H2 & H3 & _). exact (conj H2 (conj H3 (conj H1 I))). }
    assert (V' : VAT psegsUS m'' (ac_sp F + SU_V_OFF) c).
    { assert (WBV : wbelow W (ac_lo F) (ac_sp F + SU_V_OFF)) by (subst W; unfold SU_S_OFF, SU_V_OFF; repeat constructor; cbn; lia).
      unfold VAT in *. eapply rw_cells_transport; [exact V| exact MUW| exact WM|].
      eapply disjW_serw; [exact WBV| right; lia| right; unfold SU_SER_WIN, SU_V_OFF; lia]. }
    assert (MC' : MemInvSUc LIB LibRepP.hpP F d s m'' c).
    { eapply (minvc_step_serw LIB _ LR_FRAME_S LR_VM F d d s m m'' W c c); try reflexivity;
        first [exact AOK| exact MC| exact MUW| exact WM| exact WB| exact MI'| exact ST'| exact V'| exact REL| exact WF
              | (destruct SW'' as (jw & SWj); exists jw; exact SWj)]. }
    unfold ser_postSU. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc', m''.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exists c; exact MC'|].
    split; [rewrite EQS; unfold PS_cellsNSU, wz; cbv zeta; exact SC'|].
    

    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; unfold winVSU, winTRSU in *.
    - refine (conj _ (conj _ (conj _ I))); unfold U_serkdTSU.SERWU; lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RBR _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & R5).
      refine (conj _ (conj _ (conj _ I))); unfold SU_S_OFF, U_serkdTSU.SERWU; lia.
    - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ (conj _ I))); [unfold SU_S_OFF; lia| unfold SU_S_OFF; lia|].
      intros X. apply NU. left. unfold RDriver_iface.PLIB_W_LO, RDriver_iface.PLIB_W_HI. unfold U_serkdTSU.SERWU in X. lia.
  Qed.
End SerDefSU.
