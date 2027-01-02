(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog InflateCarrier InflateCarDef InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_ifaceP RDriver_facts TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP ZiStmtDP ZiStmt2DPE P_zleaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_supd A_closeXP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI Require ZKillPendT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import A_hputLP A_pendCS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepGrant_r2 inflateInit2_siteOS inflateInit__siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Module ZDPI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmtDP.
Module ZIPI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.
Module ZIPE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.
Module RMISI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma stk_rpresJ : forall {rc : runConstT} L SP X (m m' : mem) lo hi, stk psegsS m lo hi -> rpres L SP X m m' -> SP <= lo ->
  (forall a, lo <= a < hi -> ~ X a) -> stk psegsS m' lo hi.
Proof.
  intros rc L SP X m m' lo hi (H0 & H1 & H) RP SL NX. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as (W & b & R). destruct (RP a ltac:(lia) ltac:(left; lia) (NX a Ha)) as (E & WV).
  split; [exact (WV W)|]. exists b. unfold mrd in *. rewrite E. exact R.
Qed.

Section IInitSiteProofS.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
      srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) ->
      srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtSx srep_def srep_inf trep tfp S_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtSx srep_def srep_inf trep tfp S_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis AM_KILL_GZX : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPS (librepPat srep_def srep_inf trep tfp LA HA) hpP S_GZCLOSE OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCloseS.GZCLOSE_STACK_S kill_frame_gz (zkill_gz g) pv F i d.
  Hypothesis PEND_OKT_DEF : forall nb z ds,
      Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.pend_okT nb (zkill_def z ds).
  Hypothesis PEND_OKT_INF : forall nb z st,
      Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.pend_okT nb (zkill_inf z st).
  Hypothesis PEND_OKT_GZ : forall nb g,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g ->
      Forall (fun b => ~ In b (map fst nb)) (GzStateS.gz_blks g) ->
      forall (d : DS) st, 0 <= d_alloc_n d < 2^31 /\ Forall (fun b => Z.of_N b < d_alloc_n d) (map fst nb) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq
        (zkill_gz g (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb nb d) st)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mbind (zkill_gz g d)
           (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb nb r)) st).
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis ZI_INITE : ZIPE.inflateInit__stmtP_e srep_inf.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  Theorem inflateInit__siteOS_proof :
    inflateInit__siteOS_stmt zkill_def zkill_inf zkill_gz GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC LIB hpP.
  Proof.
    unfold inflateInit__siteOS_stmt. intros until fc.
    intros AOK MG DI FRc FSZ SPA SPHI SPLO SCH AN0 ANT CFGB IDS EAR EPV ZS RA2 FRM0 EA0 EA1 EA2.
    subst a0 a1 a2.
    pose proof MG as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LRG & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23 & ASTR).
    destruct LRG as (p & A & n & LA0 & b & -> & Eab & Ehb & Etb & Ebb & (HA & LXb)).
    assert (LX0 : LIBX m d (pws c) LA0 LBL HA) by (eapply lrx_vm; [exact LXb| exact Ehb| exact Etb| exact Ebb]).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S in ALO, AAB. unfold INFLATEINIT__DEPTH_S in SPLO.
    assert (SDF : S_DS_FRAME = 336) by reflexivity.
    assert (ZSP : ZIPI.ZI_STACK_P = 16384) by reflexivity. assert (ZT1 : ZIPI.ZI_TICKS = 1) by reflexivity.
    destruct EAR as (p0 & tl & EAR). rewrite Eab in EAR. injection EAR as Ep0 En Etl. subst p0 n tl.
    pose proof CH as CH0. rewrite Eab in CH0. cbn [arena_chain] in CH0. destruct CH0 as (_ & _ & EA & A0 & _).
    pose proof (RMISI.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    cbn [blk_addr blk_size fst snd] in G1, G2, G3, G4, G5.
    pose proof (LibRepP.lux_lbl_rel LX0) as LRL. pose proof (LibRepP.lux_la3 LX0) as HL0.
    assert (EPV' : pv = A + 16) by (rewrite EPV, EA; reflexivity).
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    assert (NXs : forall a, ac_lo F <= a -> ~ ZIPI.ziiX pv a).
    { intros a Ha X. unfold ZIPI.ziiX in X. destruct X as [X|X];
        [unfold ZIPI.ZSTRM_SIZE' in X; lia| pose proof (hook_X_img a X) as (_ & _ & HI); lia]. }
    assert (SP64 : 0 <= sp < 2^64) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; exact SP64).
    assert (SPAB : sp <= ac_ab F) by lia.
    assert (PV8 : pv mod 8 = 0) by (rewrite EPV'; clear - G2; Z.div_mod_to_equations; lia).
    assert (PV64 : 0 < pv < 2^64) by lia.
    assert (PVAB : pv + ZIPI.ZSTRM_SIZE' <= ac_ab F) by (unfold ZIPI.ZSTRM_SIZE'; lia).
    assert (HSZ : 16 + 112 <= blk_size (p, A, 128)) by (cbn [blk_size fst snd]; lia).
    assert (INBLK : (exists b0, In b0 ((ac_lb F ++ (p, A, 128) :: LA0) ++ LBL) /\ blk_addr b0 <= pv /\ pv + ZIPI.ZSTRM_SIZE' <= blk_addr b0 + blk_size b0)
                    \/ (bv_unsigned (Z_to_bv 64 sp) <= pv /\ pv + ZIPI.ZSTRM_SIZE' <= ac_ab F)).
    { left. exists (p, A, 128). split; [apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
      cbn [blk_addr blk_size fst snd]. unfold ZIPI.ZSTRM_SIZE'. rewrite EPV'. lia. }
    assert (HP' : RHEAP st ((ac_lb F ++ (p, A, 128) :: LA0) ++ LBL) m) by (rewrite <- app_assoc; exact HP).
    assert (STlo' : stk psegsS m (ac_lo F) (bv_unsigned (Z_to_bv 64 sp))) by (rewrite USP; exact STlo).
    assert (SPLO' : ac_lo F + ZIPI.ZI_STACK_P <= bv_unsigned (Z_to_bv 64 sp)) by (rewrite USP; exact SPLO).
    assert (SPAB' : bv_unsigned (Z_to_bv 64 sp) <= ac_ab F) by (rewrite USP; exact SPAB).
    assert (SPA' : bv_unsigned (Z_to_bv 64 sp) mod 16 = 0) by (rewrite USP; exact SPA).
    pose proof ZI_INITE as INIT. unfold ZIPE.inflateInit__stmtP_e in INIT.
    unfold wz.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.implM_mono.
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_facts.implM_leaves.
      exact (INIT d st (ac_lb F ++ (p, A, 128) :: LA0) LBL HA m ra (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
               t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (ac_lo F) (ac_ab F) pv
               (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))
               HP' LRL AEF ERR AUX MEMI CB STlo' CE SPLO' SPAB' AB47 SPA' eq_refl RA2 FRM0 SCH AN0 ANT CFGB IDS ZS PV8 (proj1 PV64) INBLK PVAB). }
    cbv beta. intros [[os zr] d1] st1 ms1 [PO LEAF1]. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & nb & NL & -> & CB1 & FRM01
                    & ED1 & AN1 & IDS1 & NDnb & LRn & HP1 & SO1 & AEF1 & MI1 & ST1 & ERR1 & AUX1 & RP1 & RCR & OS).
    rewrite USP in ST1, RP1.
    rewrite <- app_assoc in HP1, RP1.
    assert (FRc1 : rw_cells psegsS m1 sp frame).
    { eapply rpres_rw_cells; [exact RP1| exact FRc| left; lia| intros a Ha; apply NXs; lia]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact RP1| exact V| left; unfold S_V_OFF; lia| intros a Ha; apply NXs; unfold S_V_OFF in Ha; lia]. }
    assert (STH1 : stk psegsS m1 sp (ac_sp F)).
    { eapply (stk_rpresJ _ sp _ m m1 sp (ac_sp F)); [exact SThi| exact RP1| lia| intros a Ha; apply NXs; lia]. }
    assert (STF1 : stk psegsS m1 (ac_lo F) (ac_sp F)) by (eapply (stk_merge psegsS m1 (ac_lo F) sp (ac_sp F)); [exact ST1| exact STH1| lia]).
    assert (RP1x : rpres (ac_lb F ++ ((p, A, 128) :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ ZDPI.hook_XP a) m m1).
    { eapply rpres_weaken; [exact RP1| lia| intros b0 Hb0; exact Hb0|]. unfold ZIPI.ziiX, ZIPI.ZSTRM_SIZE'. intros a X. exact X. }
    assert (RP1h : rpres (ac_lb F ++ ((p, A, 128) :: LA0) ++ LBL) (ac_sp F - S_DS_FRAME)
                     (fun a => (fun a0 => pv <= a0 < pv + 112) a \/ hook_XP a) m m1).
    { eapply rpres_weaken; [exact RP1x| lia| intros b0 Hb0; exact Hb0|]. intros a [X|X]; [left; exact X| right; exact X]. }
    assert (PR0 : presS F (fun _ => False) m m1).
    { eapply (presS_callX F st ((p, A, 128) :: LA0) LBL LBL (fun a => pv <= a < pv + 112) m m1 HP AOK RP1h).
      exact (head_libdomS (p, A, 128) LA0 LBL pv HL0 EPV' HSZ). }
    assert (E1 : d_h d1 = d_h d /\ d_t d1 = d_t d /\ d_blocks d1 = nb ++ d_blocks d /\ d_arena d1 = d_arena d /\ d_prog d1 = d_prog d
                 /\ d_cfg d1 = d_cfg d /\ d_steps d1 = d_steps d) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Es1).
    assert (REL1 : vm_rel hpP (ac_pay F) (ac_cfg F) d1 c) by (rewrite ED1; exact REL).
    assert (AN1' : 0 <= d_alloc_n d1 < 2^31) by (clear - AN0 AN1 ANT ZT1; lia).
    assert (WF1 : vm_wf d1) by (rewrite ED1; destruct WF; constructor; first [assumption| exact AN1']).
    assert (G231 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d1) h_empty) = Some (ZO_gz g) ->
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d1) g).
    { intros i g Hi Hg. rewrite Es1. rewrite Eh1 in Hg. exact (G23 i g Hi Hg). }
    assert (FRS : forall b0 x, In b0 (map fst nb) -> In x (d_blocks d) -> fst x <> b0).
    { intros b0 x Hb Hx E. pose proof (IDS1 b0 Hb) as Rb. destruct IDS as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    unfold iinit_postS. cbv beta iota.
    destruct os as [ist|].
    + destruct OS as (RC0 & PMd & SRd & HZ0).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF1) as (g1 & EZL1). cbv beta in EZL1. cbn [fst] in EZL1.
      assert (CARi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR ist)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarrier.car_init2; [| exact EZL1]; reflexivity).
      assert (CQi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARq ist)
        by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.ZtKeepQ.iinit2_carq _ _ _ _ _ _ _ _ _ EZL1).
      assert (CWi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarReq.CARw ist)
        by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.ZtKeepQ.iinit2_carw _ _ _ _ _ _ _ _ _ EZL1).
      assert (ZO1 : zt_obj_ok (d_t d) (ZO_inf (zr_strm zr) ist) (DEF_WBITS + WB_BIAS)).
      { unfold zt_obj_ok, zt_slot_ok. cbn [h_p]. split; [left; exact HZ0| exact (conj CARi (conj CQi CWi))]. }
      pose proof (pend_closeS srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena
                    F d d1 st st1 m m1 c (p, A, 128) LA0 LBL HA (ZO_inf (zr_strm zr) ist) pv (DEF_WBITS + WB_BIAS) sp nb NL
                    AOK V REL WF CH SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO SYS SB EPV' HSZ RP1x MI1 STF1 SO1 HP1 CB1 AEF1 ERR1 AUX1
                    V1 REL1 WF1 Eh1 Et1 Eb1 Ea1 Ep1 Ec1 G231 LRn FRS eq_refl PMd SRd ZO1 ASTR) as MP1.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, nb.
      split; [reflexivity|]. split; [exact FRM01|]. split; [exact RCR|]. split; [exact ED1|]. split; [exact AN1|].
      split; [exact IDS1|]. split; [exact NDnb|]. split; [exact PR0|]. split; [exact FRc1|].
      split; [exact RC0|]. split; [exact HZ0|].
      exists (librepPend srep_def srep_inf trep tfp (ZO_inf (zr_strm zr) ist) pv (DEF_WBITS + WB_BIAS) nb). split; [| exact MP1].
      apply pend_laws_librepPend;
        first [assumption| exact PV64| reflexivity| (right; exists (zr_strm zr), ist; reflexivity)
              | (intros ? ? E; discriminate E)].
    + destruct OS as (RCn & -> & -> & _ & MSG).
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, (@nil (N * (bptr * Z))).
      split; [reflexivity|]. split; [exact FRM01|]. split; [exact RCR|]. split; [exact ED1|]. split; [exact AN1|].
      split; [exact IDS1|]. split; [exact NDnb|]. split; [exact PR0|]. split; [exact FRc1|].
      split; [exact RCn|]. split; [reflexivity|]. split; [| exact MSG].
      cbn [app] in HP1, Eb1.
      exact (plain_closeS srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena
               F d d1 st st1 m m1 c (p, A, 128) LA0 LBL HA pv sp
               AOK V REL WF CH SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO SYS SB EPV' HSZ RP1x MI1 STF1 SO1 HP1 CB1 AEF1 ERR1 AUX1
               V1 REL1 WF1 Eh1 Et1 Eb1 Ea1 Ep1 Ec1 G231 ASTR).
  Qed.
End IInitSiteProofS.
