(*                      (                               ,       's split       ; R3.4,    ,    ,     b): PROOF of the r2
   UBSan creating call site du/deflateInit2_siteF_r2 (        ,              ) at the DU librepP / hpP, the zlib contract a
   premise (    b). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateInit2_siteF_r2_proof. The DU relabel of
           's plain proof          (its header follows) by                                               (      's du_iinit2F
   rules): DU modules, ZdStmtDU.{deflateInit2_stmtU, ZD_STACK_U}, HookU.hook_X, DU pactx_ok (6 conjuncts), DU frame values
   (V 504; bands C 48, A 96, B 152) and DU pconsts_rpresO's three bands; NO dsk_blk fact (the DU pend_laws_librepPend of
   A_hputLP 0a57cba7 has no such premise: BLK1 and A_blkInitU dropped). Uses       's du/inflateInit2_siteF_r2_proof
   (43a95af6: hd_strm_range, presP_call0). *)
(*                     (                     , sites/deflateInit2_siteF_r2.TAKEN;                     ,              ): PROOF of
   the r2 creating call site deflateInit2_siteF_r2 (                                     ,                      ) at the
   librepP / hpP instance, the zlib contract a premise (   ). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.
   deflateInit2_siteF_r2_proof (   ). 11-15 model: w2 D17b/DP/Sp/A_wantdefOT.v want_def tail l.176-272 (the init call, the leaf
   facts A_deffInitU.def_hdr_ok_init / A_blkInitU.blk_ok_init, A_pendCP.pend_close); the refused branch by A_pendCP.plain_close;
   the route of inflateInit2_siteF_r2_proof (its presP_call0, hd_strm_range). Section hypotheses: the 11-15 want_def tail ones that
   the init and pend_laws_librepPend use (srep_*_frame, srep_*_map, trep_frame, trep_fp, trep_arena, ZD_INIT2, AM_KILL_DEFX,
   AM_KILL_INFX). Module names of the DP twins written in full (A_blkInitU's cone loads DU twins, 11-15 note). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_zleaf.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_supd PA_hnO A_closeXP A_hputLP A_pendCP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require deflateInit2_siteF_r2 inflateInit2_siteF_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section DeflateInit2SiteFProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  Hypothesis ZD_INIT2 : ZdStmtDU.deflateInit2_stmtU srep_def.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.

  (** deflateInit2_siteF_r2: deflateInit2_ at a 16-aligned sp <= SPF with the caller's frame [sp, SPF) *)
  Theorem deflateInit2_siteF_r2_proof : deflateInit2_siteF_r2.deflateInit2_siteF_r2_stmt LIB hpP.
  Proof.
    unfold deflateInit2_siteF_r2.deflateInit2_siteF_r2_stmt. intros until fc.
    intros AOK MG DI SPA SPLO SPHI FRc FSZ SCH AN0 ANT CFGB IDS EAR EPV ZS LVR WBR MLR STR RA2 FRM0 EA0 EA1 EA2 EA3 EA4 EA5 EA6 EA7.
    subst a0 a1 a2 a3 a4 a5 a6 a7.
    pose proof MG as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LRG & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LRG as (p & A & n & LA0 & b & -> & Eab & Ehb & Etb & Ebb & (HA & LXb)).
    assert (LX0 : LIBX m d (pws c) LA0 LBL HA) by (eapply lrx_vm; [exact LXb| exact Ehb| exact Etb| exact Ebb]).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    assert (PVO : P_V_OFF = 504) by reflexivity. assert (PBO : P_BAND_OFF = 96) by reflexivity.
    assert (PBCO : P_BANDC_OFF = 48) by reflexivity. assert (PBBO : P_BANDB_OFF = 152) by reflexivity.
    assert (ZSP : ZdStmtDU.ZD_STACK_U = 16384) by reflexivity. assert (ZT5 : ZdStmtDU.ZD_TICKS = 5) by reflexivity.
    (* the head block = the grant (the arena's head of size 128) *)
    destruct EAR as (p0 & tl & EAR). rewrite Eab in EAR. injection EAR as Ep0 En Etl. subst p0 n tl.
    pose proof CH as CH0. rewrite Eab in CH0. cbn [arena_chain] in CH0. destruct CH0 as (_ & _ & EA & A0 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                  ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    cbn [blk_addr blk_size fst snd] in G1, G2, G3, G4, G5.
    pose proof (LibRepP.lux_lbl_rel LX0) as LRL. pose proof (LibRepP.lux_la3 LX0) as HL0.
    assert (EPV' : pv = A + 16) by (rewrite EPV, EA; reflexivity).
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    assert (NXs : forall a, ac_lo F <= a -> ~ ((pv <= a < pv + 112) \/ HookU.hook_X a)).
    { intros a Ha [X|X]; [lia| pose proof (hook_X_img a X) as (_ & _ & HI); lia]. }
    (* the call's premises, one fact each (   ) *)
    assert (SP64 : 0 <= sp < 2^64) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; exact SP64).
    assert (SPAB : sp <= ac_ab F) by lia.
    assert (PV8 : pv mod 8 = 0) by (rewrite EPV'; clear - G2; Z.div_mod_to_equations; lia).
    assert (PV64 : 0 < pv < 2^64) by lia.
    assert (HSZ : 16 + 112 <= blk_size (p, A, 128)) by (cbn [blk_size fst snd]; apply Z.leb_le; reflexivity).
    assert (INB' : In (p, A, 128) (ac_lb F ++ (p, A, 128) :: LA0)) by (apply in_or_app; right; left; reflexivity).
    assert (HDR : blk_addr (p, A, 128) <= pv /\ pv + ZdStmtDU.ZSTRM_SIZE <= blk_addr (p, A, 128) + blk_size (p, A, 128)).
    { cbn [blk_addr blk_size fst snd]. unfold ZdStmtDU.ZSTRM_SIZE. rewrite EPV'. exact (inflateInit2_siteF_r2_proof.hd_strm_range A). }
    assert (RCL : rclient_range ((ac_lb F ++ (p, A, 128) :: LA0) ++ LBL) (bv_unsigned (Z_to_bv 64 sp)) pv ZdStmtDU.ZSTRM_SIZE).
    { right. right. exists (p, A, 128). split; [apply in_or_app; left; exact INB'| exact HDR]. }
    assert (INBLK : (exists b0, In b0 (ac_lb F ++ (p, A, 128) :: LA0) /\ blk_addr b0 <= pv /\ pv + ZdStmtDU.ZSTRM_SIZE <= blk_addr b0 + blk_size b0)
                    \/ (bv_unsigned (Z_to_bv 64 sp) <= pv /\ pv + ZdStmtDU.ZSTRM_SIZE <= ac_ab F)).
    { left. exists (p, A, 128). split; [exact INB'| exact HDR]. }
    assert (HP' : RHEAP st ((ac_lb F ++ (p, A, 128) :: LA0) ++ LBL) m) by (rewrite <- app_assoc; exact HP).
    assert (STlo' : stk psegs m (ac_lo F) (bv_unsigned (Z_to_bv 64 sp))) by (rewrite USP; exact STlo).
    assert (SPLO' : ac_lo F + ZdStmtDU.ZD_STACK_U <= bv_unsigned (Z_to_bv 64 sp)) by (rewrite USP; exact SPLO).
    assert (SPAB' : bv_unsigned (Z_to_bv 64 sp) <= ac_ab F) by (rewrite USP; exact SPAB).
    assert (SPA' : bv_unsigned (Z_to_bv 64 sp) mod 16 = 0) by (rewrite USP; exact SPA).
    (* ==== the call ==== *)
    pose proof ZD_INIT2 as INIT. unfold ZdStmtDU.deflateInit2_stmtU in INIT.
    unfold wz.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Monad.implM_mono.
    { apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RDriver_facts.implM_leaves.
      exact (INIT d st (ac_lb F ++ (p, A, 128) :: LA0) LBL m ra (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
               t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (ac_lo F) (ac_ab F) pv level wb ml st0 errv
               HP' LRL ALLOCINJ ERR AUX MEMI UR STlo' CE SPLO' SPAB' AB47 SPA' eq_refl RA2 FRM0 SCH AN0 ANT CFGB IDS ZS PV8 (proj1 PV64) RCL INBLK
               LVR WBR MLR STR). }
    cbv beta. intros [[os zr] d1] st1 ms1 [PO LEAF1]. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1 & nb & NL & -> & FRM01 & ED1 & AN1 & IDS1 & NDnb
                    & LRn & HP1 & SO1 & AEF1 & MI1 & ST1 & ERR1 & AUX1 & RP1 & RCR & OS).
    rewrite USP in ST1, RP1.
    rewrite <- app_assoc in HP1, RP1.
    (* the caller's frame, V and the band at m1 (the call wrote the head block's z_stream and the hook cells) *)
    assert (FRc1 : rw_cells psegs m1 sp frame).
    { eapply rpres_rw_cells; [exact RP1| exact FRc| left; lia| intros a Ha; apply NXs; lia]. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact RP1| exact V| left; lia| intros a Ha; apply NXs; lia]. }
    assert (BAND1 : PCONSTS_any F m1).
    { eapply (pconsts_rpresO F _ _ _ m m1); [exact BAND| exact RP1| lia| intros a Ha; apply NXs; lia| intros a Ha; apply NXs; lia| intros a Ha; apply NXs; lia]. }
    assert (STF1 : stk psegs m1 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m1 (ac_lo F) sp frame ST1 FRc1 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
    assert (PR0 : presP F (fun _ => False) m m1).
    { eapply (inflateInit2_siteF_r2_proof.presP_call0 F st (p, A, 128) LA0 LBL sp pv m m1);
        [exact HP| exact AOK| exact HL0| exact EPV'| exact HSZ| exact SPHI| exact RP1]. }
    (* the D-state after the call *)
    assert (E1 : d_h d1 = d_h d /\ d_t d1 = d_t d /\ d_blocks d1 = nb ++ d_blocks d /\ d_arena d1 = d_arena d /\ d_prog d1 = d_prog d
                 /\ d_cfg d1 = d_cfg d) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1).
    assert (REL1 : vm_rel hpP (ac_pay F) (ac_cfg F) d1 c) by (rewrite ED1; exact REL).
    assert (AN1' : 0 <= d_alloc_n d1 < 2^31) by (clear - AN0 AN1 ANT; lia).
    assert (WF1 : vm_wf d1) by (rewrite ED1; destruct WF; constructor; first [assumption| exact AN1']).
    assert (FRS : forall b0 x, In b0 (map fst nb) -> In x (d_blocks d) -> fst x <> b0).
    { intros b0 x Hb Hx E. pose proof (IDS1 b0 Hb) as Rb. destruct IDS as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    unfold deflateInit2_siteF_r2.dinit2_postF. cbv beta iota.
    destruct os as [ds|].
    + (* ======== Z_OK: the new stream pending (librepPend), its laws ======== *)
      destruct OS as (RC0 & PMd & SRd & GZ0).
      assert (ZO1 : zt_obj_ok (d_t d) (ZO_def (zr_strm zr) ds) (wb + WB_BIAS)).
      { destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp.U_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF1) as (g1 & EZL1). cbv beta in EZL1. cbn [fst] in EZL1.
        unfold zt_obj_ok, zt_slot_ok. cbn [h_p h_n]. split; [left; exact GZ0|].
        exact (A_deffInitU.def_hdr_ok_init _ _ _ _ _ _ _ _ _ _ _ _ _ EZL1). }
      pose proof (pend_close srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena F d d1 st st1 m m1 c (p, A, 128) LA0 LBL HA
                  (ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS) sp nb NL errv1
                  AOK V REL WF CH SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO EPV' HSZ SPHI RP1 MI1 STF1 SO1 BAND1 HP1 AEF1 ERR1 AUX1 V1 REL1 WF1
                  Eh1 Et1 Eb1 Ea1 Ep1 Ec1 LRn FRS eq_refl PMd (SRd HA) ZO1) as MP1.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, nb.
      split; [reflexivity|]. split; [exact FRM01|]. split; [exact RCR|]. split; [exact ED1|]. split; [exact AN1|].
      split; [exact IDS1|]. split; [exact NDnb|]. split; [exact PR0|]. split; [exact FRc1|].
      split; [exact RC0|]. split; [exact GZ0|].
      exists (librepPend srep_def srep_inf trep tfp (ZO_def (zr_strm zr) ds) pv (wb + WB_BIAS) nb). split; [| exact MP1].
      apply pend_laws_librepPend;
        first [assumption| exact PV64| (left; split; [reflexivity| exists (zr_strm zr), ds; reflexivity])].
    + (* ======== refused: no grant, the ordinary relation ======== *)
      destruct OS as (RCn & -> & -> & MSG).
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, (@nil (N * (bptr * Z))).
      split; [reflexivity|]. split; [exact FRM01|]. split; [exact RCR|]. split; [exact ED1|]. split; [exact AN1|].
      split; [exact IDS1|]. split; [exact NDnb|]. split; [exact PR0|]. split; [exact FRc1|].
      split; [exact RCn|]. split; [reflexivity|]. split; [| exact MSG].
      exact (plain_close srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena F d d1 st st1 m m1 c (p, A, 128) LA0 LBL HA
                pv sp errv1
                AOK V REL WF CH SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO EPV' HSZ SPHI RP1 MI1 STF1 SO1 BAND1 HP1 AEF1 ERR1 AUX1 V1 REL1 WF1
                Eh1 Et1 Eb1 Ea1 Ep1 Ec1).
  Qed.
End DeflateInit2SiteFProof.
