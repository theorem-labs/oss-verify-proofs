(*                       FUNEXT-FREE twin of      's                                                 (md5         ), same theorem
   statement, same Section hypotheses. The ONLY edit: pend_laws_librepPend is               's twin (same statement; its kill
   lemmas transport the grants by           's ArmI/ZKillPendT, no functional_extensionality). The original text follows. *)
(*                          (                        ): PROOF of the r2 UBSan creating call site du/inflateInit2_siteF_r2
   (               d57d26e0) at the DU librepP / hpP, the zlib contract a premise (    b). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.inflateInit2_siteF_r2_proof (       ). The DU relabel of         's plain
   proof (                     ; its header follows): DU modules, HookU.hook_X, ZiStmtDU.{inflateInit2_stmtU, ZI_STACK_U, ..},
   DU pactx_ok (6 conjuncts), DU frame values (V 504; bands C 48, A 96, B 152) and DU pconsts_rpresO's three bands, by
                                           *)
(*                     (                     , sites/inflateInit2_siteF_r2.TAKEN;                     ,              ): PROOF of
   the r2 creating call site inflateInit2_siteF_r2 (                                     ,                      ) at the
   librepP / hpP instance, the zlib contract a premise (   ). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.
   inflateInit2_siteF_r2_proof (   ). 11-15 model: w2 D17b/DP/Sp/A_wantinfOT.v want_inf_tailO l.154-269 (the init call, the
   leaf facts, A_pendCP.pend_close); the refused branch by A_pendCP.plain_close. Section hypotheses: the 11-15 WiTailO ones
   that the init and pend_laws_librepPend use (srep_*_frame, srep_*_map, trep_frame, trep_fp, trep_arena, ZI_INIT2,
   AM_KILL_DEFX, AM_KILL_INFX; TW is not used). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier InflateCarReq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepQ.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_supd PA_hnO A_closeXP A_hputLP A_pendCP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepGrant_r2 PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require inflateInit2_siteF_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require A_hputLPT.   (*            the funext-free pend_laws_librepPend *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the z_stream at a 128-byte head block's payload lies inside the block *)
Lemma hd_strm_range : forall A : Z, A <= A + 16 /\ A + 16 + 112 <= A + 128.
Proof. intros A. lia. Qed.

Section Pres0.
  Context {rc : runConstT}.

  (** an allocating call made at [sp <= SPF] that wrote only the head block's z_stream and the hook cells leaves every
      client address of [presP] with the EMPTY window (the V window included: the call's sp is at or below SPF) *)
  Lemma presP_call0 : forall F st (blk : block) LA0 LBL sp pv m m',
    RHEAP st (ac_lb F ++ (blk :: LA0) ++ LBL) m -> pactx_ok F -> (3 <= length LA0)%nat ->
    pv = blk_addr blk + 16 -> 16 + 112 <= blk_size blk -> sp <= ac_sp F ->
    rpres (ac_lb F ++ (blk :: LA0) ++ LBL) sp (fun a => (pv <= a < pv + 112) \/ HookU.hook_X a) m m' ->
    presP F (fun _ => False) m m'.
  Proof.
    intros F st blk LA0 LBL sp pv m m' HP AOK HL Epv Hsz SPS PR a Ha HC.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    assert (PR' : rpres (ac_lb F ++ (blk :: LA0) ++ LBL) (ac_sp F) (lupXH (ac_lo F) (ac_sp F) (fun a => pv <= a < pv + 112)) m m')
      by (eapply rpres_call_up; [exact SPS| exact PR]).
    assert (XLH : libdom (blk :: LA0) LBL (fun a => pv <= a < pv + 112)) by (eapply head_libdom; [exact HL| exact Epv| exact Hsz]).
    unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 _]|[HC|[HC NU]]].
    - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
      apply PR; [exact Ha| left; lia|]. intros [X|X]; [lia| pose proof (hook_X_img a X) as (_ & _ & HI); lia].
    - destruct HC as (b & Hb & Hr). exact (pl_blkLBX (ac_lo F) (ac_sp F) _ st (ac_lb F) (blk :: LA0) LBL m m' HP XLH CE LOSP PR' b a Hb Hr).
    - apply (pl_imgX (ac_lo F) (ac_sp F) _ st (ac_lb F) (blk :: LA0) LBL m m' HP XLH CE LOSP PR'); [lia| lia| |].
      + intros R. apply NU. right. left. exact R.
      + intros HX. apply NU. left. unfold HookU.hook_X, PAEF_BLOCK in HX. lia.
  Qed.
End Pres0.

Section InflateInit2SiteFProof.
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
  Hypothesis ZI_INIT2 : ZiStmtDU.inflateInit2_stmtU srep_inf.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.

  (** inflateInit2_siteF_r2: inflateInit2_ at a 16-aligned sp <= SPF with the caller's frame [sp, SPF) *)
  Theorem inflateInit2_siteF_r2_proof : inflateInit2_siteF_r2.inflateInit2_siteF_r2_stmt LIB hpP.
  Proof.
    unfold inflateInit2_siteF_r2.inflateInit2_siteF_r2_stmt. intros until fc.
    intros AOK MG DI SPA SPLO SPHI FRc FSZ SCH AN0 ANT CFGB IDS EAR EPV ZS WBR RA2 FRM0 EA0 EA1 EA2 EA3. subst a0 a1 a2 a3.
    pose proof MG as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LRG & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LRG as (p & A & n & LA0 & b & -> & Eab & Ehb & Etb & Ebb & (HA & LXb)).
    assert (LX0 : LIBX m d (pws c) LA0 LBL HA) by (eapply lrx_vm; [exact LXb| exact Ehb| exact Etb| exact Ebb]).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in ALO, AAB.
    assert (PVO : P_V_OFF = 504) by reflexivity. assert (PBO : P_BAND_OFF = 96) by reflexivity.
    assert (PBCO : P_BANDC_OFF = 48) by reflexivity. assert (PBBO : P_BANDB_OFF = 152) by reflexivity.
    assert (ZSP : ZiStmtDU.ZI_STACK_U = 16384) by reflexivity. assert (ZT1 : ZiStmtDU.ZI_TICKS = 1) by reflexivity.
    (* the head block = the grant (the arena's head of size 128) *)
    destruct EAR as (p0 & tl & EAR). rewrite Eab in EAR. injection EAR as Ep0 En Etl. subst p0 n tl.
    pose proof CH as CH0. rewrite Eab in CH0. cbn [arena_chain] in CH0. destruct CH0 as (_ & _ & EA & A0 & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    cbn [blk_addr blk_size fst snd] in G1, G2, G3, G4, G5.
    pose proof (LibRepP.lux_lbl_rel LX0) as LRL. pose proof (LibRepP.lux_la3 LX0) as HL0.
    assert (EPV' : pv = A + 16) by (rewrite EPV, EA; reflexivity).
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    assert (NXs : forall a, ac_lo F <= a -> ~ ((pv <= a < pv + 112) \/ HookU.hook_X a)).
    { intros a Ha [X|X]; [lia| pose proof (hook_X_img a X) as (_ & _ & HI); lia]. }
    (* the call's premises, one fact each (     no sentence over 2 s) *)
    assert (SP64 : 0 <= sp < 2^64) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; exact SP64).
    assert (SPAB : sp <= ac_ab F) by lia.
    assert (PV8 : pv mod 8 = 0) by (rewrite EPV'; clear - G2; Z.div_mod_to_equations; lia).
    assert (PV64 : 0 < pv < 2^64) by lia.
    assert (PVAB : pv + ZiStmtDU.ZSTRM_SIZE' <= ac_ab F) by (unfold ZiStmtDU.ZSTRM_SIZE'; lia).
    assert (HSZ : 16 + 112 <= blk_size (p, A, 128)) by (cbn [blk_size fst snd]; apply Z.leb_le; reflexivity).
    assert (INBLK : (exists b0, In b0 ((ac_lb F ++ (p, A, 128) :: LA0) ++ LBL) /\ blk_addr b0 <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= blk_addr b0 + blk_size b0)
                    \/ (bv_unsigned (Z_to_bv 64 sp) <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= ac_ab F)).
    { left. exists (p, A, 128). split; [apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
      cbn [blk_addr blk_size fst snd]. unfold ZiStmtDU.ZSTRM_SIZE'. rewrite EPV'. exact (hd_strm_range A). }
    assert (HP' : RHEAP st ((ac_lb F ++ (p, A, 128) :: LA0) ++ LBL) m) by (rewrite <- app_assoc; exact HP).
    assert (STlo' : stk psegs m (ac_lo F) (bv_unsigned (Z_to_bv 64 sp))) by (rewrite USP; exact STlo).
    assert (SPLO' : ac_lo F + ZiStmtDU.ZI_STACK_U <= bv_unsigned (Z_to_bv 64 sp)) by (rewrite USP; exact SPLO).
    assert (SPAB' : bv_unsigned (Z_to_bv 64 sp) <= ac_ab F) by (rewrite USP; exact SPAB).
    assert (SPA' : bv_unsigned (Z_to_bv 64 sp) mod 16 = 0) by (rewrite USP; exact SPA).
    (* ==== the call ==== *)
    pose proof ZI_INIT2 as INIT. unfold ZiStmtDU.inflateInit2_stmtU in INIT.
    unfold wz.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec.Monad.implM_mono.
    { apply RDriver_facts.implM_leaves.
      exact (INIT d st (ac_lb F ++ (p, A, 128) :: LA0) LBL HA m ra (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
               t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc (ac_lo F) (ac_ab F) pv wb errv
               HP' LRL ALLOCINJ ERR AUX MEMI STlo' CE SPLO' SPAB' AB47 SPA' eq_refl RA2 FRM0 SCH AN0 ANT CFGB IDS ZS PV8 (proj1 PV64) INBLK PVAB WBR). }
    cbv beta. intros [[os zr] d1] st1 ms1 [PO LEAF1]. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & errv1 & nb & NL & -> & FRM01 & ED1 & AN1 & IDS1 & NDnb
                    & LRn & HP1 & SO1 & AEF1 & MI1 & ST1 & ERR1 & AUX1 & RP1 & RCR & OS).
    rewrite unsigned_lit in ST1, RP1 by lia.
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
    { eapply (presP_call0 F st (p, A, 128) LA0 LBL sp pv m m1);
        [exact HP| exact AOK| exact HL0| exact EPV'| cbn [blk_addr blk_size fst snd]; lia| exact SPHI| exact RP1]. }
    (* the D-state after the call *)
    assert (E1 : d_h d1 = d_h d /\ d_t d1 = d_t d /\ d_blocks d1 = nb ++ d_blocks d /\ d_arena d1 = d_arena d /\ d_prog d1 = d_prog d
                 /\ d_cfg d1 = d_cfg d) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1).
    assert (REL1 : vm_rel hpP (ac_pay F) (ac_cfg F) d1 c) by (rewrite ED1; exact REL).
    assert (WF1 : vm_wf d1) by (rewrite ED1; destruct WF; constructor; cbn; try assumption; lia).
    assert (FRS : forall b0 x, In b0 (map fst nb) -> In x (d_blocks d) -> fst x <> b0).
    { intros b0 x Hb Hx E. pose proof (IDS1 b0 Hb) as Rb. destruct IDS as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    unfold inflateInit2_siteF_r2.iinit_postF. cbv beta iota.
    destruct os as [ist|].
    + (* ======== Z_OK: the new stream pending (librepPend), its laws ======== *)
      destruct OS as (RC0 & PMd & SRd & HZ0).
      assert (CARi : InflateCarDef.CAR ist).
      { destruct (U_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF1) as (g1 & EZL1). cbv beta in EZL1. cbn [fst] in EZL1.
        eapply InflateCarrier.car_init2; [| exact EZL1]; reflexivity. }
      assert (CQi : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq ist).
      { destruct (U_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF1) as (g1 & EZL1). cbv beta in EZL1. cbn [fst] in EZL1.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.ZtKeepQ.iinit2_carq _ _ _ _ _ _ _ _ _ EZL1). }
      assert (CWi : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist).
      { destruct (U_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF1) as (g1 & EZL1). cbv beta in EZL1. cbn [fst] in EZL1.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.ZtKeepQ.iinit2_carw _ _ _ _ _ _ _ _ _ EZL1). }
      assert (ZO1 : zt_obj_ok (d_t d) (ZO_inf (zr_strm zr) ist) (wb + WB_BIAS)).
      { unfold zt_obj_ok, zt_slot_ok. cbn [h_p]. split; [left; exact HZ0| exact (conj CARi (conj CQi CWi))]. }
      pose proof (pend_close srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena F d d1 st st1 m m1 c (p, A, 128) LA0 LBL HA
                  (ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS) sp nb NL errv1
                  AOK V REL WF CH SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO EPV' HSZ SPHI RP1 MI1 STF1 SO1 BAND1 HP1 AEF1 ERR1 AUX1 V1 REL1 WF1
                  Eh1 Et1 Eb1 Ea1 Ep1 Ec1 LRn FRS eq_refl PMd SRd ZO1) as MP1.
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, nb.
      split; [reflexivity|]. split; [exact FRM01|]. split; [exact RCR|]. split; [exact ED1|]. split; [exact AN1|].
      split; [exact IDS1|]. split; [exact NDnb|]. split; [exact PR0|]. split; [exact FRc1|].
      split; [exact RC0|]. split; [exact HZ0|].
      exists (librepPend srep_def srep_inf trep tfp (ZO_inf (zr_strm zr) ist) pv (wb + WB_BIAS) nb). split; [| exact MP1].
      apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI.A_hputLPT.pend_laws_librepPend;
        first [assumption| exact PV64| (right; split; [reflexivity| exists (zr_strm zr), ist; reflexivity])| (intros ? ? E; discriminate E)].
    + (* ======== refused: no grant, the ordinary relation ======== *)
      destruct OS as (RCn & -> & -> & ZS1 & MSG).
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1, (@nil (N * (bptr * Z))).
      split; [reflexivity|]. split; [exact FRM01|]. split; [exact RCR|]. split; [exact ED1|]. split; [exact AN1|].
      split; [exact IDS1|]. split; [exact NDnb|]. split; [exact PR0|]. split; [exact FRc1|].
      split; [exact RCn|]. split; [reflexivity|]. split; [| exact MSG].
      exact (plain_close srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena F d d1 st st1 m m1 c (p, A, 128) LA0 LBL HA
                pv sp errv1
                AOK V REL WF CH SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO EPV' HSZ SPHI RP1 MI1 STF1 SO1 BAND1 HP1 AEF1 ERR1 AUX1 V1 REL1 WF1
                Eh1 Et1 Eb1 Ea1 Ep1 Ec1).
  Qed.
End InflateInit2SiteFProof.
