(*                      (                              , under              's tail; split       ): THE PROOF of AU_A10's
   p10cutC: from note_msg's return (target_run+0x1eb8, AU_A10_base.P10_RET_MSG) through keep(V, K_ZBUF, sc_out, produced)
   (Pf/AU_A10_walkP.au10_s9) and the arm's cursor clears (Sp/A_kcurDS KCUR) to back-from-keep (P10_RET_KEEP), then
            's E (Pf/AU_A10_cutES p10cutE_stmt). Lemma p10cutC_of : KCUR -> E -> p10cutC_stmt RESV AI glob_shzA; no Section
   hypothesis, no axiom. Form:          's p20cutC proof (Pf/AU_A20_proof f10e163c l.1509-1621) without the rih step.
   Statements: Pf/AU_A10_cutCS (mine)         , Pf/AU_A10_cutES (         )           Made by                    Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateGz ZApiMisc GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgS A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtRepLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP MsgsTopA A_kcurDS A_refileS A_refileA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2 note_siteA_r2 acct_post_r2 acct_tailK_r2
  report_siteGP_r2 note_counters_siteA_r2 deflate_push_siteA_r2 hset_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A A_ksiteA A_cstrWA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A16_proof AU_A15_hn AU_A15_exit AU_A02_proof
  AU_A26_frame AU_A13_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_base AU_A10_cutS AU_A10_walkP AU_A10_walkS5
  AU_A10_walkS5c AU_A10_walkS10 AU_A10_walkS10c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_cutCS AU_A10_cutES.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_okitA RelroCellsA A_refileIG A_wdsiteA A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflate_push_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 acct_tailK_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ArmReadA A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).

Section Tail10C.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** p10cutC from KCUR (A_kcurDS, the arm's keep + cursor clears) and E (         's AU_A10_cutES, the phase after keep) *)
  Lemma p10cutC_of
      (KCUR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_kcurDS.keep_cur_defA_stmt RESV LIBA HPA AI glob_shzA)
      (P10E : AU_A10_cutES.p10cutE_stmt RESV AI glob_shzA) :
    AU_A10_cutCS.p10cutC_stmt RESV AI glob_shzA.
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ VIM VAB AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z SPK' S232' PR78 BT17 BK17 ELA7 DSI FLB OPR ILZ zr RNG4 FPK4 m9 RCR ds' EDG e' d9 c9 PRZ9 CNS OLN OBY IB19 IB29 IB39 NTH9i Asb9 ksb9 Epi9 Hni9 CLs SCB2' PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 d10 c10 WM10 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 d11 c11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 d12 c12 PR1112 MU12 WM12 OB12 LA12 LBL12 errv12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT st13 RNG13 FPLE13 m13 d13 c13 MO13 PR1213 MU13 WM13 HP13 FP13 PSL13 PSC13 MF013 PC13 DI13 OB13 CAR913 FR13 fc13 ra13 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa22 xa25 xa28 xa29 xa30 xa31 FRM13.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ---- at note_msg's return (+0x1eb8): the invariant, the footprint, the slot's stream at d13 / c13 ---- *)
    pose proof MO13 as (_ & _ & _ & _ & SCR13 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI13 & _).
    pose proof FP13 as (FSTK13 & _ & FIMG13 & _).
    assert (PROG13 : 0 < zlength (d_prog d13))
      by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_prog _ _ _ MF013); exact PRG).
    assert (NTH13 : nthN slot (d_h d13) h_empty
                    = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}).
    { rewrite nthN_nth. unfold d13. cbn [snd].
      match goal with |- context [d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d12)] =>
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true l d12) as (_ & E3 & _) end.
      rewrite E3. exact NTH12. }
    assert (PWS13 : nthN slot (pws c13) 0 = pv) by (rewrite nthN_nth; exact PWi12).
    (* ---- sc_out's block: its bytes and cell carried m10 -> m13 (the notes' windows), then its LA12 entry ---- *)
    assert (KBY : forall (mA mB : mem), munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) mA mB ->
                  bytes_at psegs mA (B2 + 16) (to_bytes (zr_output zr)) -> bytes_at psegs mB (B2 + 16) (to_bytes (zr_output zr))).
    { intros mA mB MUab BY. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact BY| exact MUab|].
      intros i Hi. apply (OWN (B2 + 16) 16384); [clear - B2; lia| clear - B2; lia|].
      clear - Hi LOUT OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia. }
    pose proof (KBY _ _ MU13 (KBY _ _ MU12 (KBY _ _ MU11 BYO10))) as BYO13.
    assert (KSO : forall (mA mB : mem), munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) mA mB ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mA AddrAU.d_sc_out [C8 (wz (B2 + 16))] ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mB AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
    { intros mA mB MUab RC0. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ mA mB _ _ RC0 MUab).
      intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA. cbn [outside].
      clear - Hx FKL1 FKL2 LOS ALO AR SPAB AB47 VIM.
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    pose proof (KSO _ _ MU13 (KSO _ _ MU12 (KSO _ _ MU11 SO10))) as SO13.
    pose proof SCR13 as (_ & _ & _ & _ & LA013 & v1' & v2' & v3' & v4' & G1 & G2 & G3 & G4 & h1' & h2' & h3' & ELA13 & _ & SO13x & _).
    assert (IN2L13 : In (v2', G2, 16400) (ac_lb F ++ LA12 ++ LBL12)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA13; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA12 LBL12 m13 _ HP13 IN2L13)
      as (BK2y & _ & BT2y).
    unfold ab3_addr, ab3_size in BK2y, BT2y. cbn [fst snd] in BK2y, BT2y.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK2y.
    assert (EG2 : G2 = B2).
    { pose proof (inflate_push_siteA_r2_proof.rw_cells_C8_eqA _ _ _ _ _ SO13x SO13) as E. apply (f_equal bv_unsigned) in E.
      rewrite (MState.unsigned_lit (G2 + 16)) in E by (clear - BK2y BT2y AR; lia).
      rewrite (MState.unsigned_lit (B2 + 16)) in E by (clear - BK22' BT22 AR; lia). exact (proj1 (Z.add_cancel_r _ _ _) E). }
    subst G2.
    assert (FRM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m13 (ac_sp F) []).
    { destruct PSL13 as (s13 & _ & R1 & _). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1 in R1.
      rewrite ES1, Z.add_0_r in R1.
      exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m13 (ac_sp F) [] _) R1)). }
    (* ==== target_run+0x1eb8: keep(V, K_ZBUF, sc_out, produced) (au10_s9), then the four cursors (KCUR) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (AU_A10_walkP.au10_s9 FR13 fc13 _ RNG13 m13 (V_A F) (B2 + 16) (wz (zlength (zr_output zr))));
      [ clear - BK22' BT22 AR; lia
      | exact MI13
      | exact SO13
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG13| clear; lia| clear; lia]
      | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (KCUR F RNG13 d13 st13 m13 c13 LA12 LBL12 errv12 K_ZBUF (zr_output zr) (B2 + 16) (v2', B2, 16400) (ac_sp F) []
                slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) pv).
      - exact AOKs.
      - exact FP13.
      - exact MO13.
      - exact DI13.
      - exact PROG13.
      - exact PC13.
      - exact ARS.
      - exact FRM0.
      - cbn [cells_size Z.of_nat]. ring.
      - apply Z.le_refl.
      - clear - A32. Z.div_mod_to_equations. lia.
      - unfold ARM_STACK_A, KILL_STACK_A. clear - ES1. lia.
      - right. reflexivity.
      - exact OBY.
      - clear - OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia.
      - exact BYO13.
      - exact IN2L13.
      - unfold ab3_addr. cbn [fst snd]. clear - B2. lia.
      - unfold ab3_addr, ab3_size. cbn [fst snd]. clear - OLN CAPB. unfold ZIface.zlength, Prelim.zlength in *. lia.
      - vm_compute. reflexivity.
      - exact FRM13.
      - exact SLT.
      - exact NTH13.
      - exact PWS13. }
    cbv beta. intros [u14 d14] st14 RNG14 ms14 (FPLE14 & KPO).
    destruct KPO as (ra14 & tk0 & tk1 & tk2 & ak0 & ak1 & ak2 & ak3 & ak4 & ak5 & ak6 & ak7 & tk3 & tk4 & tk5 & tk6 & FR14 & fc14 & m14
                     & c14 & -> & FRM14 & MC14 & FRMN14 & PR1314 & DI14 & MF1314 & WV14 & CURW & SHC & (RPV14 & RSH14) & CLR).
    cbn [snd fst] in MC14, DI14, MF1314, CLR |- *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_KEEP) by (unfold AU_A10_base.P10_RET_KEEP; first [lia | reflexivity]).
    (* ==== back from keep (P10_RET_KEEP):          's E ==== *)
    exact (P10E F RNG d s s0 m AOK ES1 S1T c PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ VIM VAB AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4 c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz m8 MU8Z WM78 WM8Z SPK' S232' PR78 BT17 BK17 ELA7 DSI FLB OPR ILZ zr RNG4 FPK4 m9 RCR ds' EDG PRZ9 CNS OLN OBY IB19 IB29 IB39 NTH9i Asb9 ksb9 Epi9 Hni9 CLs SCB2' PC3 PCC PC9 OB9 WBR EWB RNG10 FPLE10 m10 WM10 PRA10 LA10 IB110 IB210 IB310 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPB LOUT BYO10 SO10 LA010 t1' t2' t3' t4' E1' E3' E4' BT2x BK2x ELA10 OB10 RNG11 FPLE11 m11 PR1011 MU11 WM11 PC10 PC11 OB11 DH11 NTH11 PWi11 RTI RTO RAD RDT RNG12 FPLE12 m12 PR1112 MU12 WM12 OB12 LA12 LBL12 errv12 DH12 NTH12 PWi12 As12 ns12 EPV12 SBSZ12 ma PV0' PV8' MSGN MSGT st13 RNG13 FPLE13 m13 MO13 PR1213 MU13 WM13 HP13 FP13 PSL13 PSC13 MF013 PC13 DI13 OB13 CAR913 FR13 fc13 ra13 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa22 xa25 xa28 xa29 xa30 xa31 FRM13 d14 st14 RNG14 FPLE14 ra14 tk0 tk1 tk2 ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7 tk3 tk4 tk5 tk6 FR14 fc14 m14 c14 FRM14 MC14 PR1314 DI14 MF1314 CURW SHC RPV14 RSH14 CLR).
  Qed.
End Tail10C.
