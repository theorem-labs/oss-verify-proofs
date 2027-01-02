(*                      (             , phase E of the tail;              's split       , the interface agreed with
                   ): THE CUT STATEMENT of AU_A10's tail END after keep, back from keep (target_run+0x1ecc,
   AU_A10_base.P10_RET_KEEP) to the arm post (the four cursor clears, the rc map, the clamp / the exit), as a Prop:
   p10cutE_stmt RESV AI glob_shzA.          's p10cutC (keep K_ZBUF + KCUR) ends `exact (p10cutE ..)`; the lemma is mine
   (Pf/AU_A10_cutE). FORM (               ): the PREMISES of          's p10cutC_stmt (Pf/AU_A10_cutCS md5                                 ) word for
   word and in order, then keep's post (A_kcurDS.keep_cur_defA_stmt's post, A_kcurS.keep_curA_postA:          's
   p20cutE binders d15 .. CLR, f10e163c l.1029-1038, at 14), then p20cutE's conclusion at P10_RET_KEEP (arm 10's
   registers: cutCS's state at P10_RET_MSG through au10_s9 and keep). Symbol plus offset only. Statement only. *)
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

Section Cut10E.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Definition p10cutE_stmt : Prop :=
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (AOKs : actx_siteA F),
    forall (LA : list (aptrA * Z * Z)),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list (aptrA * Z * Z)),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.img_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.img_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.img_hi <= A1),
    forall (BK2' : AddrAU.img_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : DS),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list (aptrA * Z * Z)),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 10))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 : list (aptrA * Z * Z)),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list (aptrA * Z * Z)),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7 < 7),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A10_base.P10_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (SPK' : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8)); C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S232' : rw_cells psegs mZ (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (FLB : Z_NO_FLUSH <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7 <= Z_TREES),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (zr : ZRet),
    forall (RNG4 : ExecF.footprint),
    forall (FPK4 : AFpZone.fpk (ac_L F) RNG3 RNG4),
    forall (m9 : mem),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (ds' : deflate_state),
    forall (EDG : DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t dC)) (ds_gzhead ds)) ds {| zc_input := inb; zc_avail_out := ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385; zc_strm := z |} ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7) = (ds', zr)),
    let e' : DslState.handle DslZlib.zobj := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} in
    let d9 : DS := sd_h dC (set_nthN slot (d_h dC) e') in
    let c9 : vmc := VmCells.set_h c7 (KitFacts.set_nth (N.to_nat slot) (VmCells.mv_h c7) (K_DEF, pv, Z.lor hnv DEF_USED)) in
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (CNS : -4 <= zr_consumed zr <= zlength inb),
    forall (OLN : zlength (zr_output zr) <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385),
    forall (OBY : Forall (fun b : Z => 0 <= b < 256) (zr_output zr)),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (NTH9i : nth (N.to_nat slot) (d_h d9) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (Asb9 ksb9 : Z),
    forall (Epi9 : pv = Asb9 + 16),
    forall (Hni9 : 16 + 112 <= ksb9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (SCB2' : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (PCC : d_pc dC <= d_fe dC),
    forall (PC9 : d_pc d9 <= d_fe d9),
    forall (OB9 : d_out_bytes d9 + 239 < 2 ^ 63),
    forall (WBR : - 2 ^ 31 <= WB_OF hnv < 2 ^ 31),
    forall (EWB : hnv mod 256 - 64 = WB_OF hnv),
    forall (RNG10 : ExecF.footprint),
    forall (FPLE10 : AFpZone.fpk (ac_L F) RNG4 RNG10),
    forall (m10 : mem),
    let d10 : DS := (tt, note_siteA_r2.vnote_dA true (DslBytes.s "def_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7) ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) d9).2 in
    let c10 : vmc := U_vnote.vnote_vmc 1 c9 (DslBytes.s "def_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7) ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) (U_vnote.vnote_emitted c9 (zlength (DslBytes.s "def_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7) ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl))) in
    forall (WM10 : wmono psegs m9 m10),
    forall (PRA10 : presFA AI F (winArmA F) m m10),
    forall (LA10 : list (aptrA * Z * Z)),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d10) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d10) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (IN2B : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABHeap r2; AU_A15_exit.TK.AB.ab_addr := B2; AU_A15_exit.TK.AB.ab_size := 16400 |} (A_minvA.LBa F LA2 LBL2)),
    forall (HFK2 : B2 + 16400 <= ABase.al_fake (ac_L F) \/ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= B2),
    forall (FKL1 : ABase.AIMG_HI <= ABase.al_fake (ac_L F)),
    forall (FKL2 : ABase.al_fake (ac_L F) + (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) <= ATOP),
    forall (DVB2 : B2 + 16400 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B2),
    forall (OWN : forall A k : Z, B2 <= A -> A + k <= B2 + 16400 -> forall x : Z, A <= x < A + k -> outside (note_siteA_r2.noteWA F (ac_sp F)) x),
    forall (CAPB : 0 <= ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 <= 16384),
    forall (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr)),
    forall (BYO10 : bytes_at psegs m10 (B2 + 16) (to_bytes (zr_output zr))),
    forall (SO10 : rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (LA010 : list (aptrA * Z * Z)),
    forall (t1' t2' t3' t4' : aptrA),
    forall (E1' E3' E4' : Z),
    forall (BT2x : B2 + 16400 <= ATOP),
    forall (BK2x : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (ELA10 : LA10 = LA010 ++ [(t4', E4', 32784); (t3', E3', 32784); (t2', B2, 16400); (t1', E1', 8208)]),
    forall (OB10 : d_out_bytes d10 + 239 < 2 ^ 63),
    forall (RNG11 : ExecF.footprint),
    forall (FPLE11 : AFpZone.fpk (ac_L F) RNG10 RNG11),
    forall (m11 : mem),
    let d11 : DS := (tt, report_siteGP_r2.NS.vnote_dA true (report_line (DslBytes.s "def_push") (zr_rc zr) (zr_output zr)) d10).2 in
    let c11 : vmc := U_vnote.vnote_vmc 1 c10 (report_line (DslBytes.s "def_push") (zr_rc zr) (zr_output zr)) (U_vnote.vnote_emitted c10 (zlength (report_line (DslBytes.s "def_push") (zr_rc zr) (zr_output zr)))) in
    forall (PR1011 : presFA AI F (winVA F) m10 m11),
    forall (MU11 : munch (report_siteGP_r2.NS.noteWA F (ac_sp F)) m10 m11),
    forall (WM11 : wmono psegs m10 m11),
    forall (PC10 : d_pc d10 <= d_fe d10),
    forall (PC11 : d_pc d11 <= d_fe d11),
    forall (OB11 : d_out_bytes d11 + 239 < 2 ^ 63),
    forall (DH11 : d_h d11 = d_h d9),
    forall (NTH11 : nth (N.to_nat slot) (d_h d11) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (PWi11 : nth (N.to_nat slot) (pws c11) 0 = pv),
    forall (RTI : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64),
    forall (RTO : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64),
    forall (RAD : 0 <= zs_adler (zr_strm zr) < 2 ^ 64),
    forall (RDT : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31),
    forall (RNG12 : ExecF.footprint),
    forall (FPLE12 : AFpZone.fpk (ac_L F) RNG11 RNG12),
    forall (m12 : mem),
    let d12 : DS := note_siteA_r2.vnote_dA true (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) d11 in
    let c12 : vmc := U_vnote.vnote_vmc 1 c11 (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl) (U_vnote.vnote_emitted c11 (zlength (DslBytes.s "  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ DslBytes.s " tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ DslBytes.s " adler=" ++ hex8 (zs_adler (zr_strm zr)) ++ DslBytes.s " dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl))) in
    forall (PR1112 : presFA AI F (winVA F) m11 m12),
    forall (MU12 : munch (note_siteA_r2.noteWA F (ac_sp F)) m11 m12),
    forall (WM12 : wmono psegs m11 m12),
    forall (OB12 : d_out_bytes d12 + 239 < 2 ^ 63),
    forall (LA12 LBL12 : list (aptrA * Z * Z)),
    forall (errv12 : word),
    forall (DH12 : d_h d12 = d_h d9),
    forall (NTH12 : nth (N.to_nat slot) (d_h d12) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (PWi12 : nth (N.to_nat slot) (pws c12) 0 = pv),
    forall (As12 ns12 : Z),
    forall (EPV12 : pv = As12 + 16),
    forall (SBSZ12 : 16 + 112 <= ns12),
    forall (ma : Z),
    forall (PV0' : 0 < pv),
    forall (PV8' : pv mod 8 = 0),
    forall (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0),
    forall (MSGT : zs_msg (zr_strm zr) <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m12 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))),
    forall (st13 : PStateA),
    forall (RNG13 : ExecF.footprint),
    forall (FPLE13 : AFpZone.fpk (ac_L F) RNG12 RNG13),
    forall (m13 : mem),
    let d13 : DS := (tt, note_siteA_r2.vnote_dA true (A_notemsgS.nm_lineA (zr_strm zr)) d12).2 in
    let c13 : vmc := U_vnote.vnote_vmc 1 c12 (A_notemsgS.nm_lineA (zr_strm zr)) (U_vnote.vnote_emitted c12 (zlength (A_notemsgS.nm_lineA (zr_strm zr)))) in
    forall (MO13 : A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG13 d13 st13 m13 c13 LA12 LBL12 errv12),
    forall (PR1213 : presFA AI F (winVA F) m12 m13),
    forall (MU13 : munch (note_siteA_r2.noteWA F (ac_sp F)) m12 m13),
    forall (WM13 : wmono psegs m12 m13),
    forall (HP13 : AMalloc_iface.AHEAP AI (ac_L F) RNG13 (psa_m st13) (map to_ablock (ac_lb F ++ LA12 ++ LBL12) ++ ac_fk F) m13),
    forall (FP13 : fpA F RNG13),
    forall (PSL13 : pslotsA F m13),
    forall (PSC13 : pscratchA F m13),
    forall (MF013 : ArmKit25A.mf 10 d d13),
    forall (PC13 : d_pc d13 <= d_fe d13),
    forall (DI13 : dinv d13),
    forall (OB13 : d_out_bytes d13 + 4 * 239 < 2 ^ 63),
    forall (CAR913 : forall (A : Z) (cs : list cell), ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + 536 -> rw_cells psegs m9 A cs -> rw_cells psegs m13 A cs),
    forall (FR13 : bvmap 5 word),
    forall (fc13 : bv 32),
    forall (ra13 xa5 xa6 xa7 xa10 xa11 xa12 xa13 xa14 xa15 xa16 xa17 xa22 xa25 xa28 xa29 xa30 xa31 : word),
    forall (FRM13 : frm0 fc13),
    forall (d14 : DS),
    forall (st14 : PStateA),
    forall (RNG14 : ExecF.footprint),
    forall (FPLE14 : AFpZone.fpk (ac_L F) RNG13 RNG14),
    forall (ra14 tk0 tk1 tk2 ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7 tk3 tk4 tk5 tk6 : word),
    forall (FR14 : bvmap 5 word),
    forall (fc14 : bv 32),
    forall (m14 : mem),
    forall (c14 : vmc),
    forall (FRM14 : frm0 fc14),
    forall (MC14 : MemInvAc LIBA HPA AI glob_shzA F RNG14 d14 st14 m14 c14),
    forall (PR1314 : presFA AI F (winVA F) m13 m14),
    forall (DI14 : dinv d14),
    forall (MF1314 : A_ksiteS.mfA 0 d13 d14),
    forall (CURW : exists ni ai no ao : word, LibRepA.zs_curwA m14 pv ni ai no ao),
    forall (SHC : forall k : Z, 0 <= k < 5 -> u8ro psegs m14 ((Z.shiftr (pv + 8 * k) 3) + SHB) [Z_to_bv 8 0]),
    forall (RPV14 : ExecF.rng RNG14 pv 112),
    forall (RSH14 : ExecF.rng RNG14 ((Z.shiftr pv 3) + SHB) 14),
    forall (CLR : forall m'' : mem, munch [(pv, pv + 12); (pv + 24, pv + 36)] m14 m'' -> wmono psegs m14 m'' -> mem_inv psegs m'' -> LibRepA.zs_curwA m'' pv (wz 0) (wz 0) (wz 0) (wz 0) -> MemInvAc LIBA HPA AI glob_shzA F RNG14 d14 st14 m'' c14 /\ presFA AI F (winVA F) m13 m''),
    ExecF.evtF psegs RNG14
      (fun ms' : machine_state =>
         ImplA.implMDA RNG14 (accountD (Z.of_N 10) (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR) d14) st14
           (fun (r : unit * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) =>
              AFpZone.fpk (ac_L F) RNG RNG' /\ arm_postA LIBA HPA AI glob_shzA F 10%N d m (wz (ac_gp F)) (wz RATP_A) s0 r s' RNG' ms'0) ms')
      (MS (mkR ra14 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) tk0 tk1 tk2 s0 (wz (ac_sp F)) ak0 ak1 ak2 ak3 ak4 ak5 ak6 ak7
               (wz pv) (wz AU_A10_base.P10_SCO_BASE) (wz (zlength (zr_output zr))) (wz ((Z.shiftr (pv + 24) 3) + SHB)) xa22
               (wz (shadow_of (ac_fr F))) (wz (zr_rc zr)) xa25 (wz (V_A F)) (wz (V_A F + 576)) tk3 tk4 tk5 tk6)
          FR14 (wz AU_A10_base.P10_RET_KEEP) fc14 None m14 (seg_rom psegs)).
End Cut10E.
