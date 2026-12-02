(*                      (row AU_A10,              ;                     piece (b), the core tail, is              's): THE
   CUT STATEMENT of AU_A10 (arm 10, def_push, of target_run on the AU image, r2 ASAN+UBSAN pin 82286177) at the CALL to
   deflate (target_run+0x1df4, pc = AddrAU.f_deflate, ra = Pf.AU_A10_base.P10_RET_DEFLATE = target_run+0x1df8), as a Prop:
   p10cutD_stmt RESV AI glob_shzA. My head (entry .. the jal deflate; Pf/AU_A10_proof) ends `exact (p10cutD ..)`; the tail
   lemma p10cutD : p10cutD_stmt RESV AI glob_shzA (the deflate site, dsl_hset, note, report, note_counters, note_msg, keep +
   the cursor clears, the rc map, the clamp / accounting) is the helper's.
   FORM: the PREMISES are          's p20cutD's (published Pf/AU_A20_proof          l.3358-3581, the cut at the call to
   inflate: the arm_stmtA facts, want's ed.3 post, the 360 store, stage SC_IN, the three dsl_u8, the cursor stores and the
   parked words at ac_sp F + 136 .. + 176 / + 232, which arm 10 makes at the same frame slots), made by                  with
   ONLY these changes: (ist : inflate_state) -> (ds : deflate_state); the three slot premises K_INF / ZO_inf z ist -> K_DEF /
   ZO_def z ds; H360's op word 20 -> 10; FLR / KF's flush byte mod 5 -> mod 7 over Pf.AU_A10_base.P10_FLUSHES (arm 10's
   flushes table, d_switch__table__target_run). The CONCLUSION is arm 10's: the machine state at the jal deflate (my walk
   au10_c3a / c3b / c4: s2 = a0 = pv, s3 = cap, s4 = the table entry, s5 = shadow(pv + 24), s6 = |inb|, s8 = the second byte,
   s9 = a1 = flush, s7 / s10 / s11 as arm_regsA) and the rest of ZArmsGen.op_def_push_r2 after hd_get (deflate_gm, hstore
   K_DEF (hn | DEF_USED), note, report, note_counters, note_msg, keep K_ZBUF produced, the result), then accountD 10 and
   arm_postA at 10, as p20cutD's.
   EDITION 2 (                , the head's first build over     ): MF2 is `A_ksiteS.mfA 6 d d2` (was p20cutD's mfA 1):
   want_def ED.3's post (want_def_siteA_r2 wdA_postA3) gives mfA 6, want_inf's gives mfA 1. Nothing else changed; the head's
         (every other argument as stated, MF2 a hole) passed. Edition 1          is in my attic.
   Symbol plus offset only. Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateGz ZApiMisc GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A15_exit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_base.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).

Section Cut10.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the proof state at the jal deflate (p20cutD's premises, arm 10's substitutions; see the header) *)
  Definition p10cutD_stmt : Prop :=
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
    forall (ROOM0 : arm_room d),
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
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (U2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F))),
    forall (U1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (VIM : AddrAU.img_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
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
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (MF2 : A_ksiteS.mfA 6 d d2),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HC2 : rw_cells psegs m2 (ac_sp F + 504) [C8 w2]),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list (aptrA * Z * Z)),
    forall (HP2 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (map to_ablock (ac_lb F ++ LA2 ++ LBL2) ++ ac_fk F) m2),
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
    forall (IN2L2 : In (r2, B2, 16400) (ac_lb F ++ LA2 ++ LBL2)),
    forall (BK12 : AddrAU.img_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.img_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.img_hi <= B1),
    forall (BK22' : AddrAU.img_hi <= B2),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + 360, ac_sp F + 360 + 8)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 10))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (y0 y1 y2 b6 b7 y3 y4 y5 y6 : word),
    forall (FR3 : bvmap 5 word),
    forall (fc3 : bv 32),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (FRM3 : frm0 fc3),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (MF23 : A_ksiteS.mfA 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (IBY : Forall (fun b : Z => 0 <= b < 256) inb),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (FP3 : fpA F RNG3),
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
    forall (MC7 : MemInvAc LIBA HPA AI glob_shzA F RNG3 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 st2 m7 c7),
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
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
    forall (KHC : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (PSL7 : pslotsA F m7),
    forall (PSC7 : pscratchA F m7),
    forall (PRA7 : presFA AI F (winArmA F) m m7),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 LBL7 : list (aptrA * Z * Z)),
    forall (errv7 : word),
    forall (MO7 : A_minvA.MemInvAo LIBA HPA AI glob_shzA F RNG3 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 st2 m7 c7 LA7 LBL7 errv7),
    forall (SCR7 : scratch_okA m7 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 LA7),
    forall (HP7 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m st2) (map to_ablock (ac_lb F ++ LA7 ++ LBL7) ++ ac_fk F) m7),
    forall (HA7 : Z -> option Z),
    forall (LX7 : LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m7 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 (pws c7) LA7 LBL7 HA7),
    forall (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (RT7 : RtCellsA.rt_cellsA m7),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (psb : aptrA),
    forall (Asb ksb : Z),
    forall (Hbi : In (psb, Asb, ksb) (A_hsiteS.pay_arenaA LA7)),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (HbL : In (psb, Asb, ksb) (ac_lb F ++ LA7 ++ LBL7)),
    forall (BKs : AddrAU.img_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (SI7 : rw_cells psegs m7 AddrAU.d_sc_in [C8 (wz (B1 + 16))]),
    forall (SO7' : rw_cells psegs m7 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (IL : Z.of_nat (length inb) <= 8192),
    forall (BY7 : bytes_at psegs m7 (B1 + 16) (to_bytes inb)),
    forall (FLR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7 < 7),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A10_base.P10_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7)) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (MUz : munch [(pv, pv + 12); (pv + 24, pv + 36); (ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m7 mZ),
    forall (WMz : wmono psegs m7 mZ),
    forall (MIz : mem_inv psegs mZ),
    forall (C0' : rw_cells psegs mZ pv [C8 (wz (B1 + 16)); Cells.C4 (wz (zlength inb))]),
    forall (C24' : rw_cells psegs mZ (pv + 24) [C8 (wz (B2 + 16)); Cells.C4 (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385))]),
    forall (SPK' : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8)); C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S232' : rw_cells psegs mZ (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (y12 y13 y14 y15 : word),
    ExecF.evtF psegs RNG3
      (fun ms' : machine_state =>
         ImplA.implMDA RNG3
           ((let '(ds', zr) :=
              DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2)) (ds_gzhead ds)) ds
                {| zc_input := inb;
                   zc_avail_out := ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385;
                   zc_strm := z |}
                ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7) in
            ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hnv DEF_USED);;;
            znote psa_so set_so_psa
              (DslBytes.s "def_push wb=" ++ sdecZ (WB_OF hnv)
               ++ DslBytes.s " flush=" ++ sdecZ ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7)
               ++ DslBytes.s " in=" ++ udecZ (zlength inb)
               ++ DslBytes.s " cap=" ++ udecZ (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385)
               ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl);;;
            zreport psa_so set_so_psa (DslBytes.s "def_push") (zr_rc zr) (zr_output zr);;;
            ZArmsGen.note_counters psa_so set_so_psa (zr_strm zr);;;
            ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;;
            ZArmsD.keepD (amallocD RESV) afreeD K_ZBUF (zr_output zr);;;
            ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR))
              (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2) st2
           (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) =>
              ImplA.implMDA RNG' (accountD (Z.of_N 10) r.1 r.2) s'
                (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) =>
                   AFpZone.fpk (ac_L F) RNG RNG'0
                   /\ arm_postA LIBA HPA AI glob_shzA F 10%N d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'1) ms'0) ms')
      (MS (mkR (wz AU_A10_base.P10_RET_DEFLATE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y0 y1 y2 s0 (wz (ac_sp F))
               (wz pv) (wz ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7)) y12 y13 y14 y15 b6 b7
               (wz pv)
               (wz (((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385))
               (wz (AU_A10_base.P10_FLUSHES + 4 * ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7)))
               (wz ((Z.shiftr (pv + 24) 3) + SHB))
               (wz (zlength inb))
               (wz (shadow_of (ac_fr F)))
               (wz (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1)
               (wz ((A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7))
               (wz (V_A F)) (wz (V_A F + 576)) y3 y4 y5 y6)
          FR3 (wz AddrAU.f_deflate) fc3 None mZ (seg_rom psegs)).
End Cut10.
