(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDeflCvSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompPf8A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrLitPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSysA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require FsKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf8A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf10A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStrCntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf6A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf11A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Module MemFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation gzc_any := GzCompPfA.gzc_any.
#[local] Abbreviation munch := MemFrame.munch.
#[local] Abbreviation wmono := MemFrame.wmono.
#[local] Abbreviation WDA := TrampSysStmt2SA.WRITE_DEPTH_A.
#[local] Abbreviation lsan_cnt := StrErrorStmtSA.lsan_cnt.
#[local] Abbreviation PLAN_TABA := (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
#[local] Abbreviation SYS_ENDA := (TrampSysStmt.SYS_END AddrAS.d_fabsent).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation astateA := AsanCtrl.astate.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := ABase.alayout.
#[local] Abbreviation ablock := ABase.ablock.
#[local] Abbreviation PStateA := ModelA.PStateA.
#[local] Abbreviation FRAME_A := GzWriteDSA.GZCOMP_FRAME_A.
#[local] Abbreviation ab3_addr := LibBlkMapA.ab3_addr.
#[local] Abbreviation ab3_size := LibBlkMapA.ab3_size.
#[local] Abbreviation zexitP := ZliftSKitP.zexit.
#[local] Abbreviation gs0S := ZHooksS.gs0.
#[local] Abbreviation in_addr ia g := (GzStateP.gz_ptr_val ia (gz_next_in g)).
#[local] Abbreviation wnxM := GzCompModelL.wnx.
#[local] Abbreviation wnoM := GzCompModelL.wno.
#[local] Abbreviation wsrcM := GzCompModelL.wsrc.
#[local] Abbreviation ghostM := ZHooksS.gs0.
#[local] Abbreviation inblkA X LB LBL :=
  (forall a, X a -> exists k, In k (LB ++ LBL) /\ ab3_addr k <= a < ab3_addr k + ab3_size k).
#[local] Abbreviation wstA ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 xn nout t3 t4 t5 t6 F pc fc m p ea :=
  (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1))
     (wz (shadow_of p + 3)) (wz (2 ^ 31)) (wz xn) (wz nout) (wz (p + 160)) (wz (2 ^ 31 - 1)) (wz (p + 8))
     (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F pc fc m).
#[local] Abbreviation wslotsA m sp p ea :=
  (rw_cells psegsAS m (sp - 240) [C8 (wz (Z.land ea 7 + 3))] /\ rw_cells psegsAS m (sp - 120) [C8 (wz (shadow_of p + 9))]
   /\ rw_cells psegsAS m (sp - 112) [C8 (wz (p + 76))] /\ rw_cells psegsAS m (sp - 128) [C8 (wz (p + 28))]).
#[local] Abbreviation eslotsA m sp p flush ret :=
  (rw_cells psegsAS m (sp - 160) [C8 (wz p)] /\ rw_cells psegsAS m (sp - 224) [C8 (wz (shadow_of p + 13))]
   /\ rw_cells psegsAS m (sp - 216) [C8 (wz (shadow_of p + 13))] /\ rw_cells psegsAS m (sp - 144) [C8 (wz flush)]
   /\ rw_cells psegsAS m (sp - 136) [C8 (wz ret)] /\ rw_cells psegsAS m (sp - 248) [C8 (wz (p + 104))]
   /\ rw_cells psegsAS m (sp - 232) [C8 (wz (p + 108))]).

Section Compression.
  Context {rc : runConstT}.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable LOCPS : Z.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  Variables (DEFLATE_STK_A DRESET_STK_A : Z).
  Hypothesis DEFL_FIT : 0 <= DEFLATE_STK_A <= DEFL_DEPTH_A.
  Hypothesis DRST_FIT : 0 <= DRESET_STK_A <= DEFL_DEPTH_A.
  Variables (CD CT : Z).
  Hypothesis CD_GE : GzWriteSA.GZCOMP_NOREC_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                       MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A <= CD.
  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L5 : @GzCallA.GZA_APRES_STK rc psegsAS apresS.
  Hypothesis X_OFFH : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_OFFL : GzCallA.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis LP_APRES : GzCallA.GZA_LOCPIN_APRES psegsAS apresS RATPA LOCPS.
  Hypothesis LP0_APRES : LocPin0InstSA.GZA_LOCPIN0_APRES psegsAS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallA.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis T_SCHED : GzCallA.GZA_SCHED_T sched_rep.
  Hypothesis SW_AHEAP : @GzCallA.GZA_AHEAP_SWR rc psegsAS AHEAPS errno_addrA sys_fpA RATPA.
  Hypothesis SW_RAUXV : @GzCallA.GZA_RAUXV_SWR rc psegsAS AHEAPS rauxv_okA errno_addrA sys_fpA RATPA.
  Hypothesis SW_SCHED : @GzCallA.GZA_SCHED_SWR rc psegsAS AHEAPS sched_rep errno_addrA sys_fpA RATPA.
  Hypothesis SW_RT : @GzCallA.GZA_RT_SWR rc psegsAS AHEAPS errno_addrA sys_fpA RATPA rt_cellsS.
  Hypothesis SW_GLOB : @GzCallA.GZA_GLOB_SWR rc psegsAS AHEAPS errno_addrA sys_fpA RATPA glob_shzS.
  Hypothesis SW_STKSH : @GzCallA.GZA_STKSH_SWR rc psegsAS AHEAPS errno_addrA sys_fpA RATPA.
  Hypothesis I_IMEM : GzCallA.GZA_AHEAP_IMEM AHEAPS.
  Hypothesis S_WIN : GzCallA.GZA_SYS_WIN AddrAS.img_lo AddrAS.img_hi AddrAS.d_fabsent glob_shzS.
  Hypothesis H_RTCELLS : GzCallA.GZA_RT_CELLS rt_cellsS.
  Hypothesis H_SYSC : forall (m : mem) (s : SysState.sysS),
    sys_cellsA m s <-> TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent m s.
  Hypothesis H_EADDR : forall tp : word, errno_addrA tp = bv_unsigned tp + (-164).
  Hypothesis E_SHZ : GzCallA.GZA_ERRNO_SHZ psegsAS errno_addrA RATPA glob_shzS.
  Hypothesis E_AMEM : GzCallA.GZA_ERRNO_AMEM errno_addrA RATPA.
  Hypothesis H_ERRPLACE : AddrAS.img_lo <= errno_addrA (Z_to_bv 64 RATPA)
    /\ errno_addrA (Z_to_bv 64 RATPA) + 4 <= AddrAS.img_hi
    /\ errno_addrA (Z_to_bv 64 RATPA) mod 4 = 0.
  Hypothesis O_SH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis TSW_FIT : TrampSysStmt2SA.WRITE_DEPTH_A <= TSWRITE_DEPTH_A.
  Hypothesis STR_FIT : StrErrorStmtSA.STRERROR_DEPTH_A <= STRERR_DEPTH_A.
  Hypothesis H_SYSSHZ0 : forall m : mem, glob_shzS m ->
    ShadowA.shz0 psegsAS m (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
      (TrampSysStmt.SYS_END AddrAS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
  Hypothesis H_WRITE : TrampSysStmt2SA.tramp_sys_writeSA_stmt.
  Hypothesis H_TP_BIND : RATPA = ABase.ATP.
  Hypothesis H_LOC_BIND : LOCPS = AciLocaleSA.LOCP_SA.
  Hypothesis S_FPR : GzCallA.GZA_SYS_FP_RANGE AddrAS.d_fabsent sys_fpA.
  Hypothesis E_SAPART : TrampSysStmt.SYS_END AddrAS.d_fabsent <= errno_addrA (Z_to_bv 64 RATPA)
    \/ errno_addrA (Z_to_bv 64 RATPA) + 4 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent.
  Hypothesis H_RTPROJ : forall L R a bs m, AHEAPS L R a bs m -> rt_cellsS m ->
    StrErrorStmtSA.strerror_cellsSA m (wz RATPA) (wz 0) /\
    rw_cells psegsAS m AddrAS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)].
  Hypothesis H_STRPLACE : bv_unsigned (Z_to_bv 64 RATPA) + 20 <= AddrAS.img_hi
    /\ AddrAS.img_lo <= LOCPS + 40 /\ LOCPS + 48 <= AddrAS.img_hi.
  Hypothesis H_STRCNT : GzStrCntA.GZA_STRCNT_KEEP psegsAS AHEAPS apresS sched_rep rauxv_okA sys_cellsA RATPA
                          rt_cellsS glob_shzS.
  Hypothesis H_ABOVE : GzCallA.GZA_AHEAP_ABOVE_IMG AddrAS.img_hi AHEAPS.

Lemma gzca_wnext_storeA :
    forall (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA) (L : alayout) (RNG RNG2 : footprint)
           (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell)
           (m2 m3 : mem) (d2 : DSA),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B RNG2 ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP ->
      rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) ->
      MemFrame.munch [(p + 8, p + 16)] m2 m3 -> MemFrame.wmono psegsAS m2 m3 -> mem_inv psegsAS m3 ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 /\
      rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame /\ stk psegsAS m3 lo (bv_unsigned sp - FRAME_A).
  Proof.
    intros ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p frame m2 m3 d2
           PRE0 RP XIN XSB P0 PB FR FRS STk MU WM MI3.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    assert (CDF : 288 + 4176 <= CD).
    { first [ pose proof CD_GE as H; pose proof TSW_FIT as H2;
              unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
                     GzWriteSA.GZCOMP_CALLEES_A in H;
              unfold TrampSysStmt2SA.WRITE_DEPTH_A,
                     TrampSysStmt.WRITE_DEPTH,
                     TrampSysStmt2SA.SYS_ICPT_STK,
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in H2;
              unfold GzWriteDSA.GZCOMP_FRAME_A in H; lia ]. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by lia.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
     
    set (Wb := map (fun i => (p + 8 + Z.of_nat i, p + 8 + Z.of_nat i + 1)) (seq 0 8)).
    assert (INS : forall (W : list (Z * Z)) a n, (exists iv, In iv W /\ fst iv <= a /\ a + n <= snd iv) ->
                    MemFrame.inside W a n).
    { first [ induction W as [| [l h] W IH]; cbn; intros a n (iv & Hi & H1 & H2); [destruct Hi |];
              destruct Hi as [Hi | Hi]; [subst iv; left; cbn in *; lia | right; apply IH; exists iv; auto] ]. }
    assert (MUb : MemFrame.munch Wb m2 m3).
    { first [ intros x Hx; apply MU; cbn [MemFrame.outside]; split; [| exact I];
              intros Hr; apply (MemFrame.inside_not_outside Wb (bv_unsigned x) 1 (bv_unsigned x));
              [| lia | exact Hx];
              apply INS; exists (p + 8 + Z.of_nat (Z.to_nat (bv_unsigned x - (p + 8))),
                                 p + 8 + Z.of_nat (Z.to_nat (bv_unsigned x - (p + 8))) + 1);
              split; [| cbn; lia];
              unfold Wb; apply (in_map (fun i => (p + 8 + Z.of_nat i, p + 8 + Z.of_nat i + 1)));
              apply in_seq; lia ]. }
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (WOKb : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL FK) lo SP Wb).
    { first [ unfold GzCallA.gz_wr_okA; apply Forall_forall; intros iv Hiv; unfold Wb in Hiv;
              apply in_map_iff in Hiv; destruct Hiv as (i & <- & Hi); apply in_seq in Hi;
              right; cbn [fst snd]; apply BOK; lia ]. }
    assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                    (forall a, fst iv <= a < snd iv -> X a \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                         Wb).
    { first [ apply Forall_forall; intros iv Hiv; unfold Wb in Hiv;
              apply in_map_iff in Hiv; destruct Hiv as (i & <- & Hi); apply in_seq in Hi;
              right; cbn [fst snd]; intros a Ha; left; apply XSB; lia ]. }
    assert (BLW : forall b, In b (GzCallA.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
    destruct (W_STKSH L RNG2 _ _ m2 m3 lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM WOKb) as (K1 & K2).
    split; [| split].
    - first [ split; [| split; [exact XP | split; [exact ND | exact IDS]]];
              split; [exact FPK |]; split; [exact MI3 |];
              split; [apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo SP STK2 MU WM);
                      cbn; lia |];
              split; [exact (W_RAUXV L RNG2 _ _ m2 m3 lo SP Wb B RX2 AH2 P9 S47 P5 MUb WM WOKb) |];
              split; [exact (W_AHEAP L RNG2 _ _ m2 m3 lo SP Wb AH2 P9 S47 MUb WM WOKb) |];
              split; [exact LR2 |];
              split; [apply (A_TRANS _ SP _ m0 m2 m3);
                      [ apply (A_MONO _ SP SP _ _ m0 m2 AP2 (Z.le_refl _)); intros a [[H | []] | H]; [left; exact H | right; exact H]
                      | exact (W_APRES _ lo SP _ Wb m2 m3 LA BLW MUb WM WXb) ] |];
              split; [exact (W_SYS L RNG2 _ _ m2 m3 lo SP Wb _ SC2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact (W_ERRNO L RNG2 _ _ m2 m3 lo SP Wb tp _ EC2 AH2 P9 S47 X1 MUb WM WOKb) |];
              split; [exact (W_SCHED L RNG2 _ _ m2 m3 lo SP Wb d2 SR2 AH2 P9 S47 MUb WM WOKb) |];
              split; [intros k Hk; destruct (KP2 k Hk) as [H | H];
                      [left; exact H | right; intros a Ha; destruct (H a Ha) as [H' | []]; exact H'] |];
              split; [exact (W_RT L RNG2 _ _ m2 m3 lo SP Wb RT2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact (W_GLOB L RNG2 _ _ m2 m3 lo SP Wb GL2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact K1 | exact K2] ].
    - first [ apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ frame FR MU WM);
              rewrite FRS; cbn; lia ].
    - first [ apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo (SP - 288) STk MU WM);
              cbn; lia ].
  Qed.

   
  Lemma gzca_hstoreA :
    forall (ra sp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA) (L : alayout) (RNG RNG2 : footprint)
           (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell)
           (m2 m3 : mem) (d2 : DSA),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m2 LBL fc B RNG2 ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP ->
      rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) ->
      MemFrame.munch [(p + 8, p + 172)] m2 m3 -> MemFrame.wmono psegsAS m2 m3 -> mem_inv psegsAS m3 ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc B RNG2 /\
      rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame /\ stk psegsAS m3 lo (bv_unsigned sp - FRAME_A).
  Proof.
    intros ra sp tp fc0 fc m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p frame m2 m3 d2
           PRE0 RP XIN XSB P0 PB FR FRS STk MU WM MI3.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    assert (CDF : 288 + 4176 <= CD).
    { first [ pose proof CD_GE as H; pose proof TSW_FIT as H2;
              unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
                     GzWriteSA.GZCOMP_CALLEES_A in H;
              unfold TrampSysStmt2SA.WRITE_DEPTH_A,
                     TrampSysStmt.WRITE_DEPTH,
                     TrampSysStmt2SA.SYS_ICPT_STK,
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in H2;
              unfold GzWriteDSA.GZCOMP_FRAME_A in H; lia ]. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by lia.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    set (Wb := map (fun i => (p + 8 + Z.of_nat i, p + 8 + Z.of_nat i + 1)) (seq 0 164)).
    assert (INS : forall (W : list (Z * Z)) a n, (exists iv, In iv W /\ fst iv <= a /\ a + n <= snd iv) ->
                    MemFrame.inside W a n).
    { first [ induction W as [| [l h] W IH]; cbn; intros a n (iv & Hi & H1 & H2); [destruct Hi |];
              destruct Hi as [Hi | Hi]; [subst iv; left; cbn in *; lia | right; apply IH; exists iv; auto] ]. }
    assert (MUb : MemFrame.munch Wb m2 m3).
    { first [ intros x Hx; apply MU; cbn [MemFrame.outside]; split; [| exact I];
              intros Hr; apply (MemFrame.inside_not_outside Wb (bv_unsigned x) 1 (bv_unsigned x));
              [| lia | exact Hx];
              apply INS; exists (p + 8 + Z.of_nat (Z.to_nat (bv_unsigned x - (p + 8))),
                                 p + 8 + Z.of_nat (Z.to_nat (bv_unsigned x - (p + 8))) + 1);
              split; [| cbn; lia];
              unfold Wb; apply (in_map (fun i => (p + 8 + Z.of_nat i, p + 8 + Z.of_nat i + 1)));
              apply in_seq; lia ]. }
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (WOKb : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL FK) lo SP Wb).
    { first [ unfold GzCallA.gz_wr_okA; apply Forall_forall; intros iv Hiv; unfold Wb in Hiv;
              apply in_map_iff in Hiv; destruct Hiv as (i & <- & Hi); apply in_seq in Hi;
              right; cbn [fst snd]; apply BOK; lia ]. }
    assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                    (forall a, fst iv <= a < snd iv -> X a \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                         Wb).
    { first [ apply Forall_forall; intros iv Hiv; unfold Wb in Hiv;
              apply in_map_iff in Hiv; destruct Hiv as (i & <- & Hi); apply in_seq in Hi;
              right; cbn [fst snd]; intros a Ha; left; apply XSB; lia ]. }
    assert (BLW : forall b, In b (GzCallA.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
    destruct (W_STKSH L RNG2 _ _ m2 m3 lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM WOKb) as (K1 & K2).
    split; [| split].
    - first [ split; [| split; [exact XP | split; [exact ND | exact IDS]]];
              split; [exact FPK |]; split; [exact MI3 |];
              split; [apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo SP STK2 MU WM);
                      cbn; lia |];
              split; [exact (W_RAUXV L RNG2 _ _ m2 m3 lo SP Wb B RX2 AH2 P9 S47 P5 MUb WM WOKb) |];
              split; [exact (W_AHEAP L RNG2 _ _ m2 m3 lo SP Wb AH2 P9 S47 MUb WM WOKb) |];
              split; [exact LR2 |];
              split; [exact (A_TRANS _ SP _ m0 m2 m3 AP2 (W_APRES _ lo SP _ Wb m2 m3 LA BLW MUb WM WXb)) |];
              split; [exact (W_SYS L RNG2 _ _ m2 m3 lo SP Wb _ SC2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact (W_ERRNO L RNG2 _ _ m2 m3 lo SP Wb tp _ EC2 AH2 P9 S47 X1 MUb WM WOKb) |];
              split; [exact (W_SCHED L RNG2 _ _ m2 m3 lo SP Wb d2 SR2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact KP2 |];
              split; [exact (W_RT L RNG2 _ _ m2 m3 lo SP Wb RT2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact (W_GLOB L RNG2 _ _ m2 m3 lo SP Wb GL2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact K1 | exact K2] ].
    - first [ apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ frame FR MU WM);
              rewrite FRS; cbn; lia ].
    - first [ apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo (SP - 288) STk MU WM);
              cbn; lia ].
  Qed.

   
  Lemma gzca_hstore2A :
    forall (ra sp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA) (L : alayout) (RNG RNG2 : footprint)
           (LB LBL LBL1 : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell)
           (m2 m3 : mem) (d2 : DSA) (st2 : PStateA),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st2 d2 m2 LBL1 fc B RNG2 ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      (forall a, p <= a < p + 248 -> exists k, In k (LB ++ LBL1) /\ ab3_addr k <= a < ab3_addr k + ab3_size k) ->
      0 < p -> p + 248 <= ATOP ->
      rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) ->
      MemFrame.munch [(p + 8, p + 172)] m2 m3 -> MemFrame.wmono psegsAS m2 m3 -> mem_inv psegsAS m3 ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st2 d2 m3 LBL1 fc B RNG2 /\
      rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame /\ stk psegsAS m3 lo (bv_unsigned sp - FRAME_A).
  Proof.
    intros ra sp tp fc0 fc m0 st0 d0 L RNG RNG2 LB LBL LBL1 FK lo B X p frame m2 m3 d2 st2
           PRE0 RP XIN XSB HB1 P0 PB FR FRS STk MU WM MI3.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    assert (CDF : 288 + 4176 <= CD).
    { first [ pose proof CD_GE as H; pose proof TSW_FIT as H2;
              unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
                     GzWriteSA.GZCOMP_CALLEES_A in H;
              unfold TrampSysStmt2SA.WRITE_DEPTH_A,
                     TrampSysStmt.WRITE_DEPTH,
                     TrampSysStmt2SA.SYS_ICPT_STK,
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in H2;
              unfold GzWriteDSA.GZCOMP_FRAME_A in H; lia ]. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by lia.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    set (Wb := map (fun i => (p + 8 + Z.of_nat i, p + 8 + Z.of_nat i + 1)) (seq 0 164)).
    assert (INS : forall (W : list (Z * Z)) a n, (exists iv, In iv W /\ fst iv <= a /\ a + n <= snd iv) ->
                    MemFrame.inside W a n).
    { first [ induction W as [| [l h] W IH]; cbn; intros a n (iv & Hi & H1 & H2); [destruct Hi |];
              destruct Hi as [Hi | Hi]; [subst iv; left; cbn in *; lia | right; apply IH; exists iv; auto] ]. }
    assert (MUb : MemFrame.munch Wb m2 m3).
    { first [ intros x Hx; apply MU; cbn [MemFrame.outside]; split; [| exact I];
              intros Hr; apply (MemFrame.inside_not_outside Wb (bv_unsigned x) 1 (bv_unsigned x));
              [| lia | exact Hx];
              apply INS; exists (p + 8 + Z.of_nat (Z.to_nat (bv_unsigned x - (p + 8))),
                                 p + 8 + Z.of_nat (Z.to_nat (bv_unsigned x - (p + 8))) + 1);
              split; [| cbn; lia];
              unfold Wb; apply (in_map (fun i => (p + 8 + Z.of_nat i, p + 8 + Z.of_nat i + 1)));
              apply in_seq; lia ]. }
     
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL1 FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (HB1 a Ha) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (WOKb : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL1 FK) lo SP Wb).
    { first [ unfold GzCallA.gz_wr_okA; apply Forall_forall; intros iv Hiv; unfold Wb in Hiv;
              apply in_map_iff in Hiv; destruct Hiv as (i & <- & Hi); apply in_seq in Hi;
              right; cbn [fst snd]; apply BOK; lia ]. }
    assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                    (forall a, fst iv <= a < snd iv -> X a \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                         Wb).
    { first [ apply Forall_forall; intros iv Hiv; unfold Wb in Hiv;
              apply in_map_iff in Hiv; destruct Hiv as (i & <- & Hi); apply in_seq in Hi;
              right; cbn [fst snd]; intros a Ha; left; apply XSB; lia ]. }
     
    assert (BLW : forall b, In b (GzCallA.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb)))).
    destruct (W_STKSH L RNG2 _ _ m2 m3 lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM WOKb) as (K1 & K2).
    split; [| split].
    - first [ split; [| split; [exact XP | split; [exact ND | exact IDS]]];
              split; [exact FPK |]; split; [exact MI3 |];
              split; [apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo SP STK2 MU WM);
                      cbn; lia |];
              split; [exact (W_RAUXV L RNG2 _ _ m2 m3 lo SP Wb B RX2 AH2 P9 S47 P5 MUb WM WOKb) |];
              split; [exact (W_AHEAP L RNG2 _ _ m2 m3 lo SP Wb AH2 P9 S47 MUb WM WOKb) |];
              split; [exact LR2 |];
              split; [exact (A_TRANS _ SP _ m0 m2 m3 AP2 (W_APRES _ lo SP _ Wb m2 m3 LA BLW MUb WM WXb)) |];
              split; [exact (W_SYS L RNG2 _ _ m2 m3 lo SP Wb _ SC2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact (W_ERRNO L RNG2 _ _ m2 m3 lo SP Wb tp _ EC2 AH2 P9 S47 X1 MUb WM WOKb) |];
              split; [exact (W_SCHED L RNG2 _ _ m2 m3 lo SP Wb d2 SR2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact KP2 |];
              split; [exact (W_RT L RNG2 _ _ m2 m3 lo SP Wb RT2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact (W_GLOB L RNG2 _ _ m2 m3 lo SP Wb GL2 AH2 P9 S47 MUb WM WOKb) |];
              split; [exact K1 | exact K2] ].
    - first [ apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ frame FR MU WM);
              rewrite FRS; cbn; lia ].
    - first [ apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo (SP - 288) STk MU WM);
              cbn; lia ].
  Qed.

  

  Lemma gzca_wafter_moreA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNG2 : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p XN NO r : Z) (frame : list cell) (m2 : mem) (d2 : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B RNG2 ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> gz_blkA m2 p -> gz_fpA RNG2 p ->
      0 <= r < 2 ^ 31 -> 0 <= XN -> XN + r < NO -> NO <= ATOP ->
      rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAS m2 ->
      wslotsA m2 (bv_unsigned sp) p (errno_addrA tp) ->
      rw_cells psegsAS m2 (p + 8) [C8 (wz XN)] -> rw_cells psegsAS m2 (p + 160) [C8 (wz NO)] ->
      TrampSysStmt2SA.buf_asanA m2 RNG2 XN (NO - XN) ->
      (forall (m3 : mem) (y10 y11 : word),
         MemFrame.munch [(p + 8, p + 16)] m2 m3 -> MemFrame.wmono psegsAS m2 m3 -> mem_inv psegsAS m3 -> gz_blkA m3 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 ->
         rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAS m3 lo (bv_unsigned sp - FRAME_A) ->
         wslotsA m3 (bv_unsigned sp) p (errno_addrA tp) ->
         rw_cells psegsAS m3 (p + 8) [C8 (wz (XN + r))] -> rw_cells psegsAS m3 (p + 160) [C8 (wz NO)] ->
         TrampSysStmt2SA.buf_asanA m3 RNG2 (XN + r) (NO - XN - r) ->
         evtF psegsAS RNG2 Q
           (wstA x1 (bv_unsigned sp) gp tp t0 t1 t2 s1 y10 y11 a2 a3 a4 a5 a6 a7 (XN + r) NO t3 t4 t5 t6 F GZC_1000 fc0
              m3 p (errno_addrA tp))) ->
      evtF psegsAS RNG2 Q
        (wstA x1 (bv_unsigned sp) gp tp t0 t1 t2 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 XN NO t3 t4 t5 t6 F GZC_1080 fc0 m2 p
           (errno_addrA tp)).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p XN NO r frame m2 d2 F
           x1 gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
           PRE0 RP XIN XSB P0 PB GB GF RR XN0 XNL NOA FR FRS STk MI WSL C8x C160 BA K.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    assert (RIMG : rng RNG2 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    apply (GzCompPf8A.gzc_p1080A RNG2 Q p r XN NO SP m2 F fc0
             x1 gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 3)) (wz XN) (wz NO)
             (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) t3 t4 t5 t6
             RIMG MI P0 GB GF C8x XN0 ltac:(lia) C160 ltac:(lia) ltac:(right; lia)).
    { intros E. exfalso. lia. }
    intros _ m3 MU3 WM3 MI3 GB3 C8' C160'. split; [| intros E; exfalso; lia]. intros _ y10 y11.
     
    destruct (gzca_wnext_storeA ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p frame m2 m3 d2
                PRE0 RP XIN XSB P0 PB FR FRS STk MU3 WM3 MI3) as (RP3 & FR3 & ST3).
    assert (CS8 : forall w : word, Z.of_nat (cells_size [C8 w]) = 8).
    { first [ intros; reflexivity | fail ]. }
    destruct WSL as (C240 & C120 & C112 & C128).
    assert (WSL3 : wslotsA m3 SP p (errno_addrA tp)).
    { first [ split; [| split; [| split]];
              [ apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C240 MU3 WM3)
              | apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C120 MU3 WM3)
              | apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C112 MU3 WM3)
              | apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C128 MU3 WM3) ];
              rewrite CS8; cbn [MemFrame.disjoint_from];
              destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD);
              pose proof CD_GE as H;
              unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
                     GzWriteSA.GZCOMP_CALLEES_A,
                     GzWriteDSA.GZCOMP_FRAME_A in H;
              repeat split; lia ]. }
     
    assert (BASUB : forall (m : mem) (RNG' : footprint) (P n P' n' : Z),
              TrampSysStmt2SA.buf_asanA m RNG' P n ->
              0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
              TrampSysStmt2SA.buf_asanA m RNG' P' n').
    { first [ intros m RNG' P n P' n' H HP H1 H2 H3;
              destruct (Z.eq_dec n' 0) as [E|E]; [left; exact E|];
              destruct H as [H0 | (SZ & AW & WS & RG)]; [exfalso; lia|];
              right; split; [| split; [| split]];
              [ exact (A_uwbodyFS.shz_sub m P n P' n' SZ HP H1 ltac:(lia) H3)
              | exact (A_uwbodyFS.asan_win_sub m P n P' n' AW H1 H2 H3)
              | exact (A_uwbodyFS.win_shad_rng_sub RNG' P n P' n' WS HP H1 H2 H3)
              | exact (ExecF.rng_sub RNG' P n P' n' RG H1 H3) ] ]. }
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (BA3 : TrampSysStmt2SA.buf_asanA m3 RNG2 (XN + r) (NO - XN - r)).
    { try (let v47 := eval vm_compute in (2 ^ 47) in change (2 ^ 47) with v47 in * ).
      try (let v64 := eval vm_compute in (2 ^ 64) in change (2 ^ 64) with v64 in * ).
      first [
        pose proof (BASUB m2 RNG2 XN (NO - XN) (XN + r) (NO - XN - r) BA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BS;
        destruct BS as [E | (SZ & AW & WS & RG)]; [left; exact E |]; right;
        assert (AW' := AW); destruct AW' as (AM & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW);
        split; [| split; [| split; [exact WS | exact RG]]];
        [ destruct SZ as (rr & RL & U); exists rr; split; [exact RL |];
          unfold Arr.u8ro, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at in *;
          destruct U as (U0 & U1 & U2); split; [exact U0 |]; split; [exact U1 |];
          intros i Hi; rewrite <- (U2 i Hi); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd;
          unfold LayoutA.amem_rng,
                 LayoutA.HIGHMEM_LO in AM;
          unfold ShadowA.SHB in AM;
          assert (LEN : (length (ShadowA.shz_bytes (XN + r) (NO - XN - r) rr)
                         <= ShadowA.nshz (XN + r) (NO - XN - r))%nat)
            by (unfold ShadowA.shz_bytes; rewrite length_app, repeat_length; cbn [length];
                unfold ShadowA.nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                assert ((XN + r) / 8 <= (XN + r + (NO - XN - r) - 1) / 8) by (apply Z.div_le_mono; lia); lia);
          assert (HI : Z.of_nat i <= (XN + r + (NO - XN - r) - 1) / 8 - (XN + r) / 8)
            by (unfold ShadowA.nshz in LEN; rewrite !Z.shiftr_div_pow2 in LEN by lia;
                change (2 ^ 3) with 8 in LEN; lia);
          set (x := ShadowA.shadow_of (XN + r) + Z.of_nat i) in *;
          set (y := 8 * ((XN + r) / 8 + Z.of_nat i));
          assert (YX : ShadowA.shadow_of y = x)
            by (unfold x, y, ShadowA.shadow_of; rewrite !Z.shiftr_div_pow2 by lia;
                change (2 ^ 3) with 8; rewrite Z.mul_comm, Z.div_mul by lia; lia);
          assert (YR : 0 <= y < 2 ^ 47)
            by (assert ((XN + r + (NO - XN - r) - 1) / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia);
                assert (0 <= (XN + r) / 8) by (apply Z.div_pos; lia); unfold y; lia);
          assert (XR : 0 <= x < 2 ^ 64)
            by (rewrite <- YX; unfold ShadowA.shadow_of,
                                       ShadowA.SHB;
                rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                assert (0 <= y / 8 <= 2 ^ 44) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia); lia);
          assert (NOTW : ~ (p + 8 <= x < p + 16))
            by (intros Hx; destruct (BOK x ltac:(lia)) as (k & Hk & Hr);
                apply (O_SH L RNG2 _ _ m2 k y AH2 Hk YR); rewrite YX; lia);
          rewrite (MU3 (wa x)); [reflexivity |];
          rewrite wa_unsigned by lia;
          cbn [MemFrame.outside];
          split; [lia | exact I]
        | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win;
          split; [exact AM |]; split; [exact AN |]; exists RLO, RHI;
          split; [exact R1 |]; split; [exact R2 |]; split; [exact R3 |]; split; [exact R4 |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *;
          destruct SW as (W0 & W1 & W2); split; [exact W0 |]; split; [exact W1 |];
          intros k Hk; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs in *; apply WM3; exact (W2 k Hk) ] ]. }
    first [ exact (K m3 y10 y11 MU3 WM3 MI3 GB3 RP3 FR3 ST3 WSL3 C8' C160' BA3) ].
  Qed.

  

  Lemma gzca_wafter_doneA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNG2 : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p XN NO r ao : Z) (frame : list cell) (m2 : mem) (d2 : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B RNG2 ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> gz_blkA m2 p -> gz_fpA RNG2 p ->
      0 <= r < 2 ^ 31 -> 0 <= XN -> XN + r = NO -> NO <= ATOP -> - 2 ^ 31 <= ao < 2 ^ 31 ->
      rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAS m2 ->
      wslotsA m2 (bv_unsigned sp) p (errno_addrA tp) ->
      rw_cells psegsAS m2 (p + 8) [C8 (wz XN)] -> rw_cells psegsAS m2 (p + 160) [C8 (wz NO)] ->
      rw_cells psegsAS m2 (p + 168) [C4 (wz ao)] ->
      (forall (m3 : mem) (y10 y11 : word),
         MemFrame.munch [(p + 8, p + 16)] m2 m3 -> MemFrame.wmono psegsAS m2 m3 -> mem_inv psegsAS m3 -> gz_blkA m3 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 ->
         rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAS m3 lo (bv_unsigned sp - FRAME_A) ->
         wslotsA m3 (bv_unsigned sp) p (errno_addrA tp) ->
         rw_cells psegsAS m3 (p + 8) [C8 (wz NO)] -> rw_cells psegsAS m3 (p + 160) [C8 (wz NO)] ->
         rw_cells psegsAS m3 (p + 168) [C4 (wz ao)] ->
         evtF psegsAS RNG2 Q
           (wstA x1 (bv_unsigned sp) gp tp t0 t1 t2 s1 y10 y11 a2 a3 a4 a5 a6 a7 NO NO t3 t4 t5 t6 F GZC_1168 fc0 m3 p
              (errno_addrA tp))) ->
      evtF psegsAS RNG2 Q
        (wstA x1 (bv_unsigned sp) gp tp t0 t1 t2 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 XN NO t3 t4 t5 t6 F GZC_1080 fc0 m2 p
           (errno_addrA tp)).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p XN NO r ao frame m2 d2 F
           x1 gp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
           PRE0 RP XIN XSB P0 PB GB GF RR XN0 XNE NOA AOR FR FRS STk MI WSL C8x C160 C168 K.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    assert (RIMG : rng RNG2 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    apply (GzCompPf8A.gzc_p1080A RNG2 Q p r XN NO SP m2 F fc0
             x1 gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 3)) (wz XN) (wz NO)
             (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) t3 t4 t5 t6
             RIMG MI P0 GB GF C8x XN0 ltac:(lia) C160 ltac:(lia) ltac:(right; lia)).
    { intros E. exfalso. lia. }
    intros _ m3 MU3 WM3 MI3 GB3 C8' C160'. split; [intros E; exfalso; lia |]. intros _ y10 y11.
    destruct (gzca_wnext_storeA ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p frame m2 m3 d2
                PRE0 RP XIN XSB P0 PB FR FRS STk MU3 WM3 MI3) as (RP3 & FR3 & ST3).
    assert (CS8 : forall w : word, Z.of_nat (cells_size [C8 w]) = 8).
    { first [ intros; reflexivity | fail ]. }
    assert (CS4 : forall w : word, Z.of_nat (cells_size [C4 w]) = 4).
    { first [ intros; reflexivity | fail ]. }
    destruct WSL as (C240 & C120 & C112 & C128).
    assert (WSL3 : wslotsA m3 SP p (errno_addrA tp)).
    { first [ split; [| split; [| split]];
              [ apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C240 MU3 WM3)
              | apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C120 MU3 WM3)
              | apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C112 MU3 WM3)
              | apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C128 MU3 WM3) ];
              rewrite CS8; cbn [MemFrame.disjoint_from];
              destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD);
              pose proof CD_GE as H;
              unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
                     GzWriteSA.GZCOMP_CALLEES_A,
                     GzWriteDSA.GZCOMP_FRAME_A in H;
              repeat split; lia ]. }
    assert (C168' : rw_cells psegsAS m3 (p + 168) [C4 (wz ao)]).
    { first [ apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C168 MU3 WM3);
              rewrite CS4; cbn [MemFrame.disjoint_from]; split; [lia | exact I] ]. }
    assert (C8n : rw_cells psegsAS m3 (p + 8) [C8 (wz NO)]) by (rewrite <- XNE; exact C8').
     
    replace (XN + r) with NO in * by lia.
    first [ exact (K m3 y10 y11 MU3 WM3 MI3 GB3 RP3 FR3 ST3 WSL3 C8n C160' C168') ].
  Qed.

  

End Compression.
