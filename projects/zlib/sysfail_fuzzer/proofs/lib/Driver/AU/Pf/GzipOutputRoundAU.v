(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOutputCallAU.
 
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDeflCvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPf8AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrLitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSysAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require FsKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf7AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf5AU GzCompPf8AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf6AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Module MemFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F pc fc m := (GzCompPfAU.gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 s8 t3 t4 t5 t6 F pc fc m).
#[local] Abbreviation munch := MemFrame.munch.
#[local] Abbreviation wmono := MemFrame.wmono.
#[local] Abbreviation WDA := TrampSysStmt2SAU.WRITE_DEPTH_A.
#[local] Abbreviation lsan_cnt := StrErrorStmtSAU.lsan_cnt.
#[local] Abbreviation PLAN_TABA := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
#[local] Abbreviation SYS_ENDA := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation astateA := AsanCtrl.astate.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := ABase.alayout.
#[local] Abbreviation ablock := ABase.ablock.
#[local] Abbreviation PStateA := ModelA.PStateA.
#[local] Abbreviation FRAME_A := GzWriteDSAU.GZCOMP_FRAME_AU.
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
#[local] Abbreviation wst_entryA s10 ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 xn nout t3 t4 t5 t6 F pc fc m p ea :=
  (GzCompPfAU.gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 a0 a1 a2 a3 a4 a5 a6 a7
     (wz (2 ^ 31)) (wz SHB) (wz nout) (wz xn) (wz (shadow_of p + 3)) (wz (shadow_of p + 20))
     (wz (p + 8)) (wz (p + 160)) s10 (wz ea) t3 t4 t5 t6 F pc fc m).
#[local] Abbreviation wstA ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 xn nout t3 t4 t5 t6 F pc fc m p ea :=
  (wst_entryA (wz (shadow_of ea)) ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 xn nout t3 t4 t5 t6 F pc fc m p ea).
#[local] Abbreviation wslotsA m sp p ea :=
  (rw_cells psegsAUS m (sp - 136) [C8 (wz (2 ^ 31 - 1))] /\ rw_cells psegsAUS m (sp - 120) [C8 (wz (shadow_of p + 9))]
   /\ rw_cells psegsAUS m (sp - 112) [C8 (wz (p + 76))] /\ rw_cells psegsAUS m (sp - 128) [C8 (wz (p + 28))]).
#[local] Abbreviation eslotsA m sp p flush ret :=
  (rw_cells psegsAUS m (sp - 160) [C8 (wz p)] /\ rw_cells psegsAUS m (sp - 224) [C8 (wz (shadow_of p + 13))]
   /\ rw_cells psegsAUS m (sp - 216) [C8 (wz (shadow_of p + 13))] /\ rw_cells psegsAUS m (sp - 144) [C8 (wz flush)]
   /\ rw_cells psegsAUS m (sp - 136) [C8 (wz ret)] /\ rw_cells psegsAUS m (sp - 248) [C8 (wz (p + 104))]
   /\ rw_cells psegsAUS m (sp - 232) [C8 (wz (p + 108))]).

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
  Hypothesis CD_GE : GzWriteSAU.GZCOMP_NOREC_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                       MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A <= CD.
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis X_OFFH : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_OFFL : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis LP_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP0_APRES : LocPin0InstSAU.GZA_LOCPIN0_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis T_SCHED : GzCallAU.GZA_SCHED_T sched_rep.
  Hypothesis SW_AHEAP : @GzCallAU.GZA_AHEAP_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA.
  Hypothesis SW_RAUXV : @GzCallAU.GZA_RAUXV_SWR rc psegsAUS AHEAPS rauxv_okA errno_addrA sys_fpA RATPA.
  Hypothesis SW_SCHED : @GzCallAU.GZA_SCHED_SWR rc psegsAUS AHEAPS sched_rep errno_addrA sys_fpA RATPA.
  Hypothesis SW_RT : @GzCallAU.GZA_RT_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA rt_cellsS.
  Hypothesis SW_GLOB : @GzCallAU.GZA_GLOB_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA glob_shzS.
  Hypothesis SW_STKSH : @GzCallAU.GZA_STKSH_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA.
  Hypothesis I_IMEM : GzCallAU.GZA_AHEAP_IMEM AHEAPS.
  Hypothesis S_WIN : GzCallAU.GZA_SYS_WIN AddrAUS.img_lo AddrAUS.img_hi AddrAUS.d_fabsent glob_shzS.
  Hypothesis H_RTCELLS : GzCallAU.GZA_RT_CELLS rt_cellsS.
  Hypothesis H_SYSC : forall (m : mem) (s : SysState.sysS),
    sys_cellsA m s <-> TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m s.
  Hypothesis H_EADDR : forall tp : word, errno_addrA tp = bv_unsigned tp + (-164).
  Hypothesis E_SHZ : GzCallAU.GZA_ERRNO_SHZ psegsAUS errno_addrA RATPA glob_shzS.
  Hypothesis E_AMEM : GzCallAU.GZA_ERRNO_AMEM errno_addrA RATPA.
  Hypothesis H_ERRPLACE : AddrAUS.img_lo <= errno_addrA (Z_to_bv 64 RATPA)
    /\ errno_addrA (Z_to_bv 64 RATPA) + 4 <= AddrAUS.img_hi
    /\ errno_addrA (Z_to_bv 64 RATPA) mod 4 = 0.
  Hypothesis O_SH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis TSW_FIT : TrampSysStmt2SAU.WRITE_DEPTH_A <= TSWRITE_DEPTH_A.
  Hypothesis H_SYSSHZ0 : forall m : mem, glob_shzS m ->
    ShadowA.shz0 psegsAUS m (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
  Hypothesis H_WRITE : TrampSysStmt2SAU.tramp_sys_writeSAU_stmt.
  Hypothesis H_TP_BIND : RATPA = ABase.ATP.
  Hypothesis H_LOC_BIND : LOCPS = AciLocaleSAU.LOCP_SAU.
  Hypothesis S_FPR : GzCallAU.GZA_SYS_FP_RANGE AddrAUS.d_fabsent sys_fpA.
  Hypothesis E_SAPART : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= errno_addrA (Z_to_bv 64 RATPA)
    \/ errno_addrA (Z_to_bv 64 RATPA) + 4 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent.


Lemma gzca_wstep_callA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNGk : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p XN NO fd : Z) (ag : word) (bs : list Z) (frame : list cell) (mk : mem) (dk : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 incoming_s10 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 dk mk LBL fc0 B RNGk ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP -> gz_blkA mk p -> gz_fpA RNGk p ->
      0 < XN -> XN < NO -> NO <= ATOP -> -2 ^ 31 <= fd < 2 ^ 31 ->
      (forall a, XN <= a < NO -> ~ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a) ->
      (NO <= lo \/ bv_unsigned sp <= XN) -> (NO <= p \/ p + 248 <= XN) ->
      length bs = Z.to_nat (NO - XN) -> Forall (fun b => 0 <= b < 256) bs ->
      rw_cells psegsAUS mk (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAUS mk lo (bv_unsigned sp - FRAME_A) -> wslotsA mk (bv_unsigned sp) p (errno_addrA tp) ->
      rw_cells psegsAUS mk (p + 8) [C8 (wz XN)] -> rw_cells psegsAUS mk (p + 160) [C8 (wz NO)] ->
      rw_cells psegsAUS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsAUS mk (p + 76) [C4 ag] ->
      bytes_at psegsAUS mk XN (map (Z_to_bv 8) bs) ->
      TrampSysStmt2SAU.buf_asanA mk RNGk XN (NO - XN) ->
      (forall (r e' : Z) (s' : SysState.sysS) (m2 : mem)
              (y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (GzWrite_m.zfirst (Z.min (NO - XN) GzWrite_m.WMAX) bs)
           (Prelim.zlength (GzWrite_m.zfirst (Z.min (NO - XN) GzWrite_m.WMAX) bs)) false = (r, e', s') ->
         call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0
           (zexitP (ZHooksS.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk)
           m2 LBL fc0 B RNGk ->
         rw_cells psegsAUS m2 (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS m2 lo (bv_unsigned sp - FRAME_A) ->
         wslotsA m2 (bv_unsigned sp) p (errno_addrA tp) ->
         mem_inv psegsAUS m2 -> MemFrame.wmono psegsAUS mk m2 -> gz_blkA m2 p ->
         rw_cells psegsAUS m2 (p + 8) [C8 (wz XN)] -> rw_cells psegsAUS m2 (p + 160) [C8 (wz NO)] ->
         rw_cells psegsAUS m2 (p + 28) [C4 (wz fd)] -> rw_cells psegsAUS m2 (p + 76) [C4 (wz 0)] ->
         bytes_at psegsAUS m2 XN (map (Z_to_bv 8) bs) ->
         TrampSysStmt2SAU.buf_asanA m2 RNGk XN (NO - XN) ->
         (forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> m2 x = mk x) ->
         evtF psegsAUS RNGk Q
           (wstA (wz GZC_1148) (bv_unsigned sp) gp tp y0 y1 y2 s1 (wz r) y11 y12 y13 y14 y15 y16 y17 XN NO
              y28 y29 y30 y31 F GZC_1148 fc0 m2 p (errno_addrA tp))) ->
      evtF psegsAUS RNGk Q
        (wst_entryA incoming_s10 x1 (bv_unsigned sp) gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 XN NO t3 t4 t5 t6 F GZC_1060 fc0 mk p
           (errno_addrA tp)).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p NI NO fd ag bs frame mk dk F
           x1 gp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 incoming_s10
           PRE0 RP XIN XSB SCH CFG ALN P0 PB GB GF NI0 XNL NOA FDR NXS HPOS HPOSP BSL BSR FR FRS STk WSL0 C8x C160 C28 C76
           BAT BA K.
     
    set (av := NO - NI) in *.
    assert (AVP : 0 < av) by (unfold av; lia).
    destruct WSL0 as (C136 & C120 & C112 & C128).
    

    assert (BSUB : forall (mm : mem) (RR : footprint) (PP nn PP' nn' : Z),
      TrampSysStmt2SAU.buf_asanA mm RR PP nn ->
      0 <= PP -> PP <= PP' -> 0 <= nn' -> PP' + nn' <= PP + nn ->
      TrampSysStmt2SAU.buf_asanA mm RR PP' nn').
    { first [ intros mm RR PP nn PP' nn' HB HP H1 H2 H3;
              destruct (Z.eq_dec nn' 0) as [E | E]; [left; exact E |];
              destruct HB as [H0 | (SZ & AW & WS & RG)]; [exfalso; lia |];
              right; split; [| split; [| split]];
              [ exact (A_uwbodyFS.shz_sub mm PP nn PP' nn' SZ HP H1 ltac:(lia) H3)
              | exact (A_uwbodyFS.asan_win_sub mm PP nn PP' nn' AW H1 H2 H3)
              | exact (A_uwbodyFS.win_shad_rng_sub RR PP nn PP' nn' WS HP H1 H2 H3)
              | exact (ExecF.rng_sub RR PP nn PP' nn' RG H1 H3) ] ]. }
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
     
    assert (CDF : 272 + 4176 <= CD).
    { pose proof CD_GE as H. pose proof TSW_FIT as H2.
      unfold GzWriteSAU.GZCOMP_NOREC_DEPTH_AU,
             GzWriteSAU.GZCOMP_CALLEES_AU in H.
      unfold TrampSysStmt2SAU.WRITE_DEPTH_A,
             TrampSysStmt.WRITE_DEPTH,
             TrampSysStmt2SAU.SYS_ICPT_STK,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in H2.
      unfold GzWriteDSAU.GZCOMP_FRAME_AU in H.
      lia. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by lia.
    unfold GzWriteDSAU.GZCOMP_FRAME_AU in *.
    assert (LA : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in P9; lia).
    assert (STL : lo <= SP - 272 - 4176) by lia.
    assert (RIMG : rng RNGk AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
     
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (ILO : 0 < AddrAUS.img_lo) by (vm_compute; reflexivity).
    assert (IHA : AddrAUS.img_hi <= ATOP).
    { let v := eval vm_compute in AddrAUS.img_hi in change AddrAUS.img_hi with v. lia. }
    assert (HMS : LayoutA.HIGHMEM_LO <= SP - 272).
    { unfold LayoutA.HIGHMEM_LO. lia. }
     
    assert (EA : errno_addrA tp = errno_addrA (wz RATPA)) by (rewrite X1; reflexivity).
    pose proof H_ERRPLACE as (EP1 & EP2 & EP3).
     
    assert (RSTK : rng RNGk (SP - 272) 272).
    { destruct P15 as (R1 & _ & _ & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK).
      - apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo) (SP - 272) 272 R1); lia.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia. }
    assert (REA : rng RNGk (errno_addrA tp) 4).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK P16).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img.
      eapply Z.le_trans; [rewrite EA; exact EP2 |]. vm_compute. discriminate. }
    assert (RSHE : rng RNGk (shadow_of (errno_addrA tp)) 1).
    { rewrite EA.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK).
      -  
        destruct P15 as (_ & _ & _ & R4).
        apply (ExecF.rng_sub RNG _ _ _ 1 R4);
          unfold ShadowA.shadow_of;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          assert (IH8 : AddrAUS.img_hi mod 8 = 0) by (vm_compute; reflexivity);
          Z.div_mod_to_equations; lia.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_low.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
               ABase.AIMG_HI,
               ShadowA.shadow_of, ShadowA.SHB.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (IH8 : AddrAUS.img_hi mod 8 = 0) by (vm_compute; reflexivity).
        Z.div_mod_to_equations. lia. }
     
    assert (NXP : forall a, p <= a < p + 248 -> ~ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). rewrite X1.
      apply (X_OFFH L RNGk _ _ mk (GzCallAU.to_ablockS k) a AH2).
      - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk.
      - unfold GzCallAU.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hr. lia. }
    assert (EPD : errno_addrA tp + 4 <= p \/ p + 248 <= errno_addrA tp).
    { destruct (Z_lt_ge_dec (errno_addrA tp + 3) p) as [H | H]; [left; lia |].
      destruct (Z_lt_ge_dec (errno_addrA tp) (p + 248)) as [H' | H']; [| right; lia].
      exfalso. apply (NXP (Z.max p (errno_addrA tp))); [lia |].
      unfold GzCallAU.gz_xsysA. right; left. lia. }
    assert (EAP : 0 < errno_addrA tp) by (rewrite EA; lia).
    assert (EAM : LayoutA.amem_rng (errno_addrA tp) 4) by (rewrite EA; exact E_AMEM).
    assert (ESZ : shz psegsAUS mk (errno_addrA tp) 4) by (rewrite EA; exact (E_SHZ mk GL2)).
    assert (ESD : errno_addrA tp + 4 <= SP - 272 \/ SP <= errno_addrA tp) by (left; rewrite EA; lia).
     
    apply (GzipOutputCallAU.gzc_p1060AU RNGk Q p (errno_addrA tp) NI NO fd SP mk F fc0
             (wz (DslZlibS.zt_errno (DState.d_t dk))) ag
             x1 gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (2 ^ 31)) (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) incoming_s10 t3 t4 t5 t6
             RIMG RSTK REA RSHE MI2 S47 HMS P0 GB GF ltac:(left; lia) EAP EAM ESZ EPD ESD EC2 C120 C112 C128 C76 C28 FDR
             ltac:(lia) XNL ltac:(lia)).
    intros m1 MU1 WM1 MI1 GB1 CE1 C76' C28'.
     
    pose proof (GzCompKitSAU.gzca_wcall478A sys_cellsA errno_addrA RATPA H_SYSC H_EADDR H_WRITE) as KW.
    unfold GzCompKitSAU.gzca_wcall_at in KW.
     
    assert (WD : TrampSysStmt2SAU.WRITE_DEPTH_A = 4176).
    { first [ vm_compute; reflexivity ]. }
    assert (WMX : GzWrite_m.WMAX = 2 ^ 30).
    { first [ vm_compute; reflexivity ]. }
    assert (SEI : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= AddrAUS.img_hi).
    { first [ vm_compute; discriminate ]. }
    assert (PSE : TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent < TrampSysStmt.SYS_END AddrAUS.d_fabsent).
    { first [ vm_compute; reflexivity ]. }
    pose proof (H_EADDR tp) as HET.
     
    assert (NIR : NI + av <= 2 ^ 64).
    { first [ destruct BAT as (_ & B1 & _); rewrite length_map, BSL in B1; lia ]. }
    assert (NIU : bv_unsigned (wz NI) = NI).
    { first [ apply wa_unsigned; lia
            | apply wa_unsigned; change (2 ^ 64) with 18446744073709551616 in NIR |- *; lia ]. }
    assert (WSL : TrampSysStmt.write_src_len (Z.min av (2 ^ 30)) = Z.min av (2 ^ 30)).
    { first [ unfold TrampSysStmt.write_src_len;
              assert (SMX : 2 ^ 31 <= SysState.SSIZE_MAX) by (vm_compute; discriminate);
              assert (MRW : 2 ^ 30 <= SysState.MAX_RW_COUNT) by (vm_compute; discriminate);
              rewrite Z.gtb_ltb; destruct (Z.ltb_spec SysState.SSIZE_MAX (Z.min av (2 ^ 30))) as [H | H]; [lia |];
              unfold SysState.zmin;
              first [ lia
                    | destruct (Z.leb_spec (Z.min av (2 ^ 30)) SysState.MAX_RW_COUNT); lia
                    | destruct (Z.ltb_spec (Z.min av (2 ^ 30)) SysState.MAX_RW_COUNT); lia
                    | destruct (Z.leb_spec SysState.MAX_RW_COUNT (Z.min av (2 ^ 30))); lia
                    | destruct (Z.ltb_spec SysState.MAX_RW_COUNT (Z.min av (2 ^ 30))); lia ] ]. }
    assert (LENP : Z.of_nat (length (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs))) = Z.min av (2 ^ 30)).
    { first [ unfold GzWrite_m.zfirst; rewrite length_map, length_firstn, BSL, WMX; lia ]. }
     
    assert (EBD : errno_addrA tp + 4 <= NI \/ NI + av <= errno_addrA tp).
    { first [ destruct (Z_lt_ge_dec (errno_addrA tp + 3) NI) as [H | H]; [left; lia |];
              destruct (Z_lt_ge_dec (errno_addrA tp) (NI + av)) as [H' | H']; [| right; lia];
              exfalso; apply (NXS (Z.max NI (errno_addrA tp))); [lia |];
              unfold GzCallAU.gz_xsysA; right; left; lia ]. }
    assert (SBD : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= NI \/ NI + av <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
    { first [ destruct (Z_lt_ge_dec (TrampSysStmt.SYS_END AddrAUS.d_fabsent - 1) NI) as [H | H]; [left; lia |];
              destruct (Z_lt_ge_dec (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) (NI + av)) as [H' | H']; [| right; lia];
              exfalso; apply (NXS (Z.max NI (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent))); [lia |];
              unfold GzCallAU.gz_xsysA; left; apply S_FPR; lia ]. }
     
    assert (BP : bytes_at psegsAUS mk NI (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs))).
    { first [ unfold GzWrite_m.zfirst; rewrite <- firstn_map; pose proof BAT as B0;
              rewrite <- (firstn_skipn (Z.to_nat (Z.min av GzWrite_m.WMAX)) (map (Z_to_bv 8) bs)) in B0;
              apply bytes_at_app in B0; exact (proj1 B0) ]. }
    

    pose proof HMS as HMS0. unfold LayoutA.HIGHMEM_LO in HMS0.
    assert (U288 : bv_unsigned (wz (SP - 272)) = SP - 272).
    { first [ apply wa_unsigned; lia ]. }
    assert (AL16 : (SP - 272) mod 16 = 0).
    { first [ replace (SP - 272) with (SP + (-17) * 16) by lia; rewrite Z.mod_add by lia; exact X2 ]. }
     
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (P47 : p + 248 <= 2 ^ 47).
    { first [ destruct GB as (_ & _ & G3); unfold LayoutA.amem_rng, SHB in G3; lia ]. }
     
    assert (MU1f : MemFrame.munch
                     [(errno_addrA tp, errno_addrA tp + 4); (p + 76, p + 77); (p + 77, p + 78); (p + 78, p + 79); (p + 79, p + 80)]
                     mk m1).
    { first [ refine (MemFrame.munch_weaken _ _ mk m1 _ MU1);
              intros x Hx; cbn [MemFrame.outside] in Hx |- *;
              destruct Hx as (H1 & H2 & H3 & H4 & H5 & _); split; [exact H1 |]; split; [lia | exact I] ]. }
    assert (SWOK1 : GzCallAU.gz_swr_okA errno_addrA sys_fpA (GzCallAU.gz_blocksA LB LBL FK) lo SP tp
                      [(errno_addrA tp, errno_addrA tp + 4); (p + 76, p + 77); (p + 77, p + 78); (p + 78, p + 79); (p + 79, p + 80)]).
    { first [ unfold GzCallAU.gz_swr_okA;
              apply Forall_cons; [right; right; right; cbn [fst snd]; lia |];
              apply Forall_cons; [right; left; destruct (BOK (p + 76) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | lia] |];
              apply Forall_cons; [right; left; destruct (BOK (p + 77) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | lia] |];
              apply Forall_cons; [right; left; destruct (BOK (p + 78) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | lia] |];
              apply Forall_cons; [right; left; destruct (BOK (p + 79) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | lia] |];
              apply Forall_nil ]. }
     
    first [ pose proof (SW_AHEAP L RNGk _ _ mk m1 lo SP _ tp AH2 X1 P9 S47 MU1f WM1 SWOK1) as AH1 ].
    first [ pose proof (SW_RT L RNGk _ _ mk m1 lo SP _ tp RT2 AH2 X1 P9 S47 MU1f WM1 SWOK1) as RT1 ].
    first [ pose proof (SW_GLOB L RNGk _ _ mk m1 lo SP _ tp GL2 AH2 X1 P9 S47 MU1f WM1 SWOK1) as GL1 ].
    first [ pose proof (SW_STKSH L RNGk _ _ mk m1 lo SP _ tp CD SZ2 SW2 AH2 X1 P9 S47 LD MU1f WM1 SWOK1) as SK1
          ].
     
    assert (SKI : StackA.stk_shz0 psegsAUS m1 (SP - 272) 4176).
    { first [ destruct SK1 as [SK1a _];
              unfold StackA.stk_shz0 in *;
              apply (ShadowKitA.shz0_sub psegsAUS m1 (SP - CD) CD (SP - 272 - 4176) 4176);
              first [exact SK1a | lia] ]. }
     
    assert (FP0K : GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNGk lo).
    { first [ apply (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNGk lo);
              [ vm_compute; discriminate | vm_compute; discriminate | exact LA | exact FPK | exact P15 ] ]. }
    assert (CS8 : forall w : word, Z.of_nat (cells_size [C8 w]) = 8).
    { first [ intros; reflexivity ]. }
    assert (CS4 : forall w : word, Z.of_nat (cells_size [C4 w]) = 4).
    { first [ intros; reflexivity ]. }
     
    assert (PSD : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= p \/ p + 248 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
    { first [ destruct (Z_lt_ge_dec (TrampSysStmt.SYS_END AddrAUS.d_fabsent - 1) p) as [H | H]; [left; lia |];
              destruct (Z_lt_ge_dec (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) (p + 248)) as [H' | H']; [| right; lia];
              exfalso; apply (NXP (Z.max p (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent))); [lia |];
              unfold GzCallAU.gz_xsysA; left; apply S_FPR; lia ]. }
     
    assert (AMe : LayoutA.amem_rng (errno_addrA tp) (errno_addrA tp + 4 - errno_addrA tp)).
    { first [ replace (errno_addrA tp + 4 - errno_addrA tp) with 4 by lia; exact EAM ]. }
    assert (AMp : forall a b, p <= a -> b <= p + 248 -> a <= b ->
                    LayoutA.amem_rng a (b - a)).
    { first [ intros a b H1 H2 H3; destruct GB as (_ & _ & G3); clear - H1 H2 H3 G3;
              unfold LayoutA.amem_rng in *; lia ]. }
    assert (NI47 : NI + av + 8 <= 2 ^ 47).
    { first [ destruct BA as [E | (_ & (AMB & _) & _)]; [lia |];
              unfold LayoutA.amem_rng, SHB in AMB; lia ]. }
    assert (AMst : LayoutA.amem_rng (SP - 272 - 4176) (SP - 272 - (SP - 272 - 4176))).
    { first [ unfold LayoutA.amem_rng; right;
              unfold LayoutA.HIGHMEM_LO in *; lia ]. }
    assert (AMsy : LayoutA.amem_rng (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
                     (TrampSysStmt.SYS_END AddrAUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)).
    { first [ unfold LayoutA.amem_rng; left; split; vm_compute; discriminate ]. }
     
    assert (SHAP : forall P n lo' hi', 0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> lo' <= hi' ->
              LayoutA.amem_rng lo' (hi' - lo') ->
              shadow_of P + Z.of_nat (nshz P n) <= lo' \/ hi' <= shadow_of P).
    { first [ intros P n lo' hi' HP Hn HPn HL HA;
              unfold LayoutA.amem_rng,
                     LayoutA.HIGHMEM_LO in HA;
              unfold shadow_of, nshz; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8;
              assert (D1 : P / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia);
              assert (D2 : 0 <= P / 8) by (apply Z.div_pos; lia);
              assert (D3 : (P + n - 1) / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; lia);
              unfold SHB in *; clear - HP Hn HPn HL HA D1 D2 D3; lia ]. }
     
    refine (KW RNGk Q m1 F fc0 (DslZlibS.zt_sys (DState.d_t dk)) (wz 0) fd (Z.min av (2 ^ 30))
              (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)) lo SP gp tp t0 t1 t2 _ _ (wz NI)
              a3 a4 a5 a6 a7 _ _ _ _ _ _ _ _ _ _ t3 t4 t5 t6
              HMS S47 _ CE1 _ _ _ _ _ MI1 _ _ _ _ _ _ EAM _ RIMG _ REA _).
    - 

      first [ apply (proj2 (H_SYSC m1 _)); apply (proj1 (H_SYSC mk _)) in SC2;
              refine (SysCellsP.sys_cells_magree psegsAUS AddrAUS.d_fabsent _ mk m1 _
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsAUS _ mk m1 MU1 WM1) _ SC2);
              intros a Ha; cbn [MemFrame.outside];
              split; [| split; [| exact I]]; intros Hr;
              [ rewrite EA in Hr; pose proof E_SAPART as ESA; destruct ESA; lia
              | apply (NXP a); [lia | unfold GzCallAU.gz_xsysA; left; apply S_FPR; lia] ] ].
    - apply (MemFrame.stk_transport_disjoint psegsAUS _ mk m1 lo (SP - 272) STk MU1 WM1).
      cbn. clear - EA EP2 IHA LA STL HPOSP PB P0. lia.
    - rewrite WD. exact STL.
    - clear - FDR. lia.
    - clear - AVP. lia.
    - intros _. rewrite NIU. split.
      + apply (bytes_at_transport psegsAUS _ mk m1 NI _ BP MU1).
        rewrite LENP. remember (Z.min av (2 ^ 30)) as n0 eqn:EN0. cbn.
        clear - HPOSP HPOS EBD BSL AVP EN0. lia.
      + rewrite WSL. clear - LENP. lia.
    - left. rewrite WD, EA. clear - EP2 IHA LA STL. lia.
    - left. rewrite WD. clear - SEI IHA LA STL. lia.
    - rewrite EA. exact E_SAPART.
    - intros _. rewrite NIU, WSL. clear - SBD HPOS EBD AVP STL WD. repeat split; lia.
    - clear - HET EA EP1. lia.
    -  
      first [ eapply GzCompKitSAU.gzca_sys_icptA;
              first [ exact AH1 | exact RT1 | exact GL1 | exact FP0K | eassumption
                    | (rewrite U288; exact AL16) | (rewrite U288, WD; exact SKI)
                    | (rewrite U288, WD; unfold LayoutA.HIGHMEM_LO in *; lia)
                    | (rewrite U288; lia) | lia ] ].
    -  
      intros _.
      first [ rewrite NIU, WSL;
              pose proof (BSUB mk RNGk NI av NI (Z.min av (2 ^ 30)) BA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BS;
              destruct BS as [E | (SZ & AW & WS & RG)]; [left; exact E |]; right;
              assert (AW' := AW); destruct AW' as (AM & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW);
              split; [| split; [| split; [exact WS | exact RG]]];
              [ refine (A_uwbodyFS.shz_munch _ mk m1 NI (Z.min av (2 ^ 30)) _ _ SZ MU1 _);
                [ lia | lia | ];
                cbn [MemFrame.disjoint_from];
                repeat split; apply SHAP;
                  first [exact AMe |solve [apply AMp; lia] |clear - NI0 AVP NOA AHI; lia]
              | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win;
                split; [exact AM |]; split; [exact AN |]; exists RLO, RHI;
                split; [exact R1 |]; split; [exact R2 |]; split; [exact R3 |]; split; [exact R4 |];
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *;
                destruct SW as (W0 & W1 & W2); split; [exact W0 |]; split; [exact W1 |];
                intros k Hk; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs in *; apply WM1; exact (W2 k Hk) ] ].
    - destruct P15 as (R1 & _ & _ & _);
                     apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK);
                     [ apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo) lo (SP - 272 - lo) R1); lia
                     | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop; lia ].
    - 

      assert (MAPID : forall (l : list Z) (k : nat), Forall (fun b => 0 <= b < 256) l ->
                map bv_unsigned (map (Z_to_bv 8) (firstn k l)) = firstn k l).
      { clear. first [ intros l; induction l as [| b l IH]; intros k HF; [destruct k; reflexivity |];
                destruct k as [| k]; [reflexivity |];
                apply Forall_cons_iff in HF; destruct HF as [Hb HF'];
                cbn [firstn map]; f_equal; [| exact (IH k HF')];
                rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; Z.div_mod_to_equations; lia ]. }
      assert (SWE : SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) (bv_unsigned (wz 0)) fd
                      (map bv_unsigned (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)))
                      (Z.min av (2 ^ 30)) (bv_unsigned (wz NI) =? 0)
                    = SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)
                        (Prelim.zlength (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)) false).
      { first [ f_equal;
                first [ reflexivity
                      | (unfold GzWrite_m.zfirst; apply MAPID; exact BSR)
                      | (rewrite NIU; apply Z.eqb_neq; lia)
                      | (unfold Prelim.zlength; rewrite length_map in LENP; lia) ] ]. }
      rewrite SWE.
      destruct (SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)
                  (Prelim.zlength (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)) false) as [[r e'] s'] eqn:SWR.
      intros u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' MU2 WM2 MI2' ST2' SC2' EC2' SZ2'.
      unfold TrampSysStmt2SAU.stk_shadow_ivlA in MU2. cbv beta in MU2. rewrite U288 in MU2. rewrite WD in MU2, SZ2'.
       
      assert (SHEQ : forall x : word,
                shadow_of (SP - 272 - 4176) <= bv_unsigned x <
                  shadow_of (SP - 272 - 4176) + Z.of_nat (nshz (SP - 272 - 4176) 4176) -> m' x = m1 x).
      { first [
          intros x Hx;
          pose proof (bv_unsigned_in_range _ x) as XR; unfold bv_modulus in XR; change (Z.of_N 64) with 64 in XR;
          assert (Z0 : forall mm, StackA.stk_shz0 psegsAUS mm (SP - 272) 4176 ->
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd psegsAUS mm x = Some (Z_to_bv 8 0));
          [ intros mm H;
            unfold StackA.stk_shz0, shz0,
                   Arr.u8ro, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at in H;
            destruct H as (H0 & H1 & H); rewrite repeat_length in H1, H;
            specialize (H (Z.to_nat (bv_unsigned x - shadow_of (SP - 272 - 4176))) ltac:(lia));
            rewrite nth_error_repeat in H by lia; rewrite <- H; f_equal;
            apply bv_eq; rewrite wa_unsigned by lia; lia
          | ];
          pose proof (Z0 m1 SKI) as E1; pose proof (Z0 m' SZ2') as E2;
          assert (HXI : AddrAUS.img_hi <= bv_unsigned x);
          [ assert (IHS : AddrAUS.img_hi <= SHB) by (vm_compute; discriminate);
            assert (SH0 : SHB <= shadow_of (SP - 272 - 4176));
            [ unfold shadow_of; rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8;
              assert (0 <= (SP - 272 - 4176) / 8) by (apply Z.div_pos; lia); lia
            | ];
            lia
          | ];
          assert (SRN : seg_rom psegsAUS x = None) by (exact (FsKit.seg_rom_high x HXI));
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd in E1, E2; rewrite SRN in E1, E2;
          destruct (m1 x) as [o1 |]; destruct (m' x) as [o2 |]; cbv beta iota in E1, E2; congruence ]. }
      assert (MU2s : MemFrame.munch
                       [(SP - 272 - 4176, SP - 272); (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                        (errno_addrA tp, errno_addrA tp + 4)] m1 m').
      { first [ exact (GzDpostSysAU.munch_dropA
                         [(SP - 272 - 4176, SP - 272); (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                          (errno_addrA tp, errno_addrA tp + 4)] [] _ _ m1 m' MU2 SHEQ) ]. }
       
      pose (WALL := [(errno_addrA tp, errno_addrA tp + 4); (p + 76, p + 77); (p + 77, p + 78); (p + 78, p + 79); (p + 79, p + 80);
                     (SP - 272 - 4176, SP - 272);
                     (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent)] : list (Z * Z)).
      assert (MUall : MemFrame.munch WALL mk m').
      { first [ apply (MemFrame.munch_trans WALL mk m1 m');
                [ refine (MemFrame.munch_weaken _ WALL mk m1 _ MU1f)
                | refine (MemFrame.munch_weaken _ WALL m1 m' _ MU2s) ];
                intros x Hx; unfold WALL in Hx; cbn [MemFrame.outside] in Hx |- *;
                destruct Hx as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _); repeat split; assumption ]. }
      pose proof (MemFrame.wmono_trans psegsAUS mk m1 m' WM1 WM2) as WMall.
      assert (SWOKall : GzCallAU.gz_swr_okA errno_addrA sys_fpA (GzCallAU.gz_blocksA LB LBL FK) lo SP tp WALL).
      { first [ unfold WALL, GzCallAU.gz_swr_okA;
                apply Forall_cons; [right; right; right; cbn [fst snd]; lia |];
                apply Forall_cons; [right; left; destruct (BOK (p + 76) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | lia] |];
                apply Forall_cons; [right; left; destruct (BOK (p + 77) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | lia] |];
                apply Forall_cons; [right; left; destruct (BOK (p + 78) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | lia] |];
                apply Forall_cons; [right; left; destruct (BOK (p + 79) ltac:(lia)) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | lia] |];
                apply Forall_cons; [left; cbn [fst snd]; lia |];
                apply Forall_cons; [right; right; left; cbn [fst snd]; split; [exact PSE | intros a Ha; apply S_FPR; lia] |];
                apply Forall_nil ]. }
      assert (WXall : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                         (forall a, fst iv <= a < snd iv -> (X a \/ False) \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                      WALL).
      { first [ unfold WALL;
                apply Forall_cons; [right; cbn [fst snd]; intros a Ha; right; unfold GzCallAU.gz_xsysA; right; left; lia |];
                do 4 (apply Forall_cons; [right; cbn [fst snd]; intros a Ha; left; left; apply XSB; lia |]);
                apply Forall_cons; [left; cbn [fst snd]; lia |];
                apply Forall_cons; [right; cbn [fst snd]; intros a Ha; right; unfold GzCallAU.gz_xsysA; left; apply S_FPR; lia |];
                apply Forall_nil ]. }
      assert (BLW : forall b, In b (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
        by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
      refine (K r e' s' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ltac:(first [exact SWR | reflexivity]) _ _ ST2' _ MI2' WMall _ _ _ _ _ _ _ _).
      +  
        split; [| split; [exact XP | split; [first [exact ND ]
                                             | first [exact IDS ]]]].
        split; [exact FPK |]. split; [exact MI2' |].
        split.
        { first [ apply (MemFrame.stk_merge psegsAUS m' lo (SP - 272) SP ST2'); [| lia];
                  destruct (MemFrame.stk_split psegsAUS mk lo (SP - 272) SP STK2 ltac:(lia))
                    as [_ SH];
                  apply (MemFrame.stk_transport_disjoint psegsAUS _ mk m' (SP - 272) SP SH MUall WMall);
                  unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; lia ]. }
        split; [first [ exact (SW_RAUXV L RNGk _ _ mk m' lo SP _ tp B RX2 AH2 X1 P9 S47 P5 MUall WMall SWOKall) ] |].
        split; [first [ exact (SW_AHEAP L RNGk _ _ mk m' lo SP _ tp AH2 X1 P9 S47 MUall WMall SWOKall) ] |].
        split; [first [ exact LR2 ] |].
        split.
        { first [ apply (A_TRANS _ SP _ m0 mk m');
                  [ apply (A_MONO _ SP SP _ _ m0 mk AP2 (Z.le_refl _)); intros a [H | H]; [left; left; exact H | right; exact H]
                  | exact (W_APRES _ lo SP _ WALL mk m' LA BLW MUall WMall WXall) ] ]. }
        split; [first [ exact SC2' ] |].
        split; [first [ exact EC2' ] |].
        split; [first [ exact (T_SCHED m' dk _ (SW_SCHED L RNGk _ _ mk m' lo SP _ tp dk SR2 AH2 X1 P9 S47 MUall WMall SWOKall)
                                 eq_refl eq_refl eq_refl)
                      | (apply (T_SCHED m' dk _ (SW_SCHED L RNGk _ _ mk m' lo SP _ tp dk SR2 AH2 X1 P9 S47 MUall WMall SWOKall));
                         reflexivity) ] |].
        split; [intros k Hk; left; exact Hk |].
        split; [first [ exact (SW_RT L RNGk _ _ mk m' lo SP _ tp RT2 AH2 X1 P9 S47 MUall WMall SWOKall) ] |].
        split; [first [ exact (SW_GLOB L RNGk _ _ mk m' lo SP _ tp GL2 AH2 X1 P9 S47 MUall WMall SWOKall) ] |].
        first [ exact (SW_STKSH L RNGk _ _ mk m' lo SP _ tp CD SZ2 SW2 AH2 X1 P9 S47 LD MUall WMall SWOKall) ].
      +  
        first [ apply (MemFrame.rw_cells_transport psegsAUS _ mk m' _ frame FR MUall WMall);
                rewrite FRS; unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; lia ].
      +  
        first [ split; [| split; [| split]];
                [ apply (MemFrame.rw_cells_transport psegsAUS _ mk m' _ _ C136 MUall WMall)
                | apply (MemFrame.rw_cells_transport psegsAUS _ mk m' _ _ C120 MUall WMall)
                | apply (MemFrame.rw_cells_transport psegsAUS _ mk m' _ _ C112 MUall WMall)
                | apply (MemFrame.rw_cells_transport psegsAUS _ mk m' _ _ C128 MUall WMall) ];
                rewrite CS8; unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; lia ].
      +  
        first [ destruct GB1 as (G1 & G2 & G3); split; [exact G1 |]; split; [| exact G3];
                unfold shz0 in *;
                apply (MemFrame.bytes_at_transport psegsAUS _ m1 m' _ _ G2 MU2s);
                rewrite repeat_length; cbn [MemFrame.disjoint_from];
                repeat split; apply SHAP;
                  first [exact AMe |exact AMst |exact AMsy |solve [apply AMp; lia]
                        |clear - NI0 AVP NOA AHI P0 PB PSE; lia] ].
      +  
        first [ apply (MemFrame.rw_cells_transport psegsAUS _ mk m' _ _ C8x MUall WMall);
                rewrite CS8; unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; lia ].
      + first [ apply (MemFrame.rw_cells_transport psegsAUS _ mk m' _ _ C160 MUall WMall);
                rewrite CS8; unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; lia ].
      + first [ apply (MemFrame.rw_cells_transport psegsAUS _ m1 m' _ _ C28' MU2s WM2);
                rewrite CS4; cbn [MemFrame.disjoint_from]; repeat split; lia ].
      + first [ apply (MemFrame.rw_cells_transport psegsAUS _ m1 m' _ _ C76' MU2s WM2);
                rewrite CS4; cbn [MemFrame.disjoint_from]; repeat split; lia ].
      +  
        first [ apply (MemFrame.bytes_at_transport psegsAUS _ mk m' NI _ BAT MUall);
                unfold WALL; clear - HPOSP HPOS EBD SBD STL AVP BSL; rewrite length_map, BSL, Z2Nat.id by lia;
                cbn [MemFrame.disjoint_from]; repeat split; lia ].
      +  
        first [ destruct BA as [E | (SZ & AW & WS & RG)]; [left; exact E |]; right;
                assert (AW' := AW); destruct AW' as (AM & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW);
                split; [| split; [| split; [exact WS | exact RG]]];
                [ refine (A_uwbodyFS.shz_munch _ mk m' NI av _ _ SZ MUall _);
                  [lia | lia | ];
                  unfold WALL; cbn [MemFrame.disjoint_from];
                  repeat split; apply SHAP;
                  first [exact AMe |exact AMst |exact AMsy |solve [apply AMp; lia]
                        |clear - NI0 AVP NOA AHI P0 PB PSE; lia]
                | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win;
                  split; [exact AM |]; split; [exact AN |]; exists RLO, RHI;
                  split; [exact R1 |]; split; [exact R2 |]; split; [exact R3 |]; split; [exact R4 |];
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *;
                  destruct SW as (W0 & W1 & W2); split; [exact W0 |]; split; [exact W1 |];
                  intros k Hk; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs in *; apply WMall; exact (W2 k Hk) ] ].
      +  
        first [ intros x (k & Hk & Hx) H76; apply MUall; unfold WALL; cbn [MemFrame.outside];
                assert (HB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
                  by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk);
                assert (NXK : ~ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp (bv_unsigned x))
                  by (rewrite X1; apply (X_OFFH L RNGk _ _ mk (GzCallAU.to_ablockS k) (bv_unsigned x) AH2 HB);
                      unfold GzCallAU.to_ablockS; cbn; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hx; lia);
                assert (BT : ab3_addr k + ab3_size k <= ATOP)
                  by (pose proof (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 HB))) as BT0; unfold GzCallAU.to_ablockS in BT0; cbn in BT0;
                      unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size; lia);
                repeat split; intros Hr;
                first [ solve [clear - Hx H76 Hr BT LA STL; lia]
                      | (apply NXK; unfold GzCallAU.gz_xsysA; right; left; lia)
                      | (apply NXK; unfold GzCallAU.gz_xsysA; left; apply S_FPR; lia) ] ].
  Qed.
End Compression.
