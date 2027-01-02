(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOutputStepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOutputRoundAU.
 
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf4AU GzCompPf2AU.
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


#[local] Abbreviation gzca_wstep_callA := (@GzipOutputRoundAU.gzca_wstep_callA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A CD CT CD_GE L1 L3 X_OFFH W_APRES A_TRANS A_MONO T_SCHED SW_AHEAP SW_RAUXV SW_SCHED SW_RT SW_GLOB SW_STKSH I_IMEM S_WIN H_RTCELLS H_SYSC H_EADDR E_SHZ E_AMEM H_ERRPLACE TSW_FIT H_SYSSHZ0 H_WRITE S_FPR E_SAPART).
#[local] Abbreviation gzca_wafter_doneA := (@GzipOutputStepAU.gzca_wafter_doneA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A DEFLATE_STK_A DRESET_STK_A DEFL_FIT DRST_FIT CD CT CD_GE L1 L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES A_TRANS A_MONO H_ERRPLACE TSW_FIT).
#[local] Abbreviation gzca_wafter_moreA := (@GzipOutputStepAU.gzca_wafter_moreA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A DEFLATE_STK_A DRESET_STK_A DEFL_FIT DRST_FIT CD CT CD_GE L1 L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES A_TRANS A_MONO H_ERRPLACE O_SH TSW_FIT).
  Lemma gzca_wloopA :
    forall (f : nat) (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNGk : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p OB fd ao : Z) (frame : list cell) (F : bvmap 5 word) (g : gzst) (mk : mem) (dk : DSA) (ag : word)
           (x1 gp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 incoming_s10 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> -2 ^ 31 <= fd < 2 ^ 31 -> gz_fd g = fd -> cells_size frame = Z.to_nat FRAME_A ->
      - 2 ^ 31 <= ao < 2 ^ 31 -> 0 < OB -> 0 <= wnxM g < wnoM g -> OB + wnoM g <= ATOP ->
      (forall a, OB + wnxM g <= a < OB + wnoM g -> ~ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a) ->
      (OB + wnoM g <= lo \/ bv_unsigned sp <= OB + wnxM g) -> (OB + wnoM g <= p \/ p + 248 <= OB + wnxM g) ->
      (Z.to_nat (wnoM g - wnxM g) < f)%nat ->
      length (wsrcM g) = Z.to_nat (wnoM g - wnxM g) -> Forall (fun b => 0 <= b < 256) (wsrcM g) ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 dk mk LBL fc0 B RNGk ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = zexitP (ghostM dk) d0 ->
      gz_blkA mk p -> gz_fpA RNGk p ->
      rw_cells psegsAUS mk (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS mk lo (bv_unsigned sp - FRAME_A) ->
      wslotsA mk (bv_unsigned sp) p (errno_addrA tp) -> rng RNGk (bv_unsigned sp - 136) 8 ->
      rw_cells psegsAUS mk (p + 8) [C8 (wz (OB + wnxM g))] -> rw_cells psegsAUS mk (p + 160) [C8 (wz (OB + wnoM g))] ->
      rw_cells psegsAUS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsAUS mk (p + 76) [C4 ag] ->
      rw_cells psegsAUS mk (p + 168) [C4 (wz ao)] ->
      bytes_at psegsAUS mk (OB + wnxM g) (map (Z_to_bv 8) (wsrcM g)) ->
      TrampSysStmt2SAU.buf_asanA mk RNGk (OB + wnxM g) (wnoM g - wnxM g) ->
      (forall (gh' : ZHooksS.zgS) (m3 : mem) (d3 : DSA)
              (y0 y1 y2 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) f g (ghostM dk) =
           Prog.MRet ((true, gz_set_next (wnoM g) (gz_set_again 0 g)), gh') ->
         gh' = ghostM d3 -> d3 = zexitP (ghostM d3) d0 ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d3 m3 LBL fc0 B RNGk ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         rw_cells psegsAUS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS m3 lo (bv_unsigned sp - FRAME_A) ->
         wslotsA m3 (bv_unsigned sp) p (errno_addrA tp) ->
         mem_inv psegsAUS m3 -> MemFrame.wmono psegsAUS mk m3 -> gz_blkA m3 p ->
         rw_cells psegsAUS m3 (p + 8) [C8 (wz (OB + wnoM g))] -> rw_cells psegsAUS m3 (p + 160) [C8 (wz (OB + wnoM g))] ->
         rw_cells psegsAUS m3 (p + 168) [C4 (wz ao)] -> rw_cells psegsAUS m3 (p + 76) [C4 (wz 0)] ->
         (forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 8 <= bv_unsigned x < p + 16) -> m3 x = mk x) ->
         evtF psegsAUS RNGk Q
           (wstA (wz GZC_1148) (bv_unsigned sp) gp tp y0 y1 y2 s1 y10 y11 y12 y13 y14 y15 y16 y17 (OB + wnoM g)
              (OB + wnoM g) y28 y29 y30 y31 F GZC_1272 fc0 m3 p (errno_addrA tp))) ->
      (forall (k : Z) (gh' : ZHooksS.zgS) (m2 : mem) (d2 : DSA)
              (y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < wnoM g - wnxM g ->
         GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) f g (ghostM dk) =
           Prog.MRet ((false, gz_set_next (wnxM g + k) (gz_set_again 0 g)), gh') ->
         gh' = ghostM d2 -> d2 = zexitP (ghostM d2) d0 ->
         0 <= DslZlibS.zt_errno (DState.d_t d2) < 2 ^ 31 ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m2 LBL fc0 B RNGk ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells psegsAUS m2 (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS m2 lo (bv_unsigned sp - FRAME_A) ->
         wslotsA m2 (bv_unsigned sp) p (errno_addrA tp) ->
         mem_inv psegsAUS m2 -> MemFrame.wmono psegsAUS mk m2 -> gz_blkA m2 p ->
         rw_cells psegsAUS m2 (p + 8) [C8 (wz (OB + wnxM g + k))] ->
         rw_cells psegsAUS m2 (p + 160) [C8 (wz (OB + wnoM g))] ->
         rw_cells psegsAUS m2 (p + 168) [C4 (wz ao)] -> rw_cells psegsAUS m2 (p + 76) [C4 (wz 0)] ->
         (forall x : word, (exists k', In k' (LB ++ LBL) /\ ab3_addr k' <= bv_unsigned x < ab3_addr k' + ab3_size k') ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 8 <= bv_unsigned x < p + 16) -> m2 x = mk x) ->
         evtF psegsAUS RNGk Q
           (wstA (wz GZC_1148) (bv_unsigned sp) gp tp y0 y1 y2 s1 (wz (-1)) y11 y12 y13 y14 y15 y16 y17
              (OB + wnxM g + k) (OB + wnoM g) y28 y29 y30 y31 F GZC_1572 fc0 m2 p (errno_addrA tp))) ->
      evtF psegsAUS RNGk Q
        (wst_entryA incoming_s10 x1 (bv_unsigned sp) gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 (OB + wnxM g) (OB + wnoM g) t3 t4 t5 t6 F
           GZC_1060 fc0 mk p (errno_addrA tp)).
  Proof.
    induction f as [| f IH];
      intros Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p OB fd ao frame F g mk dk ag
             x1 gp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 incoming_s10
             PRE0 XIN XSB P0 PB FDR GFD FRS AOR OB0 WXO OBA NXS HPOS HPOSP FUEL SRCL SRCR RP SCH CFG ALN DKE GB GF FR STk
             WSL mask_range C8x C160 C28 C76 C168 BAT BA K1 K2;
      [exfalso; lia |].
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & _) & _).
     
    pose proof (GzCompModelL.wr_out_step f g (ghostM dk) ltac:(lia)) as WSTEP.
    cbv zeta in WSTEP.
    change (ZHooksS.gs_sys (ghostM dk)) with (DslZlibS.zt_sys (DState.d_t dk)) in WSTEP.
    rewrite GFD in WSTEP.
    change (GzCompModelL.wnx g) with (wnxM g) in WSTEP.
    change (GzCompModelL.wno g) with (wnoM g) in WSTEP.
    change (GzCompModelL.wsrc g) with (wsrcM g) in WSTEP.
    assert (NBS : Prelim.zlength (GzWrite_m.zfirst (Z.min (wnoM g - wnxM g) GzWrite_m.WMAX) (wsrcM g))
                  = Z.min (wnoM g - wnxM g) (2 ^ 30)).
    { first [ unfold Prelim.zlength, GzWrite_m.zfirst; rewrite length_firstn, SRCL; unfold GzWrite_m.WMAX; lia ]. }
     
    apply (gzca_wstep_callA Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p (OB + wnxM g) (OB + wnoM g) fd ag
             (wsrcM g) frame mk dk F x1 gp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 incoming_s10
             PRE0 RP XIN XSB SCH CFG ALN P0 PB GB GF ltac:(lia) ltac:(lia) OBA FDR NXS HPOS HPOSP
             ltac:(rewrite SRCL; f_equal; lia) SRCR FR FRS STk WSL C8x C160 C28 C76 BAT
             ltac:(replace (OB + wnoM g - (OB + wnxM g)) with (wnoM g - wnxM g) by lia; exact BA)).
    intros r e' s' m2 y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           SWR RP2 FR2 ST2 WSL2 MI2 WM2 GB2 C8' C160' C28' C76' BAT2 BA2 KEEP2.
    replace (OB + wnoM g - (OB + wnxM g)) with (wnoM g - wnxM g) in SWR by lia.
    rewrite SWR in WSTEP. cbv beta iota in WSTEP.
    set (G1 := ZHooksS.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) in *.
    set (d2 := zexitP G1 dk) in *.
    assert (RR : r = -1 \/ 0 <= r <= Z.min (wnoM g - wnxM g) (2 ^ 30)).
    { first [ pose proof (GzRunFacts.sys_write_res (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                      (GzWrite_m.zfirst (Z.min (wnoM g - wnxM g) GzWrite_m.WMAX) (wsrcM g))
                      (Prelim.zlength (GzWrite_m.zfirst (Z.min (wnoM g - wnxM g) GzWrite_m.WMAX) (wsrcM g))) false
                      ltac:(lia)) as H;
              rewrite SWR, NBS in H; cbn [fst] in H; exact H ]. }
    assert (RNZ : r <> 0).
    { first [ pose proof (GzCompModelL.sys_write_pos (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                      (GzWrite_m.zfirst (Z.min (wnoM g - wnxM g) GzWrite_m.WMAX) (wsrcM g))
                      (Prelim.zlength (GzWrite_m.zfirst (Z.min (wnoM g - wnxM g) GzWrite_m.WMAX) (wsrcM g)))
                      ltac:(lia)) as H;
              rewrite SWR in H; cbn [fst] in H; exact H ]. }
    assert (GH1 : ghostM d2 = G1) by (first [ reflexivity ]).
    assert (ZZ : forall (g1 g2 : ZHooksS.zgS) (dd : DSA), zexitP g2 (zexitP g1 dd) = zexitP g2 dd).
    { intros g1' g2' dd. destruct dd. repeat match goal with t : DslZlibS.zt |- _ => destruct t end. reflexivity. }
    assert (DK2 : d2 = zexitP (ghostM d2) d0).
    { first [ rewrite GH1; unfold d2; transitivity (zexitP G1 (zexitP (ghostM dk) d0));
              [ f_equal; exact DKE | apply ZZ ] ]. }
    assert (WG1 : ZHooksS.gs_with (ghostM dk) (ZHooksS.gs_tick (ghostM dk)) s' e' (ZHooksS.gs_log (ghostM dk)) = G1)
      by (first [ reflexivity ]).
    rewrite WG1 in WSTEP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    unfold GzWriteDSAU.GZCOMP_FRAME_AU in *.
    assert (RIMG : rng RNGk AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
     
    assert (RPX : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m2 LBL fc0 B RNGk).
    { first [ destruct RP2 as ((FPK2 & MI2' & STK2' & RX2' & AH2' & LR2' & AP2' & SC2' & EC2' & SR2' & KP2' & RT2' & GL2'
                               & SZ2' & SW2') & XP' & ND' & IDS');
              split; [| split; [exact XP' | split; [exact ND' | exact IDS']]];
              split; [exact FPK2 |]; split; [exact MI2' |]; split; [exact STK2' |]; split; [exact RX2' |];
              split; [exact AH2' |]; split; [exact LR2' |];
              split; [apply (A_MONO _ SP SP _ _ m0 m2 AP2' (Z.le_refl _));
                      intros a [[H | []] | H]; [left; exact H | right; exact H] |];
              split; [exact SC2' |]; split; [exact EC2' |]; split; [exact SR2' |];
              split; [intros k Hk; destruct (KP2' k Hk) as [H | H];
                      [left; exact H | right; intros a Ha; destruct (H a Ha) as [H' | []]; exact H'] |];
              split; [exact RT2' |]; split; [exact GL2' |]; split; [exact SZ2' | exact SW2'] ]. }
     
    assert (C168' : rw_cells psegsAUS m2 (p + 168) [C4 (wz ao)]).
    { first [ apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.rw_cells_magree psegsAUS (fun a => p + 168 <= a < p + 172) mk m2
                       (p + 168) [C4 (wz ao)]); [| exact C168 | intros a Ha; cbn in Ha; lia];
              intros a Ha HP; split;
              [ apply KEEP2;
                [ rewrite wa_unsigned by lia; exact (XIN a (XSB a ltac:(lia)))
                | rewrite wa_unsigned by lia; lia ]
              | apply WM2 ] ]. }
    destruct RR as [RM1 | RPOS].
    -  
      subst r.
      apply (GzCompPf7AU.gzc_p1148AU RNGk Q p (-1) (OB + wnxM g) (OB + wnoM g) SP m2 F fc0
               (wz GZC_1148) gp tp y0 y1 y2 s1 y11 y12 y13 y14 y15 y16 y17 (wz SHB) (wz (OB + wnoM g)) (wz (OB + wnxM g)) (wz (shadow_of p + 3)) (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) y28 y29 y30 y31
               RIMG mask_range MI2 P0 GB2 GF (proj1 WSL2) C8' ltac:(lia) ltac:(pose proof (@ATOP_hi rc); lia) C160' ltac:(lia) ltac:(left; reflexivity)).
      + intros _ y11'.
         
        rewrite <- (Z.add_0_r (OB + wnxM g)).
        first [
          apply (K2 0 G1 m2 d2 y0 y1 y2 y11' y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ltac:(lia));
          first [ (rewrite WSTEP; replace (-1 <? 0) with true by reflexivity; cbv iota; rewrite Z.add_0_r;
                   f_equal; f_equal; f_equal; destruct g; reflexivity)
                | (symmetry; exact GH1) | exact DK2
                | (pose proof (GzCompModelL.sys_write_enonneg
                                 (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                                 (GzWrite_m.zfirst (Z.min (wnoM g - wnxM g) GzWrite_m.WMAX) (wsrcM g))
                                 (Prelim.zlength (GzWrite_m.zfirst (Z.min (wnoM g - wnxM g) GzWrite_m.WMAX) (wsrcM g)))
                                 false ltac:(lia)) as H; rewrite SWR in H; cbn [fst snd] in H; exact H)
                | exact SCH | exact CFG | exact ALN | exact FR2 | exact ST2 | exact WSL2 | exact MI2 | exact WM2
                | exact GB2 | exact C76' | exact C160' | exact C168' | exact RPX
                | (rewrite Z.add_0_r; exact C8')
                | (intros x Hb H76 _; exact (KEEP2 x Hb H76)) ] ].
      + intros H. exfalso. lia.
    - destruct (Z.eq_dec (OB + wnxM g + r) (OB + wnoM g)) as [RA | RA].
      +  
        first [
          apply (gzca_wafter_doneA Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p (OB + wnxM g) (OB + wnoM g) r ao
                   frame m2 d2 F (wz GZC_1148) gp y0 y1 y2 s1 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
                   PRE0 RP2 XIN XSB P0 PB GB2 GF ltac:(lia) ltac:(lia) RA OBA AOR FR2 FRS ST2 MI2 WSL2 mask_range C8' C160' C168');
          intros m3 y10 y11' y12' MU3 WM3 MI3 GB3 RP3 FR3 ST3 WSL3 C8'' C160'' C168'';
          apply (K1 G1 m3 d2 y0 y1 y2 y10 y11' y12' y13 y14 y15 y16 y17 y28 y29 y30 y31);
          first [ (rewrite WSTEP;
                   replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia);
                   replace (wnxM g + r) with (wnoM g) by lia;
                   destruct f;
                   [ reflexivity
                   | apply GzCompModelL.wr_out_done;
                     unfold GzCompModelL.wnx,
                            GzCompModelL.wno;
                     cbn [GzStateS.gz_set_next GzStateS.gz_set_again GzStateS.gz_next GzStateS.gz_next_out]; lia ])
                | (symmetry; exact GH1) | exact DK2 | exact RP3 | exact SCH | exact CFG | exact ALN | exact FR3 | exact ST3
                | exact WSL3 | exact MI3 | exact (MemFrame.wmono_trans psegsAUS mk m2 m3 WM2 WM3)
                | exact GB3 | exact C8'' | exact C160'' | exact C168''
                | (apply (MemFrame.rw_cells_transport psegsAUS _ m2 m3 _ _ C76' MU3 WM3);
                   cbn; lia)
                | (intros x Hb H76 H8; rewrite (MU3 x) by (cbn [MemFrame.outside]; lia);
                   exact (KEEP2 x Hb H76)) ] ].
      +  
          apply (gzca_wafter_moreA Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p (OB + wnxM g) (OB + wnoM g) r
                   frame m2 d2 F (wz GZC_1148) gp y0 y1 y2 s1 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
                   PRE0 RP2 XIN XSB P0 PB GB2 GF ltac:(lia) ltac:(lia) ltac:(lia) OBA FR2 FRS ST2 MI2 WSL2 mask_range C8' C160' BA2).
          intros m3 y10 y11' y12' MU3 WM3 MI3 GB3 RP3 FR3 ST3 WSL3 C8'' C160'' BA3.
          set (g2 := gz_set_next (wnxM g + r) (gz_set_again 0 g)).
          assert (WX2 : wnxM g2 = wnxM g + r) by reflexivity.
          assert (WO2 : wnoM g2 = wnoM g) by reflexivity.
          assert (FD2 : gz_fd g2 = gz_fd g) by reflexivity.
          assert (SRC2 : wsrcM g2 = skipn (Z.to_nat r) (wsrcM g))
            by (apply GzCompModelL.wsrc_adv; lia).
          assert (WST2 : GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) (S f) g (ghostM dk)
                         = GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) f g2 (ghostM d2))
            by (rewrite WSTEP, GH1; replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
          assert (KP3 : forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
                          ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 8 <= bv_unsigned x < p + 16) -> m3 x = mk x)
            by (intros x Hb H76 H8; rewrite (MU3 x) by (cbn [MemFrame.outside]; lia);
                exact (KEEP2 x Hb H76)).
          assert (WM23 : MemFrame.wmono psegsAUS mk m3)
            by exact (MemFrame.wmono_trans psegsAUS mk m2 m3 WM2 WM3).
          replace (OB + wnxM g + r) with (OB + wnxM g2) by (rewrite WX2; lia).
          apply (IH Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p OB fd ao frame F g2 m3 d2 (wz 0)
                   (wz GZC_1148) gp y0 y1 y2 s1 y10 y11' y12' y13 y14 y15 y16 y17 y28 y29 y30 y31 (wz (shadow_of (errno_addrA tp)))).
          all:
          first [ exact PRE0 | exact XIN | exact XSB | exact P0 | exact PB | exact FDR | (rewrite FD2; exact GFD) | exact FRS
                | exact AOR | exact OB0 | (rewrite WX2, WO2; lia) | (rewrite WO2; exact OBA)
                | (rewrite WX2, WO2; intros a Ha; apply NXS; lia)
                | (rewrite WX2, WO2; lia)
                | (rewrite SRC2, length_skipn, SRCL, WX2, WO2; lia)
                | (rewrite SRC2; apply GzCompModelL.forall_skipn_keep; exact SRCR)
                | exact RP3 | exact SCH | exact CFG | exact ALN | exact DK2 | exact GB3 | exact GF | exact FR3 | exact ST3
                | exact WSL3 | exact mask_range
                | (rewrite WX2; replace (OB + (wnxM g + r)) with (OB + wnxM g + r) by lia; exact C8'')
                | (rewrite WO2; exact C160'')
                | (apply (MemFrame.rw_cells_transport psegsAUS _ m2 m3 _ _ C28' MU3 WM3);
                   cbn; lia)
                | (apply (MemFrame.rw_cells_transport psegsAUS _ m2 m3 _ _ C76' MU3 WM3);
                   cbn; lia)
                | (apply (MemFrame.rw_cells_transport psegsAUS _ m2 m3 _ _ C168' MU3 WM3);
                   cbn; lia)
                | (rewrite WX2, WO2; replace (OB + (wnxM g + r)) with (OB + wnxM g + r) by lia;
                   replace (wnoM g - (wnxM g + r)) with (OB + wnoM g - (OB + wnxM g) - r) by lia; exact BA3)
                | (rewrite WX2, SRC2;
                   rewrite <- GzCompModelL.skipn_map_comm;
                   replace (OB + (wnxM g + r)) with (OB + wnxM g + Z.of_nat (Z.to_nat r)) by lia;
                   apply GzCompModelL.bytes_at_skip;
                   [ rewrite length_map, SRCL; lia
                   | apply (MemFrame.bytes_at_transport psegsAUS _ m2 m3 _ _ BAT2 MU3);
                     rewrite length_map, SRCL, Z2Nat.id by lia;
                     cbn [MemFrame.disjoint_from]; repeat split; lia ])
                 
                | (intros gh' m4 d4 z0 z1 z2 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
                          EQ GHD D4 RP4 S4 C4 A4 FR4 ST4 WS4 MI4 WM4 GB4 W8D W160D W168D C76D KEEPD;
                   apply (K1 gh' m4 d4 z0 z1 z2 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31);
                   first [ (rewrite WST2, EQ, WO2; f_equal; f_equal; f_equal; unfold g2; destruct g; reflexivity)
                         | exact GHD | exact D4 | exact RP4 | exact S4 | exact C4 | exact A4 | exact FR4 | exact ST4 | exact WS4
                         | exact MI4 | exact (MemFrame.wmono_trans psegsAUS mk m3 m4 WM23 WM4)
                         | exact GB4 | exact C76D | exact W168D
                         | (rewrite WO2 in W8D; exact W8D) | (rewrite WO2 in W160D; exact W160D)
                         | (intros x Hb H76 H8; rewrite (KEEPD x Hb H76 H8); exact (KP3 x Hb H76 H8)) ])
                | (intros k gh' m4 d4 z0 z1 z2 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
                          KR EQ GHD D4 EN4 RP4 S4 C4 A4 FR4 ST4 WS4 MI4 WM4 GB4 W8D W160D W168D C76D KEEPD;
                   rewrite WX2, WO2 in KR; rewrite WX2, WO2;
                   replace (OB + (wnxM g + r) + k) with (OB + wnxM g + (r+k)) by lia;
                   apply (K2 (r + k) gh' m4 d4 z0 z1 z2 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 ltac:(lia));
                   first [ (rewrite WST2, EQ, WX2;
                            replace (wnxM g + r + k) with (wnxM g + (r + k)) by lia;
                            unfold g2; destruct g; reflexivity)
                         | exact GHD | exact D4 | exact EN4 | exact RP4 | exact S4 | exact C4 | exact A4 | exact FR4 | exact ST4
                         | exact WS4 | exact MI4
                         | exact (MemFrame.wmono_trans psegsAUS mk m3 m4 WM23 WM4)
                         | exact GB4 | exact C76D | exact W168D
                         | (rewrite WX2 in W8D; replace (OB + (wnxM g + r) + k) with (OB + wnxM g + (r + k)) in W8D by lia;
                            exact W8D)
                         | (rewrite WO2 in W160D; exact W160D)
                         | (intros x Hb H76 H8; rewrite (KEEPD x Hb H76 H8); exact (KP3 x Hb H76 H8)) ]) ]
        .
  Qed.
End Compression.
