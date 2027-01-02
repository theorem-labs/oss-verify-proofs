(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInterceptorPointerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ErrorStringSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStrCntAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf3AU.
 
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
#[local] Abbreviation wstA ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 xn nout t3 t4 t5 t6 F pc fc m p ea :=
  (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1))
     (wz (shadow_of p + 3)) (wz (2 ^ 31)) (wz xn) (wz nout) (wz (p + 160)) (wz (2 ^ 31 - 1)) (wz (p + 8))
     (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F pc fc m).
#[local] Abbreviation wslotsA m sp p ea :=
  (rw_cells psegsAUS m (sp - 240) [C8 (wz (Z.land ea 7 + 3))] /\ rw_cells psegsAUS m (sp - 120) [C8 (wz (shadow_of p + 9))]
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
  Hypothesis STR_FIT : StrErrorStmtSAU.STRERROR_DEPTH_AU <= STRERR_DEPTH_A.
  Hypothesis H_SYSSHZ0 : forall m : mem, glob_shzS m ->
    ShadowA.shz0 psegsAUS m (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
  Hypothesis H_WRITE : TrampSysStmt2SAU.tramp_sys_writeSAU_stmt.
  Hypothesis H_TP_BIND : RATPA = ABase.ATP.
  Hypothesis H_LOC_BIND : LOCPS = AciLocaleSAU.LOCP_SAU.
  Hypothesis S_FPR : GzCallAU.GZA_SYS_FP_RANGE AddrAUS.d_fabsent sys_fpA.
  Hypothesis E_SAPART : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= errno_addrA (Z_to_bv 64 RATPA)
    \/ errno_addrA (Z_to_bv 64 RATPA) + 4 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent.

  Hypothesis H_RTPROJ : forall L R a bs m, AHEAPS L R a bs m -> rt_cellsS m -> GzipInterceptorPointerAU.pointer m ->
    StrErrorStmtSAU.strerror_cellsSAU m (wz RATPA) (wz 0) /\
    rw_cells psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)].
  Hypothesis preserve_pointer : forall bs q (X : Z -> Prop) m m',
    (forall a, GzipInterceptorPointerAU.byte_at a -> ~ X a) ->
    apresS bs q (fun a => X a \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA (wz RATPA) a) m m' ->
    GzipInterceptorPointerAU.pointer m -> GzipInterceptorPointerAU.pointer m'.
  Hypothesis H_STRPLACE : bv_unsigned (Z_to_bv 64 RATPA) + 20 <= AddrAUS.img_hi
    /\ AddrAUS.img_lo <= LOCPS + 40 /\ LOCPS + 48 <= AddrAUS.img_hi.
  Hypothesis H_STRCNT : GzStrCntAU.GZA_STRCNT_KEEP psegsAUS AHEAPS apresS sched_rep rauxv_okA sys_cellsA RATPA
                          rt_cellsS glob_shzS.
  Hypothesis H_ABOVE : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.


Lemma gzca_werr_preA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNG2 : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p : Z) (frame : list cell) (m2 : mem) (d2 : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      LocPin0SAU.gz_locale_pin0A psegsAUS LOCPS m0 tp -> GzipInterceptorPointerAU.pointer m0 ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m2 LBL fc0 B RNG2 ->
      (forall a, X a -> exists k, In k (LB ++ LBL) /\ ab3_addr k <= a < ab3_addr k + ab3_size k) ->
      (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
      DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP -> gz_blkA m2 p -> gz_fpA RNG2 p ->
      rw_cells psegsAUS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAUS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAUS m2 ->
      rw_cells psegsAUS m2 (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
      rw_cells psegsAUS m2 (p + 76) [C4 (wz 0)] ->
      0 <= DslZlibS.zt_errno (DState.d_t d2) < 2 ^ 31 ->
      (forall (m3 : mem) (b0 : word) (y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         MemFrame.wmono psegsAUS m2 m3 -> mem_inv psegsAUS m3 -> gz_blkA m3 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 ->
         rw_cells psegsAUS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS m3 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAUS m3 (p + 76)
           [C4 (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0)] ->
         (forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> m3 x = m2 x) ->
         AddrAUS.d_errmsgstr <= bv_unsigned b0 ->
         bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)))) + 1
           <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
         bytes_at psegsAUS m3 (bv_unsigned b0)
           (map (Z_to_bv 8) (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)) ++ [0])) ->
         evtF psegsAUS RNG2 Q
           (gzc_any (wz GZC_1548) (bv_unsigned sp) gp tp y0 y1 y2 (wz (shadow_of p + 18)) (wz (p + 136)) b0 y11 y12 y13
              y14 y15 y16 y17 (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
              (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17))
              y28 y29 y30 y31 F GZC_1548 fc0 m3)) ->
      evtF psegsAUS RNG2 Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (-1)) a1 a2 a3 a4 a5 a6
           a7 (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
           (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17))
           t3 t4 t5 t6 F GZC_1496 fc0 m2).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p frame m2 d2 F
           x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6
           PRE0 PIN0full ptr0 RP XIN XSB SCH CFG ALN P0 PB GB GF FR FRS STk MI C120 C76 ERR K.
    pose proof (proj1 PIN0full) as PIN0.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
     
    assert (CDS : 272 + StrErrorStmtSAU.STRERROR_DEPTH_AU <= CD).
    { first [ pose proof CD_GE as H; pose proof STR_FIT as H2;
              unfold GzWriteSAU.GZCOMP_NOREC_DEPTH_AU,
                     GzWriteSAU.GZCOMP_CALLEES_AU,
                     GzWriteDSAU.GZCOMP_FRAME_AU in H; lia ]. }
    assert (SED0 : 0 <= StrErrorStmtSAU.STRERROR_DEPTH_AU).
    { first [ vm_compute; discriminate ]. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by lia.
    unfold GzWriteDSAU.GZCOMP_FRAME_AU in *.
    assert (LA : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in P9; lia).
    assert (STL : lo <= SP - 272 - StrErrorStmtSAU.STRERROR_DEPTH_AU).
    { first [ lia ]. }
    assert (RIMG : rng RNG2 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (ILO : 0 < AddrAUS.img_lo) by (vm_compute; reflexivity).
    assert (IHA : AddrAUS.img_hi <= ATOP).
    { let v := eval vm_compute in AddrAUS.img_hi in change AddrAUS.img_hi with v. lia. }
    assert (IHS : AddrAUS.img_hi <= ShadowA.SHB) by (vm_compute; discriminate).
    assert (HMS : LayoutA.HIGHMEM_LO <= SP - 272).
    { unfold LayoutA.HIGHMEM_LO. lia. }
    assert (HML : LayoutA.HIGHMEM_LO <= lo).
    { unfold LayoutA.HIGHMEM_LO. lia. }
    assert (EA : errno_addrA tp = errno_addrA (wz RATPA)) by (rewrite X1; reflexivity).
    pose proof H_ERRPLACE as (EP1 & EP2 & EP3).
    pose proof H_STRPLACE as (SPL1 & SPL2 & SPL3).
    assert (TPE : errno_addrA tp = bv_unsigned tp - 164) by (rewrite H_EADDR; lia).
    assert (TPU : bv_unsigned tp = bv_unsigned (Z_to_bv 64 RATPA)) by (rewrite X1; reflexivity).
    assert (RSTK : rng RNG2 (SP - 272) 272).
    { destruct P15 as (R1 & _ & _ & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK).
      - apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo) (SP - 272) 272 R1); lia.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia. }
    assert (REA : rng RNG2 (errno_addrA tp) 4).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK P16).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img.
      eapply Z.le_trans; [rewrite EA; exact EP2 |]. vm_compute. discriminate. }
    assert (RSHE : rng RNG2 (shadow_of (errno_addrA tp)) 1).
    { rewrite EA.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK).
      - destruct P15 as (_ & _ & _ & R4).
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
      apply (X_OFFH L RNG2 _ _ m2 (GzCallAU.to_ablockS k) a AH2).
      - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk.
      - unfold GzCallAU.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hr. lia. }
    assert (EPD : errno_addrA tp + 4 <= p \/ p + 248 <= errno_addrA tp).
    { destruct (Z_lt_ge_dec (errno_addrA tp + 3) p) as [H | H]; [left; lia |].
      destruct (Z_lt_ge_dec (errno_addrA tp) (p + 248)) as [H' | H']; [| right; lia].
      exfalso. apply (NXP (Z.max p (errno_addrA tp))); [lia |].
      unfold GzCallAU.gz_xsysA. right; left. lia. }
    assert (EAP : 0 < errno_addrA tp) by (rewrite EA; lia).
    assert (EAM : LayoutA.amem_rng (errno_addrA tp) 4) by (rewrite EA; exact E_AMEM).
    assert (ESZ : shz psegsAUS m2 (errno_addrA tp) 4) by (rewrite EA; exact (E_SHZ m2 GL2)).
    assert (ESD : errno_addrA tp + 4 <= SP - 272 \/ SP <= errno_addrA tp) by (left; rewrite EA; lia).
    assert (EH : errno_addrA tp + 4 <= 2 ^ 47).
    { first [ rewrite EA; assert (IH47 : AddrAUS.img_hi <= 2 ^ 47) by (vm_compute; discriminate); lia ]. }
     
    assert (BIMG : forall k, In k (LB ++ LBL) -> AddrAUS.img_hi <= ab3_addr k).
    { intros k Hk.
      first [ pose proof (H_ABOVE L RNG2 _ _ m2 (GzCallAU.to_ablockS k) AH2
                          ltac:(unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk)) as HA;
              unfold GzCallAU.to_ablockS in HA; cbn in HA; unfold LibBlkMapA.ab3_addr; lia ]. }
    assert (PIMG : AddrAUS.img_hi <= p).
    { first [ destruct (XIN p (XSB p ltac:(lia))) as (k & Hk & Hr); pose proof (BIMG k Hk) as HB; lia ]. }
     
    assert (J : forall (m' : mem) (v : word),
      v = (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0) ->
      MemFrame.munch [(p + 76, p + 80)] m2 m' ->
      MemFrame.wmono psegsAUS m2 m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
      rw_cells psegsAUS m' (p + 76) [C4 v] ->
      rw_cells psegsAUS m' (errno_addrA tp) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))] ->
      forall y10 y11 : word,
      evtF psegsAUS RNG2 Q
        (gzc_any x1 SP gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) y10 y11 a2 a3 a4 a5 a6 a7
           (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
           (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17))
           t3 t4 t5 t6 F GzCompPf8AU.GZC_1532 fc0 m')).
    { intros m' v EV MU WM MI' GB' C76' CE' y10 y11.
       
      set (Wb := map (fun i => (p + 76 + Z.of_nat i, p + 76 + Z.of_nat i + 1)) (seq 0 4)).
      assert (MUb : MemFrame.munch Wb m2 m').
      { first [ intros x Hx; apply MU; unfold Wb in Hx;
                cbn [map seq MemFrame.outside] in Hx |- *;
                split; [| exact I]; intros Hr; lia ]. }
      assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                      /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
      { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
        unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
      assert (WOKb : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP Wb).
      { first [ unfold GzCallAU.gz_wr_okA, Wb; cbn [map seq];
                repeat (apply Forall_cons; [right; cbn [fst snd]; apply BOK; lia |]); apply Forall_nil ]. }
      assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                      (forall a, fst iv <= a < snd iv -> X a \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                           Wb).
      { first [ unfold Wb; cbn [map seq];
                repeat (apply Forall_cons; [right; cbn [fst snd]; intros a Ha; left; apply XSB; lia |]); apply Forall_nil ]. }
      assert (BLW : forall b, In b (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
        by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
      destruct (W_STKSH L RNG2 _ _ m2 m' lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM WOKb) as (K1 & K2).
      assert (AP' : apresS (GzCallAU.gz_blocksA LB LBL FK) SP
                      (fun a => X a \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a) m0 m')
        by exact (A_TRANS _ SP _ m0 m2 m' AP2 (W_APRES _ lo SP _ Wb m2 m' LA BLW MUb WM WXb)).
      assert (RT' : rt_cellsS m') by exact (W_RT L RNG2 _ _ m2 m' lo SP Wb RT2 AH2 P9 S47 MUb WM WOKb).
      assert (GL' : glob_shzS m') by exact (W_GLOB L RNG2 _ _ m2 m' lo SP Wb GL2 AH2 P9 S47 MUb WM WOKb).
      assert (STK' : stk psegsAUS m' lo SP).
      { first [ apply (MemFrame.stk_transport_disjoint psegsAUS _ m2 m' lo SP STK2 MU WM);
                cbn; lia ]. }
      assert (RP' : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m' LBL fc0 B RNG2).
      { first [ split; [| split; [exact XP | split; [exact ND | exact IDS]]];
                split; [exact FPK |]; split; [exact MI' |]; split; [exact STK' |];
                split; [exact (W_RAUXV L RNG2 _ _ m2 m' lo SP Wb B RX2 AH2 P9 S47 P5 MUb WM WOKb) |];
                split; [exact (W_AHEAP L RNG2 _ _ m2 m' lo SP Wb AH2 P9 S47 MUb WM WOKb) |];
                split; [exact LR2 |]; split; [exact AP' |];
                split; [exact (W_SYS L RNG2 _ _ m2 m' lo SP Wb _ SC2 AH2 P9 S47 MUb WM WOKb) |];
                split; [exact (W_ERRNO L RNG2 _ _ m2 m' lo SP Wb tp _ EC2 AH2 P9 S47 X1 MUb WM WOKb) |];
                split; [exact (W_SCHED L RNG2 _ _ m2 m' lo SP Wb d2 SR2 AH2 P9 S47 MUb WM WOKb) |];
                split; [exact KP2 |]; split; [exact RT' |]; split; [exact GL' |];
                split; [exact K1 | exact K2] ]. }
       
      assert (NOTL : forall a, GzCallAU.gz_locale_fpA LOCPS (Z_to_bv 64 RATPA) a ->
                       ~ (X a \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a)).
      { first [ intros a HL [HX | HS];
                [ destruct (XIN a HX) as (k & Hk & Hr);
                  exact (X_OFFL L RNG2 _ _ m2 (GzCallAU.to_ablockS k) a AH2
                           ltac:(unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk)
                           ltac:(unfold GzCallAU.to_ablockS; cbn; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hr; lia) HL)
                | rewrite X1 in HS; exact (LP_XSYS a HL HS) ] ]. }
      assert (PIN'full : LocPin0SAU.gz_locale_pin0A psegsAUS LOCPS m' tp).
       { rewrite X1 in PIN0full |- *. exact (LP0_APRES _ SP _ m0 m' PIN0full AP' NOTL). }
       destruct PIN'full as (PIN' & LC0).
       pose proof (W_AHEAP L RNG2 _ _ m2 m' lo SP Wb AH2 P9 S47 MUb WM WOKb) as AH'.
       assert (ptr' : GzipInterceptorPointerAU.pointer m').
       { rewrite X1 in AP'. eapply preserve_pointer; [|exact AP'|exact ptr0].
         intros a slot within. destruct (XIN a within) as (k & member & range).
         pose proof (BIMG _ member). unfold GzipInterceptorPointerAU.byte_at in slot. lia. }
       destruct (H_RTPROJ _ _ _ _ _ AH' RT' ptr') as (SCm & AIm).
        
      assert (C120' : rw_cells psegsAUS m' (SP - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))]).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ _ C120 MU WM); cbn; lia ]. }
      assert (FR' : rw_cells psegsAUS m' (SP - 272) frame).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ frame FR MU WM);
                rewrite FRS; cbn; lia ]. }
      assert (ST' : stk psegsAUS m' lo (SP - 272)).
      { first [ apply (MemFrame.stk_transport_disjoint psegsAUS _ m2 m' lo (SP - 272) STk MU WM);
                cbn; lia ]. }
      assert (ESZ' : shz psegsAUS m' (errno_addrA tp) 4) by (rewrite EA; exact (E_SHZ m' GL')).
       
      apply (GzCompPf8AU.gzc_p1532AU RNG2 Q (errno_addrA tp)
               (DslZlibS.zt_errno (DState.d_t d2)) SP m' F fc0
               x1 gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) y10 y11 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 76))
               (wz (p + 28)) (wz (shadow_of p + 3)) s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1))
               t3 t4 t5 t6 RIMG RSTK REA RSHE EAP EH ESZ' CE' ERR C120').
      intros y11'.
      pose proof (ErrorStringSiteAU.gzca_scallA GZC_1548 ltac:(split; [vm_compute; discriminate|vm_compute; reflexivity]) ltac:(vm_compute; reflexivity)) as KS.
      unfold ErrorStringSiteAU.gzca_scall_at in KS.
      assert (UL : bv_unsigned (wz LOCPS) = LOCPS).
      { first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit; destruct PIN' as (_ & LR & _); lia ]. }
      assert (KH : Shadow.KHIGH <= lo).
      { first [ change Shadow.KHIGH with LayoutA.HIGHMEM_LO;
                exact HML
              | (assert (KE : Shadow.KHIGH = LayoutA.HIGHMEM_LO)
                   by (vm_compute; reflexivity); rewrite KE; exact HML) ]. }
      refine (KS RNG2 Q m' F fc0 (DslZlibS.zt_errno (DState.d_t d2)) (wz LOCPS) (wz 0) (wz 0) lo SP gp tp t0 t1 t2
                (wz (shadow_of p + 18)) (wz (p + 136)) y11' a2 a3 a4 a5 a6 a7 (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76))
                (wz (p + 28)) (wz (shadow_of p + 3)) (wz (shadow_of (errno_addrA tp))) s9
                (wz (shadow_of p + 9)) (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6
                                ltac:(rewrite X1, H_TP_BIND; reflexivity) ltac:(rewrite H_LOC_BIND; reflexivity) eq_refl HMS S47 _ _ _ _ eq_refl MI' ST' STL KH _ _ RIMG _ _ _ _ _).
      -   first [ lia ].
      -   first [ destruct PIN' as (T & _); exact T ].
      -   first [ destruct PIN' as (_ & _ & C1 & _); exact C1 ].
      -   first [ rewrite UL; exact LC0 ].
      -   first [ exact AIm ].
      -   first [ rewrite X1; exact SCm ].
      -  
        first [ destruct P15 as (R1 & _ & _ & _);
                apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK);
                [ apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo) lo (SP - 272 - lo) R1); lia
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop; lia ] ].
      -  
        first [ apply (ExecF.rng_sub RNG2 _ _ _ _ RIMG);
                unfold StrErrorStmtSAU.lsan_cnt; rewrite TPU; lia ].
      -  
        first [ apply (ExecF.rng_sub RNG2 _ _ _ _ RIMG); rewrite TPU; lia ].
      -  
        first [ apply (ExecF.rng_sub RNG2 _ _ _ _ RIMG); rewrite UL; lia ].
      -  
        intros u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m3 BLO BHI BAT3 MU3 WM3 MI3 ST3 AI3 CNT3.
        set (LCN := StrErrorStmtSAU.lsan_cnt tp) in *.
        assert (LCI : AddrAUS.img_lo <= LCN /\ LCN + 4 <= AddrAUS.img_hi).
        { first [ unfold LCN, StrErrorStmtSAU.lsan_cnt; rewrite TPU; lia ]. }
        set (WS := StrErrorStmtSAU.STRERROR_DEPTH_AU) in *.
         
        set (mc := fun x : word => if (LCN <=? bv_unsigned x) && (bv_unsigned x <? LCN + 4) then m3 x else m' x).
        assert (MCC : forall x : word, LCN <= bv_unsigned x < LCN + 4 -> mc x = m3 x).
        { intros x Hx. unfold mc. replace ((LCN <=? bv_unsigned x) && (bv_unsigned x <? LCN + 4)) with true; [reflexivity |].
          symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        assert (MCO : forall x : word, ~ (LCN <= bv_unsigned x < LCN + 4) -> mc x = m' x).
        { intros x Hx. unfold mc. destruct ((LCN <=? bv_unsigned x) && (bv_unsigned x <? LCN + 4)) eqn:E; [| reflexivity].
          exfalso. apply andb_true_iff in E. destruct E as (E1 & E2). apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
        assert (WVE : forall (ma mb : mem) (x : word), ma x = mb x -> wview psegsAUS ma x = wview psegsAUS mb x).
        { intros ma mb x E. unfold wview. rewrite E. reflexivity. }
        assert (M3S : forall x : word, ~ (SP - 272 - WS <= bv_unsigned x < SP - 272) -> ~ (LCN <= bv_unsigned x < LCN + 4) ->
                        m3 x = m' x).
        { intros x H1 H2. apply MU3. cbn [MemFrame.outside]. split; [exact H1 | split; [exact H2 | exact I]]. }
        assert (MUc : MemFrame.munch [(LCN, LCN + 4)] m' mc).
        { intros x Hx. cbn [MemFrame.outside] in Hx. destruct Hx as (Hx & _). exact (MCO x Hx). }
        assert (WMc : MemFrame.wmono psegsAUS m' mc).
        { intros x Hw. destruct (Z_le_gt_dec LCN (bv_unsigned x)) as [L1' | L1'];
            [destruct (Z_lt_le_dec (bv_unsigned x) (LCN + 4)) as [L2' | L2'] |].
          - rewrite (WVE mc m3 x (MCC x ltac:(lia))). exact (WM3 x Hw).
          - rewrite (WVE mc m' x (MCO x ltac:(lia))). exact Hw.
          - rewrite (WVE mc m' x (MCO x ltac:(lia))). exact Hw. }
        assert (MIc : mem_inv psegsAUS mc).
        { intros a b Hab. destruct (Z_le_gt_dec LCN (bv_unsigned a)) as [L1' | L1'];
            [destruct (Z_lt_le_dec (bv_unsigned a) (LCN + 4)) as [L2' | L2'] |].
          - rewrite (MCC a ltac:(lia)) in Hab. exact (MI3 a b Hab).
          - rewrite (MCO a ltac:(lia)) in Hab. exact (MI' a b Hab).
          - rewrite (MCO a ltac:(lia)) in Hab. exact (MI' a b Hab). }
         
        assert (MU3c : MemFrame.munch [(SP - 272 - WS, SP - 272)] m3 mc).
        { intros x Hx. cbn [MemFrame.outside] in Hx. destruct Hx as (Hx & _).
          destruct (Z_le_gt_dec LCN (bv_unsigned x)) as [L1' | L1'];
            [destruct (Z_lt_le_dec (bv_unsigned x) (LCN + 4)) as [L2' | L2'] |].
          - exact (MCC x ltac:(lia)).
          - rewrite (MCO x ltac:(lia)). symmetry. exact (M3S x Hx ltac:(lia)).
          - rewrite (MCO x ltac:(lia)). symmetry. exact (M3S x Hx ltac:(lia)). }
        assert (WM3c : MemFrame.wmono psegsAUS m3 mc).
        { intros x Hw. destruct (Z_le_dec (SP-272-WS) (bv_unsigned x)), (Z_lt_le_dec (bv_unsigned x) (SP-272)).
          - rewrite (WVE mc m' x (MCO x ltac:(lia))). destruct ST' as (_ & _ & writable).
            destruct (writable (bv_unsigned x) ltac:(lia)) as [ok _].
            replace (wa (bv_unsigned x)) with x in ok by
              (apply bv_eq; symmetry; apply wa_unsigned; apply bv_unsigned_in_range). exact ok.
          - rewrite (WVE mc m3 x (MU3c x ltac:(cbn; split; [lia|exact I]))). exact Hw.
          - rewrite (WVE mc m3 x (MU3c x ltac:(cbn; split; [lia|exact I]))). exact Hw.
          - rewrite (WVE mc m3 x (MU3c x ltac:(cbn; split; [lia|exact I]))). exact Hw. }
        assert (CNTm : rw_cells psegsAUS m' LCN [C4 (wz 0)]).
        { first [ unfold StrErrorStmtSAU.strerror_cellsSAU in SCm;
                  destruct SCm as (_ & _ & S3 & _); unfold LCN; rewrite X1; exact S3 ]. }
        assert (CNTc : rw_cells psegsAUS mc LCN [C4 (wz 0)]).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m3 mc _ _ CNT3 MU3c WM3c);
                  cbn; lia ]. }
         
        assert (RPc : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 mc LBL fc0 B RNG2).
        { first [ eapply (@GzStrCntAU.gz_strcnt_postA rc psegsAUS AHEAPS apresS
                            sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS
                            H_STRCNT A_TRANS H_ABOVE);
                  first [ exact X1 | exact P1 | exact RP' | exact MUc | exact WMc | exact MIc | exact CNTm | exact CNTc
                        | (left; rewrite TPE; unfold LCN in *;
                           unfold StrErrorStmtSAU.lsan_cnt in *; lia)
                        | (unfold LCN in *; unfold StrErrorStmtSAU.lsan_cnt in *; lia)
                        | (unfold SP in *; lia)
                        | (unfold LCN, SP in *; unfold StrErrorStmtSAU.lsan_cnt in *; lia) ] ]. }
         
        assert (CDF0 : 0 < CD) by lia.
         
        assert (IMGLH : AddrAUS.img_lo <= AddrAUS.img_hi).
        { first [ vm_compute; discriminate ]. }
        assert (IHAI : AddrAUS.img_hi <= ABase.AIMG_HI).
        { first [ vm_compute; discriminate | unfold ABase.AIMG_HI; lia ]. }
         
        assert (PN : call_preA CD CT L RNG2 mc st0 d2 LB LBL FK ra sp tp fc0 lo B /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS mc tp).
        { first [
                    (eapply GzDpostSeqAU.gz_call_pre_nextA;
                     [ exact L1 | exact N_SYS | exact N_ERRNO | exact LP_APRES | exact LP_XSYS | exact E_ZAPART
                     | exact IMGLH | exact IHAI | exact PRE0 | exact PIN0 | exact RPc
                     | (intros a HL HX; apply (NOTL a); [rewrite <- X1; exact HL | left; exact HX])
                     | lia | exact X3 | exact SCH | exact CFG | lia | lia ]) ]. }
        assert (STK3 : stk psegsAUS m3 lo SP).
        { first [ destruct (MemFrame.stk_split psegsAUS m' lo (SP - 272) SP STK' ltac:(lia)) as (_ & SU);
                  apply (MemFrame.stk_merge psegsAUS m3 lo (SP - 272) SP ST3); [| lia];
                  apply (MemFrame.stk_transport_disjoint psegsAUS _ m' m3 (SP - 272) SP SU MU3 WM3);
                  cbn; lia ]. }
        assert (CHG : GzCallAU.gz_stk_chgA psegsAUS lo SP mc m3).
        { first [ split;
                  [ intros x Hw;
                    destruct (Z_le_gt_dec LCN (bv_unsigned x)) as [L1' | L1'];
                      [destruct (Z_lt_le_dec (bv_unsigned x) (LCN + 4)) as [L2' | L2'] |];
                    [ rewrite <- (WVE mc m3 x (MCC x ltac:(lia))); exact Hw
                    | rewrite (WVE mc m' x (MCO x ltac:(lia))) in Hw; exact (WM3 x Hw)
                    | rewrite (WVE mc m' x (MCO x ltac:(lia))) in Hw; exact (WM3 x Hw) ]
                  | intros x Hx; symmetry; apply MU3c; cbn; split; [lia | exact I] ] ]. }
        assert (RF : call_postA CD sp tp L RNG2 LB LBL FK (fun _ => False) lo mc st0 d2 m3 LBL fc0 B RNG2).
        { first [
                    (eapply GzDpostSeqAU.gz_call_post_frameA;
                     [ exact HPF | exact L1 | exact L2 | exact L3 | exact L5 | exact (proj1 PN) | exact CHG | exact MI3
                     | exact STK3 ]) ]. }
        assert (RT3 : call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0 d2 m3 LBL fc0 B RNG2).
        { first [
                    (eapply GzDpostSeqAU.gz_call_post_transA;
                     [ exact A_TRANS | exact A_MONO | exact A_LIST | exact RPc | exact RF ]) ]. }
        assert (RP3 : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2).
        { first [ destruct RT3 as ((F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15) & G1 & G2 & G3);
                  split; [| split; [exact G1 | split; [exact G2 | exact G3]]];
                  split; [exact F1 |]; split; [exact F2 |]; split; [exact F3 |]; split; [exact F4 |];
                  split; [exact F5 |]; split; [exact F6 |];
                  split; [apply (A_MONO _ SP SP _ _ m0 m3 F7 (Z.le_refl _)); intros a [[H | []] | H]; [left; exact H | right; exact H] |];
                  split; [exact F8 |]; split; [exact F9 |]; split; [exact F10 |];
                  split; [intros k Hk; destruct (F11 k Hk) as [H | H];
                          [left; exact H | right; intros a Ha; destruct (H a Ha) as [H' | []]; exact H'] |];
                  split; [exact F12 |]; split; [exact F13 |]; split; [exact F14 | exact F15] ]. }
         
        assert (GB3 : gz_blkA m3 p).
        { eapply (GzHandleSAU.gz_blkA_munch _ m' m3 p ltac:(lia)); [|exact GB'|exact MU3].
          intros x hx. cbn [MemFrame.outside].
          assert (image : AddrAUS.img_hi <= SHB) by (apply Z.leb_le; reflexivity).
          fold WS LCN. split; [clear - hx HML STL; lia|].
          split; [clear - hx LCI image; lia|exact I]. }
        assert (FR3 : rw_cells psegsAUS m3 (SP - 272) frame).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m' m3 _ frame FR' MU3 WM3);
                  rewrite FRS; cbn; lia ]. }
        assert (C763 : rw_cells psegsAUS m3 (p + 76) [C4 v]).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m' m3 _ _ C76' MU3 WM3); cbn; lia ]. }
        rewrite EV in C763.
        assert (LBK : forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
                        ~ (p + 76 <= bv_unsigned x < p + 80) -> m3 x = m2 x).
        { first [ intros x (k & Hk & Hx) H76; pose proof (BIMG k Hk) as HB;
                  assert (BT : ab3_addr k + ab3_size k <= ATOP)
                    by (pose proof (proj2 (proj2 (L3 _ _ _ _ _ _ AH2
                          (ltac:(unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk) :
                             In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))))) as BT0;
                        unfold GzCallAU.to_ablockS in BT0; cbn in BT0; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size; lia);
                  rewrite (M3S x ltac:(lia) ltac:(lia)); apply MU; cbn; split; [exact H76 | exact I] ]. }
        assert (WM23 : MemFrame.wmono psegsAUS m2 m3)
          by exact (MemFrame.wmono_trans psegsAUS m2 m' m3 WM WM3).
        first [ exact (K m3 b0 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 WM23 MI3 GB3 RP3 FR3 ST3 C763 LBK BLO BHI BAT3) ]. }
     
    apply (GzCompPf8AU.gzc_p1496AU RNG2 Q p (errno_addrA tp)
             (DslZlibS.zt_errno (DState.d_t d2)) SP m2 F fc0 (wz 0)
             x1 gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 28))
             (wz (shadow_of p + 3)) s9 (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6
             RIMG RSTK REA RSHE MI S47 HMS P0 GB GF ltac:(left; lia) EAP EAM ESZ EPD ESD EC2 ERR C120 C76).
    - intros E m' y10 y11 MUs WMs MIs GBs C76s CEs.
      apply (J m' (wz 1)); [rewrite E; reflexivity | exact MUs | exact WMs | exact MIs | exact GBs | exact C76s | exact CEs].
    - intros NE y10 y11.
      apply (J m2 (wz 0)); [destruct (Z.eqb_spec (DslZlibS.zt_errno (DState.d_t d2)) 11); [contradiction | reflexivity]
                           | apply MemFrame.munch_refl
                           | apply MemFrame.wmono_refl
                           | exact MI | exact GB | exact C76 | exact EC2].
  Qed.
End Compression.
