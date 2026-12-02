(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ErrorStringSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOutputStoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInterceptorPointerAU.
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
#[local] Abbreviation gzc_any := GzCompPfAU.gzc_any.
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
  (rw_cells psegsAUS m (sp - 144) [C8 (wz p)] /\ rw_cells psegsAUS m (sp - 224) [C8 (wz (shadow_of p + 13))]
   /\ rw_cells psegsAUS m (sp - 216) [C8 (wz (shadow_of p + 13))] /\ rw_cells psegsAUS m (sp - 152) [C8 (wz flush)]
   /\ rw_cells psegsAUS m (sp - 160) [C8 (wz ret)] /\ rw_cells psegsAUS m (sp - 240) [C8 (wz (p + 104))]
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




#[local] Abbreviation gzca_hstoreA := (@GzipOutputStoreAU.gzca_hstoreA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A CD CT CD_GE L1 L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES A_TRANS H_ERRPLACE TSW_FIT).
  Lemma gzca_werr_preLA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNG2 : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p fl rt : Z) (c104 c108 : word) (frame : list cell) (m2 : mem) (d2 : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      LocPin0SAU.gz_locale_pin0A psegsAUS LOCPS m0 tp -> GzipInterceptorPointerAU.pointer m0 ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m2 LBL fc B RNG2 ->
      inblkA X LB LBL -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
      DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP -> gz_blkA m2 p -> gz_fpA RNG2 p ->
      rw_cells psegsAUS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAUS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAUS m2 ->
      wslotsA m2 (bv_unsigned sp) p (errno_addrA tp) -> eslotsA m2 (bv_unsigned sp) p fl rt ->
      rw_cells psegsAUS m2 (p + 76) [C4 (wz 0)] ->
      rw_cells psegsAUS m2 (p + 104) [C4 c104] -> rw_cells psegsAUS m2 (p + 108) [C4 c108] ->
      0 <= fl <= 5 -> - 2 ^ 31 <= rt < 2 ^ 31 ->
      0 <= DslZlibS.zt_errno (DState.d_t d2) < 2 ^ 31 ->
      (forall (m4 : mem) (b0 : word) (y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         MemFrame.wmono psegsAUS m2 m4 -> mem_inv psegsAUS m4 -> gz_blkA m4 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m4 LBL fc B RNG2 ->
         rw_cells psegsAUS m4 (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS m4 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAUS m4 (p + 76)
           [C4 (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0)] ->
         rw_cells psegsAUS m4 (p + 104) [C4 (if (fl =? 4) && (rt =? 1) then wz 1 else c104)] ->
         rw_cells psegsAUS m4 (p + 108) [C4 (if (fl =? 4) && negb (rt =? 1) then wz 1 else c108)] ->
         (forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 104 <= bv_unsigned x < p + 112) -> m4 x = m2 x) ->
         AddrAUS.d_errmsgstr <= bv_unsigned b0 ->
         bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)))) + 1
           <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
         bytes_at psegsAUS m4 (bv_unsigned b0)
           (map (Z_to_bv 8) (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)) ++ [0])) ->
         evtF psegsAUS RNG2 Q
           (gzc_any (wz GZC_1712) (bv_unsigned sp) gp tp y0 y1 y2 (wz p) s1 b0 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6
              s7 s8 s9 (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) y28 y29 y30 y31 F GZC_1712 fc m4)) ->
      evtF psegsAUS RNG2 Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) t3 t4 t5 t6 F GZC_1572 fc m2).
  Proof.
    intros Q ra sp tp fc0 fc m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p fl rt c104 c108 frame m2 d2 F
           x1 gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
           PRE0 PIN0full ptr0 RP XIN XSB SCH CFG ALN P0 PB GB GF FR FRS STk MI WSL ESL C76 C104 C108 FLR RTR ERR K.
    destruct WSL as (W240 & W120 & W112 & W128).
    destruct ESL as (E160 & E224 & E216 & E144 & E136 & E248 & E232).
    pose proof (proj1 PIN0full) as PIN0.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
     
    assert (CDS : 272 + StrErrorStmtSAU.STRERROR_DEPTH_AU <= CD).
    { first [ pose proof CD_GE as H; pose proof STR_FIT as H2;
              unfold GzWriteSAU.GZCOMP_NOREC_DEPTH_AU,
                     GzWriteSAU.GZCOMP_CALLEES_AU,
                     GzWriteDSAU.GZCOMP_FRAME_AU in H; lia ]. }
    assert (SED0 : 0 <= StrErrorStmtSAU.STRERROR_DEPTH_AU).
    { first [ vm_compute; discriminate ]. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & depth).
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
     
    assert (NOTLR : forall a, GzCallAU.gz_locale_fpA LOCPS (Z_to_bv 64 RATPA) a -> ~ X a).
    { first [ intros a HL HX; destruct (XIN a HX) as (k & Hk & Hr);
              exact (X_OFFL L RNG2 _ _ m2 (GzCallAU.to_ablockS k) a AH2
                       ltac:(unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk)
                       ltac:(unfold GzCallAU.to_ablockS; cbn; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hr; lia) HL) ]. }
     
    assert (J2 : forall (m4 : mem) (v : word),
      v = (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0) ->
      MemFrame.munch [(p + 76, p + 80); (p + 104, p + 108); (p + 108, p + 112)] m2 m4 ->
      MemFrame.wmono psegsAUS m2 m4 -> mem_inv psegsAUS m4 -> gz_blkA m4 p ->
      rw_cells psegsAUS m4 (p + 76) [C4 v] ->
      rw_cells psegsAUS m4 (p + 104) [C4 (if (fl =? 4) && (rt =? 1) then wz 1 else c104)] ->
      rw_cells psegsAUS m4 (p + 108) [C4 (if (fl =? 4) && negb (rt =? 1) then wz 1 else c108)] ->
      rw_cells psegsAUS m4 (errno_addrA tp) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))] ->
      forall y10 y11 y12 y13 y14 y15 : word,
      evtF psegsAUS RNG2 Q
        (gzc_any x1 SP gp tp t0 t1 t2 (wz p) s1 y10 y11 y12 y13 y14 y15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) t3 t4 t5 t6 F
           GzCompPf8AU.GZC_1696 fc m4)).
    { intros m4 v EV MU WM MI4 GB4 C764 C1044 C1084 CE4 y10 y11 y12 y13 y14 y15.
       
      assert (MUh : MemFrame.munch [(p + 8, p + 172)] m2 m4).
      { first [ intros x Hx; apply MU; cbn [MemFrame.outside] in Hx |- *;
                destruct Hx as (Hx & _);
                split; [intros Hr; apply Hx; lia | split; [intros Hr; apply Hx; lia | split; [intros Hr; apply Hx; lia | exact I]]] ]. }
      assert (HS : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m4 LBL fc B RNG2 /\
                   rw_cells psegsAUS m4 (SP - 272) frame /\ stk psegsAUS m4 lo (SP - 272)).
      { first [ exact (gzca_hstoreA ra sp tp fc0 fc m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p frame m2 m4 d2
                         PRE0 RP XIN XSB P0 PB FR FRS STk MUh WM MI4) ]. }
      destruct HS as (RP' & FR4 & ST4).
      pose proof RP' as ((FPK4 & MI4' & STK4 & RX4 & AH4 & LR4 & AP4 & SC4 & EC4 & SR4 & KP4 & RT4 & GL4 & SZ4 & SW4) &
                         XP4 & ND4 & IDS4).
       
      assert (PIN4full : LocPin0SAU.gz_locale_pin0A psegsAUS LOCPS m4 tp).
      { rewrite X1 in PIN0full |- *. eapply (LP0_APRES _ SP _ m0 m4 PIN0full AP4).
        intros x hx [written|sys]. exact (NOTLR x hx written).
        rewrite X1 in sys. exact (LP_XSYS x hx sys). }
       
      destruct PIN4full as (PIN4 & LC0). assert (ptr4 : GzipInterceptorPointerAU.pointer m4).
      { rewrite X1 in AP4. eapply preserve_pointer; [|exact AP4|exact ptr0].
        intros a slot within. destruct (XIN a within) as (k & member & range).
        pose proof (BIMG _ member). unfold GzipInterceptorPointerAU.byte_at in slot. lia. }
      destruct (H_RTPROJ _ _ _ _ _ AH4 RT4 ptr4) as (SCm & AIm).
       
      assert (ESZ4 : shz psegsAUS m4 (errno_addrA tp) 4) by (rewrite EA; exact (E_SHZ m4 GL4)).
       
      apply (GzCompPf8AU.gzc_p1696AU RNG2 Q (errno_addrA tp)
               (DslZlibS.zt_errno (DState.d_t d2)) SP m4 F fc
               x1 gp tp t0 t1 t2 (wz p) s1 y10 y11 y12 y13 y14 y15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
               RIMG RSTK REA RSHE EAP EH ESZ4 CE4 ERR).
      intros y11'.
      pose proof (ErrorStringSiteAU.gzca_scallA GZC_1712 ltac:(split; [vm_compute; discriminate|vm_compute; reflexivity]) ltac:(vm_compute; reflexivity)) as KS.
      unfold ErrorStringSiteAU.gzca_scall_at in KS.
      assert (UL : bv_unsigned (wz LOCPS) = LOCPS).
      { first [ apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit; destruct PIN4 as (_ & LR & _); lia ]. }
      assert (KH : Shadow.KHIGH <= lo).
      { first [ change Shadow.KHIGH with LayoutA.HIGHMEM_LO;
                exact HML
              | (assert (KE : Shadow.KHIGH = LayoutA.HIGHMEM_LO)
                   by (vm_compute; reflexivity); rewrite KE; exact HML) ]. }
      refine (KS RNG2 Q m4 F fc (DslZlibS.zt_errno (DState.d_t d2)) (wz LOCPS) (wz 0) (wz 0) lo SP gp tp t0 t1 t2
                (wz p) s1 y11' y12 y13 y14 y15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) t3 t4 t5 t6
                                ltac:(rewrite X1, H_TP_BIND; reflexivity) ltac:(rewrite H_LOC_BIND; reflexivity) eq_refl HMS S47 _ _ _ _ eq_refl MI4 ST4 STL KH _ _ RIMG _ _ _ _ _).
      -   first [ lia ].
      -   first [ destruct PIN4 as (T & _); exact T ].
      -   first [ destruct PIN4 as (_ & _ & C1 & _); exact C1 ].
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
         
        set (mc := fun x : word => if (LCN <=? bv_unsigned x) && (bv_unsigned x <? LCN + 4) then m3 x else m4 x).
        assert (MCC : forall x : word, LCN <= bv_unsigned x < LCN + 4 -> mc x = m3 x).
        { intros x Hx. unfold mc. replace ((LCN <=? bv_unsigned x) && (bv_unsigned x <? LCN + 4)) with true; [reflexivity |].
          symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        assert (MCO : forall x : word, ~ (LCN <= bv_unsigned x < LCN + 4) -> mc x = m4 x).
        { intros x Hx. unfold mc. destruct ((LCN <=? bv_unsigned x) && (bv_unsigned x <? LCN + 4)) eqn:E; [| reflexivity].
          exfalso. apply andb_true_iff in E. destruct E as (E1 & E2). apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
        assert (WVE : forall (ma mb : mem) (x : word), ma x = mb x -> wview psegsAUS ma x = wview psegsAUS mb x).
        { intros ma mb x E. unfold wview. rewrite E. reflexivity. }
        assert (M3S : forall x : word, ~ (SP - 272 - WS <= bv_unsigned x < SP - 272) -> ~ (LCN <= bv_unsigned x < LCN + 4) ->
                        m3 x = m4 x).
        { intros x H1 H2. apply MU3. cbn [MemFrame.outside]. split; [exact H1 | split; [exact H2 | exact I]]. }
        assert (MUc : MemFrame.munch [(LCN, LCN + 4)] m4 mc).
        { intros x Hx. cbn [MemFrame.outside] in Hx. destruct Hx as (Hx & _). exact (MCO x Hx). }
        assert (WMc : MemFrame.wmono psegsAUS m4 mc).
        { intros x Hw. destruct (Z_le_dec LCN (bv_unsigned x)) as [L1' | L1'];
            [destruct (Z_lt_le_dec (bv_unsigned x) (LCN + 4)) as [L2' | L2'] |].
          - rewrite (WVE mc m3 x (MCC x ltac:(lia))). exact (WM3 x Hw).
          - rewrite (WVE mc m4 x (MCO x ltac:(lia))). exact Hw.
          - rewrite (WVE mc m4 x (MCO x ltac:(lia))). exact Hw. }
        assert (MIc : mem_inv psegsAUS mc).
        { intros a b Hab. destruct (Z_le_dec LCN (bv_unsigned a)) as [L1' | L1'];
            [destruct (Z_lt_le_dec (bv_unsigned a) (LCN + 4)) as [L2' | L2'] |].
          - rewrite (MCC a ltac:(lia)) in Hab. exact (MI3 a b Hab).
          - rewrite (MCO a ltac:(lia)) in Hab. exact (MI4 a b Hab).
          - rewrite (MCO a ltac:(lia)) in Hab. exact (MI4 a b Hab). }
         
        assert (MU3c : MemFrame.munch [(SP - 272 - WS, SP - 272)] m3 mc).
        { intros x Hx. cbn [MemFrame.outside] in Hx. destruct Hx as (Hx & _).
          destruct (Z_le_dec LCN (bv_unsigned x)) as [L1' | L1'];
            [destruct (Z_lt_le_dec (bv_unsigned x) (LCN + 4)) as [L2' | L2'] |].
          - exact (MCC x ltac:(lia)).
          - rewrite (MCO x ltac:(lia)). symmetry. exact (M3S x Hx ltac:(lia)).
          - rewrite (MCO x ltac:(lia)). symmetry. exact (M3S x Hx ltac:(lia)). }
        assert (WM3c : MemFrame.wmono psegsAUS m3 mc).
        { intros x Hw. destruct (Z_le_dec (SP-272-WS) (bv_unsigned x)), (Z_lt_le_dec (bv_unsigned x) (SP-272)).
          - rewrite (WVE mc m4 x (MCO x ltac:(lia))). destruct ST4 as (_ & _ & writable).
            destruct (writable (bv_unsigned x) ltac:(lia)) as [ok _].
            replace (wa (bv_unsigned x)) with x in ok by
              (apply bv_eq; symmetry; apply wa_unsigned; apply bv_unsigned_in_range). exact ok.
          - rewrite (WVE mc m3 x (MU3c x ltac:(cbn; split; [lia|exact I]))). exact Hw.
          - rewrite (WVE mc m3 x (MU3c x ltac:(cbn; split; [lia|exact I]))). exact Hw.
          - rewrite (WVE mc m3 x (MU3c x ltac:(cbn; split; [lia|exact I]))). exact Hw. }
        assert (CNTm : rw_cells psegsAUS m4 LCN [C4 (wz 0)]).
        { first [ unfold StrErrorStmtSAU.strerror_cellsSAU in SCm;
                  destruct SCm as (_ & _ & S3 & _); unfold LCN; rewrite X1; exact S3 ]. }
        assert (CNTc : rw_cells psegsAUS mc LCN [C4 (wz 0)]).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m3 mc _ _ CNT3 MU3c WM3c);
                  cbn; lia ]. }
         
        assert (RPc : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 mc LBL fc B RNG2).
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
        assert (PN : call_preA CD CT L RNG2 mc st0 d2 LB LBL FK ra sp tp fc lo B /\ GzCallAU.gz_locale_pinA psegsAUS LOCPS mc tp).
        { eapply (GzDpostSeqAU.gz_call_pre_nextA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
            rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
            aresv_okS LOCPS L1 N_SYS N_ERRNO LP_APRES LP_XSYS E_ZAPART
            ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)
            CD CT CD CT L RNG RNG2 m0 st0 d0 LB LBL FK ra ra sp tp fc0 lo B X st0 d2 mc LBL fc PRE0 PIN0 RPc).
          - intros a hl. rewrite X1 in hl. exact (NOTLR a hl).
          - lia.
          - exact X3.
          - exact SCH.
          - exact CFG.
          - rewrite ALN. apply Z.le_refl.
          - rewrite ALN. exact X9. }
        assert (STK3 : stk psegsAUS m3 lo SP).
        { first [ destruct (MemFrame.stk_split psegsAUS m4 lo (SP - 272) SP STK4 ltac:(lia)) as (_ & SU);
                  apply (MemFrame.stk_merge psegsAUS m3 lo (SP - 272) SP ST3); [| lia];
                  apply (MemFrame.stk_transport_disjoint psegsAUS _ m4 m3 (SP - 272) SP SU MU3 WM3);
                  cbn; lia ]. }
        assert (CHG : GzCallAU.gz_stk_chgA psegsAUS lo SP mc m3).
        { first [ split;
                  [ intros x Hw;
                    destruct (Z_le_dec LCN (bv_unsigned x)) as [L1' | L1'];
                      [destruct (Z_lt_le_dec (bv_unsigned x) (LCN + 4)) as [L2' | L2'] |];
                    [ rewrite <- (WVE mc m3 x (MCC x ltac:(lia))); exact Hw
                    | rewrite (WVE mc m4 x (MCO x ltac:(lia))) in Hw; exact (WM3 x Hw)
                    | rewrite (WVE mc m4 x (MCO x ltac:(lia))) in Hw; exact (WM3 x Hw) ]
                  | intros x Hx; symmetry; apply MU3c; cbn; split; [lia | exact I] ] ]. }
        assert (RF : call_postA CD sp tp L RNG2 LB LBL FK (fun _ => False) lo mc st0 d2 m3 LBL fc B RNG2).
        { first [ eapply GzDpostSeqAU.gz_call_post_frameA;
                  first [ exact HPF | exact L1 | exact L2 | exact L3 | exact L5 | exact (proj1 PN) | exact CHG | exact MI3
                        | exact STK3 ] ]. }
        assert (RT3 : call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0 d2 m3 LBL fc B RNG2).
        { first [ eapply GzDpostSeqAU.gz_call_post_transA;
                  first [ exact A_TRANS | exact A_MONO | exact A_LIST | exact RPc | exact RF ] ]. }
        assert (RP3 : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc B RNG2).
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
        { eapply (GzHandleSAU.gz_blkA_munch _ m4 m3 p ltac:(lia)); [|exact GB4|exact MU3].
          intros x hx. cbn [MemFrame.outside].
          assert (image : AddrAUS.img_hi <= SHB) by (apply Z.leb_le; reflexivity).
          fold WS LCN. split; [clear - hx HML STL; lia|].
          split; [clear - hx LCI image; lia|exact I]. }
        assert (FR3 : rw_cells psegsAUS m3 (SP - 272) frame).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m4 m3 _ frame FR4 MU3 WM3);
                  rewrite FRS; cbn; lia ]. }
        assert (C763 : rw_cells psegsAUS m3 (p + 76) [C4 v]).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m4 m3 _ _ C764 MU3 WM3); cbn; lia ]. }
        rewrite EV in C763.
        assert (C1043 : rw_cells psegsAUS m3 (p + 104) [C4 (if (fl =? 4) && (rt =? 1) then wz 1 else c104)]).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m4 m3 _ _ C1044 MU3 WM3); cbn; lia ]. }
        assert (C1083 : rw_cells psegsAUS m3 (p + 108) [C4 (if (fl =? 4) && negb (rt =? 1) then wz 1 else c108)]).
        { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m4 m3 _ _ C1084 MU3 WM3); cbn; lia ]. }
        assert (LBK : forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
                        ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 104 <= bv_unsigned x < p + 112) -> m3 x = m2 x).
        { first [ intros x (k & Hk & Hx) H76 H104; pose proof (BIMG k Hk) as HB;
                  assert (BT : ab3_addr k + ab3_size k <= ATOP)
                    by (pose proof (proj2 (proj2 (L3 _ _ _ _ _ _ AH2
                          (ltac:(unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk) :
                             In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))))) as BT0;
                        unfold GzCallAU.to_ablockS in BT0; cbn in BT0; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size; lia);
                  rewrite (M3S x ltac:(lia) ltac:(lia)); apply MU; cbn [MemFrame.outside];
                  split; [exact H76 | split; [intros Hr; apply H104; lia | split; [intros Hr; apply H104; lia | exact I]]] ]. }
        assert (WM23 : MemFrame.wmono psegsAUS m2 m3)
          by exact (MemFrame.wmono_trans psegsAUS m2 m4 m3 WM WM3).
        first [ exact (K m3 b0 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 WM23 MI3 GB3 RP3 FR3 ST3 C763 C1043 C1083 LBK BLO BHI BAT3) ]. }
     
    assert (J1 : forall (m' : mem) (v : word),
      v = (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0) ->
      MemFrame.munch [(p + 76, p + 80)] m2 m' ->
      MemFrame.wmono psegsAUS m2 m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
      rw_cells psegsAUS m' (p + 76) [C4 v] ->
      rw_cells psegsAUS m' (errno_addrA tp) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))] ->
      forall y10 y11 : word,
      evtF psegsAUS RNG2 Q
        (gzc_any x1 SP gp tp t0 t1 t2 (wz p) s1 y10 y11 (wz fl) (wz (shadow_of p + 13)) (wz (shadow_of p + 13)) a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) t3 t4 t5 t6 F
           GzCompPf8AU.GZC_1632 fc m')).
    { intros m' v EV MU1 WM1 MI1 GB1 C761 CE1 y10 y11.
      assert (C1441 : rw_cells psegsAUS m' (SP - 152) [C8 (wz fl)]).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ _ E144 MU1 WM1); cbn; lia ]. }
      assert (C1361 : rw_cells psegsAUS m' (SP - 160) [C8 (wz rt)]).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ _ E136 MU1 WM1); cbn; lia ]. }
      assert (C2481 : rw_cells psegsAUS m' (SP - 240) [C8 (wz (p + 104))]).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ _ E248 MU1 WM1); cbn; lia ]. }
      assert (C2321 : rw_cells psegsAUS m' (SP - 232) [C8 (wz (p + 108))]).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ _ E232 MU1 WM1); cbn; lia ]. }
      assert (C1041 : rw_cells psegsAUS m' (p + 104) [C4 c104]).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ _ C104 MU1 WM1); cbn; lia ]. }
      assert (C1081 : rw_cells psegsAUS m' (p + 108) [C4 c108]).
      { first [ apply (MemFrame.rw_cells_transport psegsAUS _ m2 m' _ _ C108 MU1 WM1); cbn; lia ]. }
      assert (MW1 : MemFrame.munch [(p + 76, p + 80); (p + 104, p + 108); (p + 108, p + 112)] m2 m').
      { first [ intros x Hx; cbn [MemFrame.outside] in Hx; destruct Hx as (H1 & _ & _ & _);
                exact (MU1 x ltac:(cbn [MemFrame.outside]; split; [exact H1 | exact I])) ]. }
      first [
      apply (GzCompPf8AU.gzc_p1632AU RNG2 Q p fl rt SP m' F fc c104 c108
               x1 gp tp t0 t1 t2 (wz p) s1 y10 y11 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               (wz (shadow_of (errno_addrA tp))) (wz (errno_addrA tp)) t3 t4 t5 t6
               RIMG RSTK MI1 P0 GB1 GF ltac:(left; lia) FLR C1361 RTR C2481 C2321 C1041 C1081);
      [  
        intros F4 y10' y11';
        assert (B104 : (fl =? 4) && (rt =? 1) = false) by (destruct (Z.eqb_spec fl 4); [contradiction | reflexivity]);
        assert (B108 : (fl =? 4) && negb (rt =? 1) = false) by (destruct (Z.eqb_spec fl 4); [contradiction | reflexivity]);
        refine (J2 m' v EV MW1 WM1 MI1 GB1 C761 _ _ CE1 y10' y11' _ _ _ a5);
        [ rewrite B104; exact C1041 | rewrite B108; exact C1081 ]
      |  
        intros F4 R1 m'' y10' y11' y14 MU2 WM2 MI2' GB2' C1042 C1082;
        assert (E4 : (fl =? 4) = true) by (apply Z.eqb_eq; exact F4);
        assert (E1 : (rt =? 1) = true) by (apply Z.eqb_eq; exact R1);
        assert (MW2 : MemFrame.munch [(p + 76, p + 80); (p + 104, p + 108); (p + 108, p + 112)] m2 m'')
          by (intros x Hx; cbn [MemFrame.outside] in Hx; destruct Hx as (H1 & H2 & H3 & _);
              rewrite (MU2 x ltac:(cbn [MemFrame.outside]; split; [exact H2 | split; [exact H3 | exact I]]));
              exact (MU1 x ltac:(cbn [MemFrame.outside]; split; [exact H1 | exact I])));
        assert (C762 : rw_cells psegsAUS m'' (p + 76) [C4 v])
          by (apply (MemFrame.rw_cells_transport psegsAUS _ m' m'' _ _ C761 MU2 WM2); cbn; lia);
        assert (CE2 : rw_cells psegsAUS m'' (errno_addrA tp) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))])
          by (apply (MemFrame.rw_cells_transport psegsAUS _ m' m'' _ _ CE1 MU2 WM2); cbn; lia);
        refine (J2 m'' v EV MW2 (MemFrame.wmono_trans psegsAUS m2 m' m'' WM1 WM2)
                  MI2' GB2' C762 _ _ CE2 y10' y11' _ _ _ y14);
        [ rewrite E4, E1; exact C1042 | rewrite E4, E1; exact C1082 ]
      |  
        intros F4 R1 m'' y10' y11' y14 MU2 WM2 MI2' GB2' C1042 C1082;
        assert (E4 : (fl =? 4) = true) by (apply Z.eqb_eq; exact F4);
        assert (E1 : (rt =? 1) = false) by (apply Z.eqb_neq; exact R1);
        assert (MW2 : MemFrame.munch [(p + 76, p + 80); (p + 104, p + 108); (p + 108, p + 112)] m2 m'')
          by (intros x Hx; cbn [MemFrame.outside] in Hx; destruct Hx as (H1 & H2 & H3 & _);
              rewrite (MU2 x ltac:(cbn [MemFrame.outside]; split; [exact H2 | split; [exact H3 | exact I]]));
              exact (MU1 x ltac:(cbn [MemFrame.outside]; split; [exact H1 | exact I])));
        assert (C762 : rw_cells psegsAUS m'' (p + 76) [C4 v])
          by (apply (MemFrame.rw_cells_transport psegsAUS _ m' m'' _ _ C761 MU2 WM2); cbn; lia);
        assert (CE2 : rw_cells psegsAUS m'' (errno_addrA tp) [C4 (wz (DslZlibS.zt_errno (DState.d_t d2)))])
          by (apply (MemFrame.rw_cells_transport psegsAUS _ m' m'' _ _ CE1 MU2 WM2); cbn; lia);
        refine (J2 m'' v EV MW2 (MemFrame.wmono_trans psegsAUS m2 m' m'' WM1 WM2)
                  MI2' GB2' C762 _ _ CE2 y10' y11' _ _ _ y14);
        [ rewrite E4, E1; exact C1042 | rewrite E4, E1; exact C1082 ] ] ]. }
     
    first [
    apply (GzCompPf8AU.gzc_p1572AU RNG2 Q p (errno_addrA tp)
             (DslZlibS.zt_errno (DState.d_t d2)) fl SP m2 F fc (wz 0)
             x1 gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
             RIMG RSTK REA RSHE MI S47 HMS P0 GB GF ltac:(left; lia) EAP EAM ESZ EPD ESD EC2 ERR
             E144 E160 E224 E216 W120 W112 C76);
    [ intros E m' y10 y11 MUs WMs MIs GBs C76s CEs;
      exact (J1 m' (wz 1) ltac:(rewrite E; reflexivity) MUs WMs MIs GBs C76s CEs y10 y11)
    | intros NE y10 y11;
      exact (J1 m2 (wz 0) ltac:(destruct (Z.eqb_spec (DslZlibS.zt_errno (DState.d_t d2)) 11); [contradiction | reflexivity])
               (MemFrame.munch_refl _ _)
               (MemFrame.wmono_refl psegsAUS _) MI GB C76 EC2 y10 y11) ] ].
  Qed.
End Compression.
