(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzCompKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectCallA.
 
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

Lemma gzca_outside_blk_ivlsA : forall (L : N -> option ablk3) (ids : list N) (x : Z),
    (forall d kd, In d ids -> L d = Some kd -> ~ (ab3_addr kd <= x < ab3_addr kd + ab3_size kd)) ->
    MemFrame.outside
      (ZdDeflRepA.blk_ivlsA L ids) x.
  Proof.
    intros L ids x. induction ids as [|d ids IH]; intros H.
    - exact I.
    - unfold ZdDeflRepA.blk_ivlsA in *. cbn [flat_map].
      assert (H' : forall d0 kd, In d0 ids -> L d0 = Some kd -> ~ (ab3_addr kd <= x < ab3_addr kd + ab3_size kd))
        by (intros d0 kd Hin E; exact (H d0 kd (or_intror Hin) E)).
      specialize (IH H').
      destruct (L d) as [kd|] eqn:E.
      + cbn [app MemFrame.outside].
        split; [exact (H d kd (or_introl eq_refl) E)| exact IH].
      + exact IH.
  Qed.

  

  Lemma gzca_buf_asan_subA : forall (m : mem) (RNG : footprint) (P n P' n' : Z),
    TrampSysStmt2SA.buf_asanA m RNG P n ->
    0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
    TrampSysStmt2SA.buf_asanA m RNG P' n'.
  Proof.
    intros m RNG P n P' n' H HP H1 H2 H3.
    destruct (Z.eq_dec n' 0) as [E|E]; [left; exact E|].
    destruct H as [H0 | (SZ & AW & WS & RG)]; [exfalso; lia|].
    right. split; [| split; [| split]].
    - exact (A_uwbodyFS.shz_sub m P n P' n' SZ HP H1 ltac:(lia) H3).
    - exact (A_uwbodyFS.asan_win_sub m P n P' n' AW H1 H2 H3).
    - exact (A_uwbodyFS.win_shad_rng_sub RNG P n P' n' WS HP H1 H2 H3).
    - exact (ExecF.rng_sub RNG P n P' n' RG H1 H3).
  Qed.

  

  Lemma gzca_dstep_callA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNGk : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p NI av fd : Z) (ag : word) (bs : list Z) (frame : list cell) (mk : mem) (dk : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 dk mk LBL fc0 B RNGk ->
      (forall a, X a -> exists k, In k (LB ++ LBL) /\ ab3_addr k <= a < ab3_addr k + ab3_size k) ->
      (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP -> gz_blkA mk p -> gz_fpA RNGk p ->
      0 < av < 2 ^ 31 -> -2 ^ 31 <= fd < 2 ^ 31 -> 0 < NI ->
      (forall a, NI <= a < NI + av -> ~ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a) ->
      (NI + av <= lo \/ bv_unsigned sp <= NI) -> (NI + av <= p \/ p + 248 <= NI) ->
      length bs = Z.to_nat av -> Forall (fun b => 0 <= b < 256) bs ->
      rw_cells psegsAS mk (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS mk lo (bv_unsigned sp - FRAME_A) ->
      rw_cells psegsAS mk (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
      rw_cells psegsAS mk (p + 136) [C8 (wz NI)] -> rw_cells psegsAS mk (p + 144) [C4 (wz av)] ->
      rw_cells psegsAS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsAS mk (p + 76) [C4 ag] ->
      bytes_at psegsAS mk NI (map (Z_to_bv 8) bs) ->
      TrampSysStmt2SA.buf_asanA mk RNGk NI av ->
      (forall (r e' : Z) (s' : SysState.sysS) (m2 : mem)
              (y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)
           (Prelim.zlength (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)) false = (r, e', s') ->
         call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0
           (zexitP (ZHooksS.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk)
           m2 LBL fc0 B RNGk ->
         rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAS m2 (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
         mem_inv psegsAS m2 -> MemFrame.wmono psegsAS mk m2 -> gz_blkA m2 p ->
         rw_cells psegsAS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsAS m2 (p + 144) [C4 (wz av)] ->
         rw_cells psegsAS m2 (p + 28) [C4 (wz fd)] -> rw_cells psegsAS m2 (p + 76) [C4 (wz 0)] ->
         bytes_at psegsAS m2 NI (map (Z_to_bv 8) bs) ->
         TrampSysStmt2SA.buf_asanA m2 RNGk NI av ->
         (forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> m2 x = mk x) ->
         evtF psegsAS RNGk Q
           (gzc_any (wz GZC_364) (bv_unsigned sp) gp tp y0 y1 y2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz r)
              y11 y12 y13 y14 y15 y16 y17 (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28))
              (wz (shadow_of p + 3)) (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9))
              (wz (shadow_of p + 17)) y28 y29 y30 y31 F GZC_364 fc0 m2)) ->
      evtF psegsAS RNGk Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) a0 a1 a2 a3 a4 a5 a6 a7
           (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
           (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17))
           t3 t4 t5 t6 F GZC_288 fc0 mk).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p NI av fd ag bs frame mk dk F
           x1 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6
           PRE0 RP XIN XSB SCH CFG ALN P0 PB GB GF AVR FDR NI0 NXS HPOS HPOSP BSL BSR FR FRS STk C120 C136 C144 C28 C76
           BAT BA K.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
     
    assert (CDF : 288 + 4176 <= CD).
    { pose proof CD_GE as H. pose proof TSW_FIT as H2.
      unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
             GzWriteSA.GZCOMP_CALLEES_A in H.
      unfold TrampSysStmt2SA.WRITE_DEPTH_A,
             TrampSysStmt.WRITE_DEPTH,
             TrampSysStmt2SA.SYS_ICPT_STK,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in H2.
      unfold GzWriteDSA.GZCOMP_FRAME_A in H.
      (first [clear - AVR BSL CD DEFL_DEPTH_A ERRNO_DEPTH_A FREE_DEPTH_A FRS GZERROR_DEPTH_A H H2 H_ERRPLACE MEMSET_DEPTH_A RATPA STRERR_DEPTH_A TMALLOC_DEPTH_A TSWRITE_DEPTH_A av bs errno_addrA frame ra rc sp; lia | lia]). }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by (first [clear - AVR B BSL FRS H_ERRPLACE P5 RATPA SP SPR X2 X5 av bs errno_addrA frame ra rc sp; lia | lia]).
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; (first [clear - BSL FRS P9 RATPA SP SPR av bs errno_addrA frame lo ra rc sp; lia | lia])).
    assert (STL : lo <= SP - 288 - 4176) by (first [clear - AVR BSL CD CDF FRS H_ERRPLACE LD RATPA SP SPR av bs errno_addrA frame lo ra rc sp; lia | lia]).
    assert (RIMG : rng RNGk AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
     
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (ILO : 0 < AddrAS.img_lo) by (vm_compute; reflexivity).
    assert (IHA : AddrAS.img_hi <= ATOP).
    { let v := eval vm_compute in AddrAS.img_hi in change AddrAS.img_hi with v. (first [clear - ALO BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]). }
    assert (HMS : LayoutA.HIGHMEM_LO <= SP - 288).
    { unfold LayoutA.HIGHMEM_LO. (first [clear - AVR BSL FRS H_ERRPLACE LA RATPA SP SPR STL X2 av bs errno_addrA frame lo ra rc sp; lia | lia]). }
     
    assert (EA : errno_addrA tp = errno_addrA (wz RATPA)) by (rewrite X1; reflexivity).
    pose proof H_ERRPLACE as (EP1 & EP2 & EP3).
     
    assert (RSTK : rng RNGk (SP - 288) 288).
    { destruct P15 as (R1 & _ & _ & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK).
      - apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo) (SP - 288) 288 R1); (first [clear - BSL FRS L RATPA SP SPR STL X12 av bs errno_addrA frame lo ra rc sp; lia | lia]).
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_atop. (first [clear - AVR BSL FRS H_ERRPLACE LA RATPA SP SPR STL av bs errno_addrA frame lo ra rc sp; lia | lia]). }
    assert (REA : rng RNGk (errno_addrA tp) 4).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK P16).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img.
      eapply Z.le_trans; [rewrite EA; exact EP2 |]. vm_compute. discriminate. }
    assert (RSHE : rng RNGk (shadow_of (errno_addrA tp)) 1).
    { rewrite EA.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK).
      -  
        destruct P15 as (_ & _ & _ & R4).
        apply (ExecF.rng_sub RNG _ _ _ 1 R4);
          unfold ShadowA.shadow_of;
          rewrite !Z.shiftr_div_pow2 by (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]); change (2 ^ 3) with 8;
          assert (IH8 : AddrAS.img_hi mod 8 = 0) by (vm_compute; reflexivity);
          Z.div_mod_to_equations; (first [clear - AVR BSL EP1 EP2 EP3 FRS H H0 H14 H4 H5 H9 IH8 LA PB RATPA SP SPR STL av bs errno_addrA frame lo p q q0 q1 q2 r r0 r1 r2 rc sp; lia | lia]).
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_low.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
               ABase.AIMG_HI,
               ShadowA.shadow_of, ShadowA.SHB.
        rewrite !Z.shiftr_div_pow2 by (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]). change (2 ^ 3) with 8.
        assert (IH8 : AddrAS.img_hi mod 8 = 0) by (vm_compute; reflexivity).
        Z.div_mod_to_equations. (first [clear - AVR BSL EP2 FRS H H0 H4 IH8 LA PB RATPA SP SPR STL av bs errno_addrA frame lo p q q0 r r0 rc sp; lia | lia]). }
     
    assert (NXP : forall a, p <= a < p + 248 -> ~ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). rewrite X1.
      apply (X_OFFH L RNGk _ _ mk (GzCallA.to_ablockS k) a AH2).
      - unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk.
      - unfold GzCallA.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hr. (first [clear - BSL FRS Hr RATPA SP SPR a av bs errno_addrA frame k ra rc sp; lia | lia]). }
    assert (EPD : errno_addrA tp + 4 <= p \/ p + 248 <= errno_addrA tp).
    { destruct (Z_lt_ge_dec (errno_addrA tp + 3) p) as [H | H]; [left; (first [clear - BSL FRS H RATPA SP SPR av bs errno_addrA frame p ra rc sp tp; lia | lia]) |].
      destruct (Z_lt_ge_dec (errno_addrA tp) (p + 248)) as [H' | H']; [| right; (first [clear - BSL FRS H' RATPA SP SPR av bs errno_addrA frame p ra rc sp tp; lia | lia])].
      exfalso. apply (NXP (Z.max p (errno_addrA tp))); [(first [clear - AVR BSL FRS H' H_ERRPLACE RATPA SP SPR av bs errno_addrA frame p ra rc sp tp; lia | lia]) |].
      unfold GzCallA.gz_xsysA. right; left. (first [clear - AVR BSL FRS H H_ERRPLACE RATPA SP SPR av bs errno_addrA frame p ra rc sp tp; lia | lia]). }
    assert (EAP : 0 < errno_addrA tp) by (rewrite EA; (first [clear - BSL FRS H_ERRPLACE RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])).
    assert (EAM : LayoutA.amem_rng (errno_addrA tp) 4) by (rewrite EA; exact E_AMEM).
    assert (ESZ : shz psegsAS mk (errno_addrA tp) 4) by (rewrite EA; exact (E_SHZ mk GL2)).
    assert (ESD : errno_addrA tp + 4 <= SP - 288 \/ SP <= errno_addrA tp) by (left; rewrite EA; (first [clear - AVR BSL EP2 EP3 FRS H_ERRPLACE LA RATPA SP SPR STL X2 av bs errno_addrA frame lo ra rc sp; lia | lia])).
     
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.GzipDirectCallA.gzc_p288A RNGk Q p (errno_addrA tp) av NI fd SP mk F fc0 (wz (DslZlibS.zt_errno (DState.d_t dk))) ag
             x1 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (2 ^ 31 - 1)) s9 t3 t4 t5 t6
             RIMG RSTK REA RSHE MI2 S47 HMS P0 GB GF ltac:(left; (first [clear - AVR BSL FRS H_ERRPLACE LA PB RATPA SP SPR STL av bs errno_addrA frame lo p ra rc sp; lia | lia])) EAP EAM ESZ EPD ESD EC2 C120 C76 C144 AVR C136 C28 FDR).
    intros m1 MU1 WM1 MI1 GB1 CE1 C76' C144' C136' C28'.
     
    pose proof (GzCompKitSA.gzca_wcall168A sys_cellsA errno_addrA RATPA H_SYSC H_EADDR H_WRITE) as KW.
    unfold GzCompKitSA.gzca_wcall_at in KW.
     
    assert (WD : TrampSysStmt2SA.WRITE_DEPTH_A = 4176).
    { first [ vm_compute; reflexivity | fail ]. }
    assert (WMX : GzWrite_m.WMAX = 2 ^ 30).
    { first [ vm_compute; reflexivity | fail ]. }
    assert (SEI : TrampSysStmt.SYS_END AddrAS.d_fabsent <= AddrAS.img_hi).
    { first [ vm_compute; discriminate | fail ]. }
    assert (PSE : TrampSysStmt.PLAN_TAB AddrAS.d_fabsent < TrampSysStmt.SYS_END AddrAS.d_fabsent).
    { first [ vm_compute; reflexivity | fail ]. }
    pose proof (H_EADDR tp) as HET.
     
    assert (NIR : NI + av <= 2 ^ 64).
    { first [ destruct BAT as (_ & B1 & _); rewrite length_map, BSL in B1; (first [clear - AVR B1 BSL FRS H_ERRPLACE NI RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) | fail ]. }
    assert (NIU : bv_unsigned (wz NI) = NI).
    { first [ apply wa_unsigned; (first [clear - AVR BSL FRS H_ERRPLACE NI NI0 NIR RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])
            | apply wa_unsigned; change (2 ^ 64) with 18446744073709551616 in NIR |- *; lia
            | fail ]. }
    assert (WSL : TrampSysStmt.write_src_len (Z.min av (2 ^ 30)) = Z.min av (2 ^ 30)).
    { first [ unfold TrampSysStmt.write_src_len;
              assert (SMX : 2 ^ 31 <= SysState.SSIZE_MAX) by (vm_compute; discriminate);
              assert (MRW : 2 ^ 30 <= SysState.MAX_RW_COUNT) by (vm_compute; discriminate);
              rewrite Z.gtb_ltb; destruct (Z.ltb_spec SysState.SSIZE_MAX (Z.min av (2 ^ 30))) as [H | H]; [(first [clear - AVR BSL FRS H H_ERRPLACE RATPA SMX SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) |];
              unfold SysState.zmin;
              first [ fail
                    | destruct (Z.leb_spec (Z.min av (2 ^ 30)) SysState.MAX_RW_COUNT); fail
                    | destruct (Z.ltb_spec (Z.min av (2 ^ 30)) SysState.MAX_RW_COUNT); (first [clear - AVR BSL FRS H0 H_ERRPLACE MRW RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])
                    | destruct (Z.leb_spec SysState.MAX_RW_COUNT (Z.min av (2 ^ 30))); lia
                    | destruct (Z.ltb_spec SysState.MAX_RW_COUNT (Z.min av (2 ^ 30))); lia ]
            | fail ]. }
    assert (LENP : Z.of_nat (length (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs))) = Z.min av (2 ^ 30)).
    { first [ unfold GzWrite_m.zfirst; rewrite length_map, length_firstn, BSL, WMX; (first [clear - AVR BSL FRS H_ERRPLACE RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) | fail ]. }
     
    assert (EBD : errno_addrA tp + 4 <= NI \/ NI + av <= errno_addrA tp).
    { first [ destruct (Z_lt_ge_dec (errno_addrA tp + 3) NI) as [H | H]; [left; (first [clear - BSL FRS H NI RATPA SP SPR av bs errno_addrA frame ra rc sp tp; lia | lia]) |];
              destruct (Z_lt_ge_dec (errno_addrA tp) (NI + av)) as [H' | H']; [| right; (first [clear - BSL FRS H' NI RATPA SP SPR av bs errno_addrA frame ra rc sp tp; lia | lia])];
              exfalso; apply (NXS (Z.max NI (errno_addrA tp))); [(first [clear - AVR BSL EA EP2 FRS H' H_ERRPLACE NI NI0 PSE RATPA SEI SP SPR WMX av bs errno_addrA frame ra rc sp tp; lia | lia]) |];
              unfold GzCallA.gz_xsysA; right; left; (first [clear - AVR BSL FRS H H_ERRPLACE NI RATPA SP SPR WMX av bs errno_addrA frame ra rc sp tp; lia | lia])
            | fail ]. }
    assert (SBD : TrampSysStmt.SYS_END AddrAS.d_fabsent <= NI \/ NI + av <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
    { first [ destruct (Z_lt_ge_dec (TrampSysStmt.SYS_END AddrAS.d_fabsent - 1) NI) as [H | H]; [left; (first [clear - BSL FRS H NI RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) |];
              destruct (Z_lt_ge_dec (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) (NI + av)) as [H' | H']; [| right; (first [clear - BSL FRS H' NI RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])];
              exfalso; apply (NXS (Z.max NI (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent))); [(first [clear - AVR BSL EP2 FRS H' H_ERRPLACE NI NI0 PSE RATPA SEI SP SPR WMX av bs errno_addrA frame ra rc sp; lia | lia]) |];
              unfold GzCallA.gz_xsysA; left; apply S_FPR; (first [clear - AVR BSL FRS H H_ERRPLACE NI PSE RATPA SP SPR WMX av bs errno_addrA frame ra rc sp; lia | lia])
            | fail ]. }
     
    assert (BP : bytes_at psegsAS mk NI (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs))).
    { first [ unfold GzWrite_m.zfirst; rewrite <- firstn_map; pose proof BAT as B0;
              rewrite <- (firstn_skipn (Z.to_nat (Z.min av GzWrite_m.WMAX)) (map (Z_to_bv 8) bs)) in B0;
              apply bytes_at_app in B0; exact (proj1 B0)
            | fail ]. }
    

    pose proof HMS as HMS0. unfold LayoutA.HIGHMEM_LO in HMS0.
    assert (U288 : bv_unsigned (wz (SP - 288)) = SP - 288).
    { first [ apply wa_unsigned; (first [clear - BSL FRS HMS0 RATPA S47 SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) | fail ]. }
    assert (AL16 : (SP - 288) mod 16 = 0).
    { first [ replace (SP - 288) with (SP + (-18) * 16) by (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]); rewrite Z.mod_add by (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]); exact X2
            | fail ]. }
     
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| (first [clear - BSL FRS Hr RATPA SP SPR a av bs errno_addrA frame k ra rc sp; lia | lia])].
      unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (P47 : p + 248 <= 2 ^ 47).
    { first [ destruct GB as (_ & _ & G3); unfold LayoutA.amem_rng, SHB in G3; (first [clear - AVR BSL FRS HMS0 H_ERRPLACE PB RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia])
            | fail ]. }
     
    assert (MU1f : MemFrame.munch
                     [(errno_addrA tp, errno_addrA tp + 4); (p + 76, p + 77); (p + 77, p + 78); (p + 78, p + 79); (p + 79, p + 80)]
                     mk m1).
    { first [ refine (MemFrame.munch_weaken _ _ mk m1 _ MU1);
              intros x Hx; cbn [MemFrame.outside] in Hx |- *;
              destruct Hx as (H1 & H2 & H3 & H4 & H5 & _); split; [exact H1 |]; split; [(first [clear - BSL FRS H2 H3 H4 H5 RATPA SP SPR av bs errno_addrA frame p ra rc sp x; lia | lia]) | exact I]
            | fail ]. }
    assert (SWOK1 : GzCallA.gz_swr_okA errno_addrA sys_fpA (GzCallA.gz_blocksA LB LBL FK) lo SP tp
                      [(errno_addrA tp, errno_addrA tp + 4); (p + 76, p + 77); (p + 77, p + 78); (p + 78, p + 79); (p + 79, p + 80)]).
    { first [ unfold GzCallA.gz_swr_okA;
              apply Forall_cons; [right; right; right; cbn [fst snd]; (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp tp; lia | lia]) |];
              apply Forall_cons; [right; left; destruct (BOK (p + 76) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
              apply Forall_cons; [right; left; destruct (BOK (p + 77) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
              apply Forall_cons; [right; left; destruct (BOK (p + 78) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
              apply Forall_cons; [right; left; destruct (BOK (p + 79) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                  split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
              apply Forall_nil
            | fail ]. }
     
    first [ pose proof (SW_AHEAP L RNGk _ _ mk m1 lo SP _ tp AH2 X1 P9 S47 MU1f WM1 SWOK1) as AH1 ].
    first [ pose proof (SW_RT L RNGk _ _ mk m1 lo SP _ tp RT2 AH2 X1 P9 S47 MU1f WM1 SWOK1) as RT1 ].
    first [ pose proof (SW_GLOB L RNGk _ _ mk m1 lo SP _ tp GL2 AH2 X1 P9 S47 MU1f WM1 SWOK1) as GL1 ].
    first [ pose proof (SW_STKSH L RNGk _ _ mk m1 lo SP _ tp CD SZ2 SW2 AH2 X1 P9 S47 LD MU1f WM1 SWOK1) as SK1
          ].
     
    assert (SKI : StackA.stk_shz0 psegsAS m1 (SP - 288) 4176).
    { first [ destruct SK1 as [SK1a _];
              unfold StackA.stk_shz0 in *;
              apply (ShadowKitA.shz0_sub psegsAS m1 (SP - CD) CD (SP - 288 - 4176) 4176);
              first [exact SK1a | (first [clear - AVR BSL CD CDF FRS HMS0 H_ERRPLACE LA LD RATPA S47 SP SPR av bs errno_addrA frame lo ra rc sp; lia | lia])]
            | fail ]. }
     
    assert (FP0K : GzCallA.gz_fp0A AddrAS.img_lo AddrAS.img_hi L RNGk lo).
    { first [ apply (GzDpostSeqA.gz_fp0A_fpkA AddrAS.img_lo AddrAS.img_hi L RNG RNGk lo);
              [ vm_compute; discriminate | vm_compute; discriminate | exact LA | exact FPK | exact P15 ]
            | fail ]. }
    assert (CS8 : forall w : word, Z.of_nat (cells_size [C8 w]) = 8).
    { first [ intros; reflexivity | fail ]. }
    assert (CS4 : forall w : word, Z.of_nat (cells_size [C4 w]) = 4).
    { first [ intros; reflexivity | fail ]. }
     
    assert (PSD : TrampSysStmt.SYS_END AddrAS.d_fabsent <= p \/ p + 248 <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
    { first [ destruct (Z_lt_ge_dec (TrampSysStmt.SYS_END AddrAS.d_fabsent - 1) p) as [H | H]; [left; (first [clear - BSL FRS H RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]) |];
              destruct (Z_lt_ge_dec (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) (p + 248)) as [H' | H']; [| right; (first [clear - BSL FRS H' RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia])];
              exfalso; apply (NXP (Z.max p (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent))); [(first [clear - AVR BSL FRS H' HMS0 H_ERRPLACE RATPA SP SPR WMX av bs errno_addrA frame p ra rc sp; lia | lia]) |];
              unfold GzCallA.gz_xsysA; left; apply S_FPR; (first [clear - AVR BSL FRS H HMS0 H_ERRPLACE PSE RATPA SP SPR WMX av bs errno_addrA frame p ra rc sp; lia | lia])
            | fail ]. }
     
    assert (AMe : LayoutA.amem_rng (errno_addrA tp) (errno_addrA tp + 4 - errno_addrA tp)).
    { first [ replace (errno_addrA tp + 4 - errno_addrA tp) with 4 by (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp tp; lia | lia]); exact EAM | fail ]. }
    assert (AMp : forall a b, p <= a -> b <= p + 248 -> a <= b ->
                    LayoutA.amem_rng a (b - a)).
    { first [ intros a b H1 H2 H3; destruct GB as (_ & _ & G3); clear - H1 H2 H3 G3;
              unfold LayoutA.amem_rng in *; (first [clear - G3 H1 H2 a b p; lia | lia])
            | fail ]. }
    assert (NI47 : NI + av + 8 <= 2 ^ 47).
    { first [ destruct BA as [E | (_ & (AMB & _) & _)]; [(first [clear - AVR BSL E FRS NI RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) |];
              unfold LayoutA.amem_rng, SHB in AMB; (first [clear - AMB BSL FRS NI RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])
            | fail ]. }
    assert (AMst : LayoutA.amem_rng (SP - 288 - 4176) (SP - 288 - (SP - 288 - 4176))).
    { first [ unfold LayoutA.amem_rng; right;
              unfold LayoutA.HIGHMEM_LO in *; (first [clear - AVR BSL FRS HMS H_ERRPLACE LA RATPA S47 SP SPR STL X2 av bs errno_addrA frame lo ra rc sp; lia | lia])
            | fail ]. }
    assert (AMsy : LayoutA.amem_rng (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
                     (TrampSysStmt.SYS_END AddrAS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)).
    { first [ unfold LayoutA.amem_rng; left; split; vm_compute; discriminate
            | fail ]. }
     
    assert (SHAP : forall P n lo' hi', 0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> lo' <= hi' ->
              LayoutA.amem_rng lo' (hi' - lo') ->
              shadow_of P + Z.of_nat (nshz P n) <= lo' \/ hi' <= shadow_of P).
    { first [ intros P n lo' hi' HP Hn HPn HL HA;
              unfold LayoutA.amem_rng,
                     LayoutA.HIGHMEM_LO in HA;
              unfold shadow_of, nshz; rewrite ?Z.shiftr_div_pow2 by (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]); try change (2 ^ 3) with 8;
              assert (D1 : P / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; (first [clear - BSL FRS Hn P RATPA SP SPR av bs errno_addrA frame n ra rc sp; lia | lia]));
              assert (D2 : 0 <= P / 8) by (apply Z.div_pos; (first [clear - BSL FRS HP P RATPA SP SPR av bs errno_addrA frame n ra rc sp; lia | lia]));
              assert (D3 : (P + n - 1) / 8 < 2 ^ 44) by (apply Z.div_lt_upper_bound; (first [clear - BSL FRS HP HPn P RATPA SP SPR av bs errno_addrA frame n ra rc sp; lia | lia]));
              unfold SHB in *; clear - HP Hn HPn HL HA D1 D2 D3; (first [clear - D1 D3 HA HP Hn P hi' lo' n; lia | lia])
            | fail ]. }
     
    refine (KW RNGk Q m1 F fc0 (DslZlibS.zt_sys (DState.d_t dk)) (wz 0) fd (Z.min av (2 ^ 30))
              (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)) lo SP gp tp t0 t1 t2 _ _ (wz NI)
              a3 a4 a5 a6 a7 _ _ _ _ _ _ _ _ _ _ t3 t4 t5 t6
              HMS S47 _ CE1 _ _ _ _ _ MI1 _ _ _ _ _ _ EAM _ RIMG _ REA _).
     
    all: try (solve [(clear - AVR BSL EA EBD EP1 EP2 EP3 EPD E_SAPART FDR FRS HET HMS0 HPOS HPOSP H_ERRPLACE LA NI NI0 NIU P0 PB PSD PSE RATPA SBD SEI SP SPR STL WD WMX WSL X2 av bs errno_addrA fd frame lo p ra rc sp tp; lia)]).
     
    all: try (solve [apply (MemFrame.stk_transport_disjoint psegsAS _ mk m1 lo (SP - 288) STk MU1 WM1);
                     cbn; (first [clear - AVR BSL EA EP2 FRS HMS0 H_ERRPLACE LA PB PSE RATPA SEI SP SPR av bs errno_addrA frame lo p ra rc sp tp; lia | lia])]).
     
    all: try (solve [intros _; rewrite NIU, WSL; repeat split; (clear - AVR BSL FRS HMS0 H_ERRPLACE LENP NI NI0 NI47 RATPA SP SPR av bs errno_addrA frame ra rc sp; lia)]).
     
    all: try (solve [intros _; rewrite NIU; split;
                     [ apply (bytes_at_transport psegsAS _ mk m1 NI _ BP MU1);
                       rewrite LENP; remember (Z.min av (2 ^ 30)) as n0 eqn:EN0; cbn; (first [clear - AVR BSL EA EBD EN0 EP1 EP2 EPD E_SAPART FRS HMS0 HPOSP H_ERRPLACE LA NI NI0 P0 PB PSD PSE RATPA SBD SEI SP SPR STL WMX av bs errno_addrA frame lo n0 p ra rc sp tp; lia | lia])
                     | rewrite WSL; (first [clear - AVR BSL FRS HMS0 H_ERRPLACE LENP RATPA SP SPR WMX av bs errno_addrA frame ra rc sp; lia | lia]) ]]).
     
    all: try (solve [destruct P15 as (R1 & _ & _ & _);
                     apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK);
                     [ apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo) lo (SP - 288 - lo) R1); (first [clear - BSL FRS L RATPA SP SPR X12 av bs errno_addrA frame lo ra rc sp; lia | lia])
                     | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_atop; (first [clear - BSL FRS LA RATPA SP SPR av bs errno_addrA frame lo ra rc sp; lia | lia]) ]]).
    - 

      first [ apply (proj2 (H_SYSC m1 _)); apply (proj1 (H_SYSC mk _)) in SC2;
              refine (SysCellsP.sys_cells_magree psegsAS AddrAS.d_fabsent _ mk m1 _
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree_of_munch psegsAS _ mk m1 MU1 WM1) _ SC2);
              intros a Ha; cbn [MemFrame.outside];
              split; [| split; [| exact I]]; intros Hr;
              [ rewrite EA in Hr; pose proof E_SAPART as ESA; destruct ESA; (first [clear - AVR BSL FRS H HMS0 H_ERRPLACE Ha Hr PSE RATPA SP SPR a av bs errno_addrA frame ra rc sp; lia | lia])
              | apply (NXP a); [(first [clear - BSL FRS Hr RATPA SP SPR a av bs errno_addrA frame p ra rc sp; lia | lia]) | unfold GzCallA.gz_xsysA; left; apply S_FPR; (first [clear - BSL FRS Ha RATPA SP SPR a av bs errno_addrA frame ra rc sp; lia | lia])] ]
            | fail ].
    -  
      first [ eapply GzCompKitSA.gzca_sys_icptA;
              first [ exact AH1 | exact RT1 | exact GL1 | exact FP0K | eassumption
                    | (rewrite U288; exact AL16) | (rewrite U288, WD; exact SKI)
                    | (rewrite U288, WD; unfold LayoutA.HIGHMEM_LO in *; (first [clear - AVR BSL FRS HMS H_ERRPLACE LA RATPA SP SPR STL X2 av bs errno_addrA frame lo ra rc sp; lia | lia]))
                    | (rewrite U288; (first [clear - BSL FRS RATPA S47 SP SPR av bs errno_addrA frame ra rc sp; lia | lia])) | (first [clear - AVR BSL FRS HMS0 H_ERRPLACE LA RATPA SP SPR av bs errno_addrA frame lo ra rc sp; lia | lia])
                    | fail ]
            | fail ].
    -  
      intros _.
      first [ rewrite NIU, WSL;
              pose proof (gzca_buf_asan_subA mk RNGk NI av NI (Z.min av (2 ^ 30)) BA ltac:((first [clear - BSL FRS NI NI0 RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])) ltac:((first [clear - BSL FRS NI RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])) ltac:((first [clear - AVR BSL FRS HMS0 H_ERRPLACE RATPA SP SPR WMX av bs errno_addrA frame ra rc sp; lia | lia])) ltac:((first [clear - AVR BSL FRS HMS0 H_ERRPLACE NI RATPA SP SPR WMX av bs errno_addrA frame ra rc sp; lia | lia]))) as BS;
              destruct BS as [E | (SZ & AW & WS & RG)]; [left; exact E |]; right;
              assert (AW' := AW); destruct AW' as (AM & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW);
              split; [| split; [| split; [exact WS | exact RG]]];
              [ refine (A_uwbodyFS.shz_munch _ mk m1 NI (Z.min av (2 ^ 30)) _ _ SZ MU1 _);
                [ (first [clear - BSL FRS NI NI0 RATPA RHI RLO SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) | (first [clear - AVR BSL FRS HMS0 H_ERRPLACE NI NI0 R2 R4 RATPA RHI RLO SP SPR WMX av bs errno_addrA frame ra rc sp; lia | lia]) | ];
                cbn [MemFrame.disjoint_from];
                repeat split; apply SHAP; first [ (clear - AVR BSL FRS HMS0 H_ERRPLACE NI NI0 NI47 R2 R4 RATPA RHI RLO SP SPR WMX av bs errno_addrA frame p ra rc sp tp; lia) | exact AMe | (apply AMp; (first [clear - BSL FRS RATPA RHI RLO SP SPR av bs errno_addrA frame p ra rc sp; lia | lia])) ]
              | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win;
                split; [exact AM |]; split; [exact AN |]; exists RLO, RHI;
                split; [exact R1 |]; split; [exact R2 |]; split; [exact R3 |]; split; [exact R4 |];
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *;
                destruct SW as (W0 & W1 & W2); split; [exact W0 |]; split; [exact W1 |];
                intros k Hk; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs in *; apply WM1; exact (W2 k Hk) ]
            | fail ].
    - 

      assert (MAPID : forall (l : list Z) (k : nat), Forall (fun b => 0 <= b < 256) l ->
                map bv_unsigned (map (Z_to_bv 8) (firstn k l)) = firstn k l).
      { first [ intros l; induction l as [| b l IH]; intros k HF; [destruct k; reflexivity |];
                destruct k as [| k]; [reflexivity |];
                apply Forall_cons_iff in HF; destruct HF as [Hb HF'];
                cbn [firstn map]; f_equal; [| exact (IH k HF')];
                rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn; Z.div_mod_to_equations; (first [clear - AVR BSL EA EBD EP1 EP2 EPD E_SAPART FRS H H0 HPOSP Hb LA NI NI0 P0 PB PSD PSE RATPA SBD SEI SP SPR STL WMX av b bs errno_addrA frame lo p q r rc sp tp; lia | lia])
              | fail ]. }
      assert (SWE : SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) (bv_unsigned (wz 0)) fd
                      (map bv_unsigned (map (Z_to_bv 8) (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)))
                      (Z.min av (2 ^ 30)) (bv_unsigned (wz NI) =? 0)
                    = SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)
                        (Prelim.zlength (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)) false).
      { first [ f_equal;
                first [ reflexivity
                      | (unfold GzWrite_m.zfirst; apply MAPID; exact BSR)
                      | (rewrite NIU; apply Z.eqb_neq; (first [clear - BSL FRS NI NI0 RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]))
                      | (unfold Prelim.zlength; rewrite length_map in LENP; (first [clear - AVR BSL FRS HMS0 H_ERRPLACE LENP RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]))
                      | fail ]
              | fail ]. }
      rewrite SWE.
      destruct (SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)
                  (Prelim.zlength (GzWrite_m.zfirst (Z.min av GzWrite_m.WMAX) bs)) false) as [[r e'] s'] eqn:SWR.
      intros u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' MU2 WM2 MI2' ST2' SC2' EC2' SZ2'.
      unfold TrampSysStmt2SA.stk_shadow_ivlA in MU2. cbv beta in MU2. rewrite U288 in MU2. rewrite WD in MU2, SZ2'.
       
      assert (SHEQ : forall x : word,
                shadow_of (SP - 288 - 4176) <= bv_unsigned x <
                  shadow_of (SP - 288 - 4176) + Z.of_nat (nshz (SP - 288 - 4176) 4176) -> m' x = m1 x).
      { first [
          intros x Hx;
          pose proof (bv_unsigned_in_range _ x) as XR; unfold bv_modulus in XR; change (Z.of_N 64) with 64 in XR;
          assert (Z0 : forall mm, StackA.stk_shz0 psegsAS mm (SP - 288) 4176 ->
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd psegsAS mm x = Some (Z_to_bv 8 0));
          [ intros mm H;
            unfold StackA.stk_shz0, shz0,
                   Arr.u8ro, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at in H;
            destruct H as (H0 & H1 & H); rewrite repeat_length in H1, H;
            specialize (H (Z.to_nat (bv_unsigned x - shadow_of (SP - 288 - 4176))) ltac:((first [clear - AVR BSL FRS HMS0 H_ERRPLACE Hx RATPA SP SPR WMX av bs errno_addrA frame ra rc sp x; lia | lia])));
            rewrite nth_error_repeat in H by (first [clear - AVR BSL FRS HMS0 H_ERRPLACE Hx RATPA SP SPR WMX av bs errno_addrA frame ra rc sp x; lia | lia]); rewrite <- H; f_equal;
            apply bv_eq; rewrite wa_unsigned by (first [clear - AVR BSL FRS H0 H1 HMS0 H_ERRPLACE Hx RATPA SP SPR WMX XR av bs errno_addrA frame ra rc sp x; lia | lia]); (first [clear - AVR BSL FRS HMS0 H_ERRPLACE Hx RATPA SP SPR WMX av bs errno_addrA frame ra rc sp x; lia | lia])
          | ];
          pose proof (Z0 m1 SKI) as E1; pose proof (Z0 m' SZ2') as E2;
          assert (HXI : AddrAS.img_hi <= bv_unsigned x);
          [ assert (IHS : AddrAS.img_hi <= SHB) by (vm_compute; discriminate);
            assert (SH0 : SHB <= shadow_of (SP - 288 - 4176));
            [ unfold shadow_of; rewrite ?Z.shiftr_div_pow2 by (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]); try change (2 ^ 3) with 8;
              assert (0 <= (SP - 288 - 4176) / 8) by (apply Z.div_pos; (first [clear - BSL FRS HMS0 RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])); (first [clear - BSL FRS H RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia])
            | ];
            (first [clear - AVR BSL FRS HMS0 H_ERRPLACE Hx IHS RATPA SH0 SP SPR WMX av bs errno_addrA frame ra rc sp x; lia | lia])
          | ];
          assert (SRN : seg_rom psegsAS x = None) by (exact (FsKit.seg_rom_high x HXI));
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd in E1, E2; rewrite SRN in E1, E2;
          destruct (m1 x) as [o1 |]; destruct (m' x) as [o2 |]; cbv beta iota in E1, E2; congruence
        | fail ]. }
      assert (MU2s : MemFrame.munch
                       [(SP - 288 - 4176, SP - 288); (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
                        (errno_addrA tp, errno_addrA tp + 4)] m1 m').
      { first [ exact (GzDpostSysA.munch_dropA
                         [(SP - 288 - 4176, SP - 288); (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent);
                          (errno_addrA tp, errno_addrA tp + 4)] [] _ _ m1 m' MU2 SHEQ)
              | fail ]. }
       
      pose (WALL := [(errno_addrA tp, errno_addrA tp + 4); (p + 76, p + 77); (p + 77, p + 78); (p + 78, p + 79); (p + 79, p + 80);
                     (SP - 288 - 4176, SP - 288);
                     (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent)] : list (Z * Z)).
      assert (MUall : MemFrame.munch WALL mk m').
      { first [ apply (MemFrame.munch_trans WALL mk m1 m');
                [ refine (MemFrame.munch_weaken _ WALL mk m1 _ MU1f)
                | refine (MemFrame.munch_weaken _ WALL m1 m' _ MU2s) ];
                intros x Hx; unfold WALL in Hx; cbn [MemFrame.outside] in Hx |- *;
                destruct Hx as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _); repeat split; assumption
              | fail ]. }
      pose proof (MemFrame.wmono_trans psegsAS mk m1 m' WM1 WM2) as WMall.
      assert (SWOKall : GzCallA.gz_swr_okA errno_addrA sys_fpA (GzCallA.gz_blocksA LB LBL FK) lo SP tp WALL).
      { first [ unfold WALL, GzCallA.gz_swr_okA;
                apply Forall_cons; [right; right; right; cbn [fst snd]; (first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp tp; lia | lia]) |];
                apply Forall_cons; [right; left; destruct (BOK (p + 76) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
                apply Forall_cons; [right; left; destruct (BOK (p + 77) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
                apply Forall_cons; [right; left; destruct (BOK (p + 78) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
                apply Forall_cons; [right; left; destruct (BOK (p + 79) ltac:((first [clear - BSL FRS RATPA SP SPR av bs errno_addrA frame p ra rc sp; lia | lia]))) as (k & Hk & Hr); exists k; cbn [fst snd];
                                    split; [exact Hk | (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame k p ra rc sp; lia | lia])] |];
                apply Forall_cons; [left; cbn [fst snd]; (first [clear - BSL FRS RATPA SP SPR STL av bs errno_addrA frame lo ra rc sp; lia | lia]) |];
                apply Forall_cons; [right; right; left; cbn [fst snd]; split; [exact PSE | intros a Ha; apply S_FPR; (first [clear - BSL FRS Ha RATPA SP SPR a av bs errno_addrA frame ra rc sp; lia | lia])] |];
                apply Forall_nil
              | fail ]. }
      assert (WXall : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                         (forall a, fst iv <= a < snd iv -> (X a \/ False) \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                      WALL).
      { first [ unfold WALL;
                apply Forall_cons; [right; cbn [fst snd]; intros a Ha; right; unfold GzCallA.gz_xsysA; right; left; (first [clear - BSL FRS Ha RATPA SP SPR a av bs errno_addrA frame ra rc sp tp; lia | lia]) |];
                do 4 (apply Forall_cons; [right; cbn [fst snd]; intros a Ha; left; left; apply XSB; (first [clear - BSL FRS Ha RATPA SP SPR a av bs errno_addrA frame p ra rc sp; lia | lia]) |]);
                apply Forall_cons; [left; cbn [fst snd]; (first [clear - BSL FRS RATPA SP SPR STL av bs errno_addrA frame lo ra rc sp; lia | lia]) |];
                apply Forall_cons; [right; cbn [fst snd]; intros a Ha; right; unfold GzCallA.gz_xsysA; left; apply S_FPR; (first [clear - BSL FRS Ha RATPA SP SPR a av bs errno_addrA frame ra rc sp; lia | lia]) |];
                apply Forall_nil
              | fail ]. }
      assert (BLW : forall b, In b (GzCallA.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
        by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
      refine (K r e' s' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 ltac:(first [exact SWR | reflexivity]) _ _ ST2' _ MI2' WMall _ _ _ _ _ _ _ _).
      +  
        split; [| split; [exact XP | split; [first [exact ND | fail]
                                             | first [exact IDS | fail]]]].
        split; [exact FPK |]. split; [exact MI2' |].
        split.
        { first [ apply (MemFrame.stk_merge psegsAS m' lo (SP - 288) SP ST2'); [| (first [clear - BSL FRS RATPA SP SPR STL av bs errno_addrA frame lo ra rc sp; lia | lia])];
                  destruct (MemFrame.stk_split psegsAS mk lo (SP - 288) SP STK2 ltac:((first [clear - BSL FRS RATPA SP SPR STL av bs errno_addrA frame lo ra rc sp; lia | lia])))
                    as [_ SH];
                  apply (MemFrame.stk_transport_disjoint psegsAS _ mk m' (SP - 288) SP SH MUall WMall);
                  unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EA EP2 EP3 FRS HMS0 H_ERRPLACE LA PB PSE RATPA SEI SP SPR STL X2 av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
                | fail ]. }
        split; [first [ exact (SW_RAUXV L RNGk _ _ mk m' lo SP _ tp B RX2 AH2 X1 P9 S47 P5 MUall WMall SWOKall)
                      | fail ] |].
        split; [first [ exact (SW_AHEAP L RNGk _ _ mk m' lo SP _ tp AH2 X1 P9 S47 MUall WMall SWOKall)
                      | fail ] |].
        split; [first [ exact LR2 | fail ] |].
        split.
        { first [ apply (A_TRANS _ SP _ m0 mk m');
                  [ apply (A_MONO _ SP SP _ _ m0 mk AP2 (Z.le_refl _)); intros a [H | H]; [left; left; exact H | right; exact H]
                  | exact (W_APRES _ lo SP _ WALL mk m' LA BLW MUall WMall WXall) ]
                | fail ]. }
        split; [first [ exact SC2' | fail ] |].
        split; [first [ exact EC2' | fail ] |].
        split; [first [ exact (T_SCHED m' dk _ (SW_SCHED L RNGk _ _ mk m' lo SP _ tp dk SR2 AH2 X1 P9 S47 MUall WMall SWOKall)
                                 eq_refl eq_refl eq_refl)
                      | (apply (T_SCHED m' dk _ (SW_SCHED L RNGk _ _ mk m' lo SP _ tp dk SR2 AH2 X1 P9 S47 MUall WMall SWOKall));
                         reflexivity)
                      | fail ] |].
        split; [intros k Hk; left; exact Hk |].
        split; [first [ exact (SW_RT L RNGk _ _ mk m' lo SP _ tp RT2 AH2 X1 P9 S47 MUall WMall SWOKall)
                      | fail ] |].
        split; [first [ exact (SW_GLOB L RNGk _ _ mk m' lo SP _ tp GL2 AH2 X1 P9 S47 MUall WMall SWOKall)
                      | fail ] |].
        first [ exact (SW_STKSH L RNGk _ _ mk m' lo SP _ tp CD SZ2 SW2 AH2 X1 P9 S47 LD MUall WMall SWOKall)
              | fail ].
      +  
        first [ apply (MemFrame.rw_cells_transport psegsAS _ mk m' _ frame FR MUall WMall);
                rewrite FRS; unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EA EP2 EP3 FRS HMS0 H_ERRPLACE LA PB PSE RATPA SEI SP SPR STL X2 av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
              | fail ].
      + first [ apply (MemFrame.rw_cells_transport psegsAS _ mk m' _ _ C120 MUall WMall);
                rewrite CS8; unfold WALL; cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EA EP2 EP3 FRS HMS0 H_ERRPLACE LA PB PSE RATPA SEI SP SPR STL X2 av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
              | fail ].
      +  
        first [ destruct GB1 as (G1 & G2 & G3); split; [exact G1 |]; split; [| exact G3];
                unfold shz0 in *;
                apply (MemFrame.bytes_at_transport psegsAS _ m1 m' _ _ G2 MU2s);
                rewrite repeat_length; cbn [MemFrame.disjoint_from];
                repeat split; apply SHAP; first [ (clear - BSL FRS P0 P47 PSE RATPA SP SPR av bs errno_addrA frame p ra rc sp tp; lia) | exact AMe | exact AMst | exact AMsy | (apply AMp; lia) ]
              | fail ].
      + first [ apply (MemFrame.rw_cells_transport psegsAS _ m1 m' _ _ C136' MU2s WM2);
                rewrite CS8; cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EPD FRS HMS0 H_ERRPLACE LA PB PSD RATPA SP SPR STL av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
              | fail ].
      + first [ apply (MemFrame.rw_cells_transport psegsAS _ m1 m' _ _ C144' MU2s WM2);
                rewrite CS4; cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EPD FRS HMS0 H_ERRPLACE LA PB PSD RATPA SP SPR STL av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
              | fail ].
      + first [ apply (MemFrame.rw_cells_transport psegsAS _ m1 m' _ _ C28' MU2s WM2);
                rewrite CS4; cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EPD FRS HMS0 H_ERRPLACE LA PB PSD RATPA SP SPR STL av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
              | fail ].
      + first [ apply (MemFrame.rw_cells_transport psegsAS _ m1 m' _ _ C76' MU2s WM2);
                rewrite CS4; cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EPD FRS HMS0 H_ERRPLACE LA PB PSD RATPA SP SPR STL av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
              | fail ].
      +  
        first [ apply (MemFrame.bytes_at_transport psegsAS _ mk m' NI _ BAT MUall);
                rewrite length_map, BSL, Z2Nat.id by (first [clear - AVR BSL FRS RATPA SP SPR av bs errno_addrA frame ra rc sp; lia | lia]); unfold WALL;
                cbn [MemFrame.disjoint_from]; repeat split; (first [clear - AVR BSL EA EBD EP2 EPD E_SAPART FRS HMS0 HPOS HPOSP H_ERRPLACE LA NI PB PSD PSE RATPA SBD SEI SP SPR STL WMX av bs errno_addrA frame lo p ra rc sp tp; lia | lia])
              | fail ].
      +  
        first [ destruct BA as [E | (SZ & AW & WS & RG)]; [left; exact E |]; right;
                assert (AW' := AW); destruct AW' as (AM & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW);
                split; [| split; [| split; [exact WS | exact RG]]];
                [ refine (A_uwbodyFS.shz_munch _ mk m' NI av _ _ SZ MUall _);
                  [(first [clear - BSL FRS NI NI0 RATPA RHI RLO SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) | (first [clear - AVR BSL FRS RATPA RHI RLO SP SPR av bs errno_addrA frame ra rc sp; lia | lia]) | ];
                  unfold WALL; cbn [MemFrame.disjoint_from];
                  repeat split; apply SHAP; first [ (clear - AVR BSL FRS NI NI0 NI47 PSE RATPA RHI RLO SP SPR av bs errno_addrA frame p ra rc sp tp; lia) | exact AMe | exact AMst | exact AMsy | (apply AMp; (first [clear - BSL FRS RATPA RHI RLO SP SPR av bs errno_addrA frame p ra rc sp; lia | lia])) ]
                | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win;
                  split; [exact AM |]; split; [exact AN |]; exists RLO, RHI;
                  split; [exact R1 |]; split; [exact R2 |]; split; [exact R3 |]; split; [exact R4 |];
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *;
                  destruct SW as (W0 & W1 & W2); split; [exact W0 |]; split; [exact W1 |];
                  intros k Hk; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs in *; apply WMall; exact (W2 k Hk) ]
              | fail ].
      +  
        first [ intros x (k & Hk & Hx) H76; apply MUall; unfold WALL; cbn [MemFrame.outside];
                assert (HB : In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK))
                  by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; exact Hk);
                assert (NXK : ~ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp (bv_unsigned x))
                  by (rewrite X1; apply (X_OFFH L RNGk _ _ mk (GzCallA.to_ablockS k) (bv_unsigned x) AH2 HB);
                      unfold GzCallA.to_ablockS; cbn; unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Hx; (first [clear - BSL FRS Hx RATPA SP SPR av bs errno_addrA frame k ra rc sp x; lia | lia]));
                assert (BT : ab3_addr k + ab3_size k <= ATOP)
                  by (pose proof (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 HB))) as BT0; unfold GzCallA.to_ablockS in BT0; cbn in BT0;
                      unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size; (first [clear - BSL BT0 FRS RATPA SP SPR av bs errno_addrA frame k ra rc sp; lia | lia]));
                repeat split; intros Hr;
                first [ (clear - AVR BSL BT FRS H76 HMS0 H_ERRPLACE Hr Hx LA RATPA SP SPR STL WMX av bs errno_addrA frame k lo p ra rc sp x; lia)
                      | (apply NXK; unfold GzCallA.gz_xsysA; right; left; (clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame ra rc sp tp x; lia))
                      | (apply NXK; unfold GzCallA.gz_xsysA; left; apply S_FPR; (first [clear - BSL FRS Hr RATPA SP SPR av bs errno_addrA frame ra rc sp x; lia | lia])) ]
              | fail ].
  Qed.

  

  Lemma gzca_dafter_moreA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNG2 : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p NI av r : Z) (frame : list cell) (m2 : mem) (d2 : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B RNG2 ->
      (forall a, X a -> exists k, In k (LB ++ LBL) /\ ab3_addr k <= a < ab3_addr k + ab3_size k) ->
      (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> gz_blkA m2 p -> gz_fpA RNG2 p ->
      1 <= r < av -> av < 2 ^ 31 -> 0 < NI -> NI + av <= 2 ^ 64 ->
      rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAS m2 ->
      rw_cells psegsAS m2 (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
      rw_cells psegsAS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsAS m2 (p + 144) [C4 (wz av)] ->
      TrampSysStmt2SA.buf_asanA m2 RNG2 NI av ->
      (forall m3 : mem,
         MemFrame.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 -> MemFrame.wmono psegsAS m2 m3 -> mem_inv psegsAS m3 ->
         gz_blkA m3 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 ->
         rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAS m3 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAS m3 (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
         rw_cells psegsAS m3 (p + 136) [C8 (wz (NI + r))] -> rw_cells psegsAS m3 (p + 144) [C4 (wz (av - r))] ->
         TrampSysStmt2SA.buf_asanA m3 RNG2 (NI + r) (av - r) ->
         evtF psegsAS RNG2 Q
           (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (NI + r)) (wz r)
              (wz av) (wz NI) a4 a5 a6 a7 s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10
              (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_288 fc0 m3)) ->
      evtF psegsAS RNG2 Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
           s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_364 fc0 m2).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p NI av r frame m2 d2 F
           x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6
           PRE0 RP XIN XSB P0 PB GB GF RR AVR NI0 NIB FR FRS STk MI C120 C136 C144 BA K.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
     
    assert (CDF : 288 + 4176 <= CD).
    { pose proof CD_GE as H. pose proof TSW_FIT as H2.
      unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
             GzWriteSA.GZCOMP_CALLEES_A in H.
      unfold TrampSysStmt2SA.WRITE_DEPTH_A,
             TrampSysStmt.WRITE_DEPTH,
             TrampSysStmt2SA.SYS_ICPT_STK,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in H2.
      unfold GzWriteDSA.GZCOMP_FRAME_A in H.
      lia. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by lia.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    assert (STL : lo <= SP - 288 - 4176) by lia.
    assert (RIMG : rng RNG2 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    apply (@gzc_p364A RNG2 Q p r av NI SP m2 F fc0 x1 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10
             t3 t4 t5 t6 RIMG MI P0 GB GF C144 ltac:(lia) C136 ltac:(right; lia)).
    { intros E. exfalso. lia. }
    intros _ m3 MU3 WM3 MI3 GB3 C144' C136'. split; [intros E; exfalso; lia |]. intros _.
     
    set (Wb := map (fun i => (p + 136 + Z.of_nat i, p + 136 + Z.of_nat i + 1)) (seq 0 12)).
    assert (MUb : MemFrame.munch Wb m2 m3).
    { intros x Hx. apply MU3. unfold Wb in Hx. cbn [map seq MemFrame.outside] in Hx |- *.
      split; [| split; [| exact I]]; intros Hr; lia. }
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (WOKb : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL FK) lo SP Wb).
    { unfold GzCallA.gz_wr_okA, Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; apply BOK; lia |]). apply Forall_nil. }
    assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                    (forall a, fst iv <= a < snd iv -> X a \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                         Wb).
    { unfold Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; intros a Ha; left; apply XSB; lia |]). apply Forall_nil. }
    assert (BLW : forall b, In b (GzCallA.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
    destruct (W_STKSH L RNG2 _ _ m2 m3 lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM3 WOKb) as (K1 & K2).
    assert (RP3 : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2).
    { split; [| split; [exact XP | split; [exact ND | exact IDS]]].
      split; [exact FPK |]. split; [exact MI3 |].
      split; [apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo SP STK2 MU3 WM3);
              cbn; lia |].
      split; [exact (W_RAUXV L RNG2 _ _ m2 m3 lo SP Wb B RX2 AH2 P9 S47 P5 MUb WM3 WOKb) |].
      split; [exact (W_AHEAP L RNG2 _ _ m2 m3 lo SP Wb AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact LR2 |].
      split.
      { apply (A_TRANS _ SP _ m0 m2 m3).
        - apply (A_MONO _ SP SP _ _ m0 m2 AP2 (Z.le_refl _)). intros a [[H | []] | H]; [left; exact H | right; exact H].
        - exact (W_APRES _ lo SP _ Wb m2 m3 LA BLW MUb WM3 WXb). }
      split; [exact (W_SYS L RNG2 _ _ m2 m3 lo SP Wb _ SC2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact (W_ERRNO L RNG2 _ _ m2 m3 lo SP Wb tp _ EC2 AH2 P9 S47 X1 MUb WM3 WOKb) |].
      split; [exact (W_SCHED L RNG2 _ _ m2 m3 lo SP Wb d2 SR2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [intros k Hk; destruct (KP2 k Hk) as [H | H];
              [left; exact H | right; intros a Ha; destruct (H a Ha) as [H' | []]; exact H'] |].
      split; [exact (W_RT L RNG2 _ _ m2 m3 lo SP Wb RT2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact (W_GLOB L RNG2 _ _ m2 m3 lo SP Wb GL2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact K1 | exact K2]. }
    assert (FR3 : rw_cells psegsAS m3 (SP - 288) frame).
    { apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ frame FR MU3 WM3).
      rewrite FRS. cbn. lia. }
    assert (ST3 : stk psegsAS m3 lo (SP - 288)).
    { apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo (SP - 288) STk MU3 WM3).
      cbn. lia. }
    assert (C120' : rw_cells psegsAS m3 (SP - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))]).
    { apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C120 MU3 WM3).
      cbn. lia. }
     
    assert (BA3 : TrampSysStmt2SA.buf_asanA m3 RNG2 (NI + r) (av - r)).
    { pose proof (gzca_buf_asan_subA m2 RNG2 NI av (NI + r) (av - r) BA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BS.
      destruct BS as [E | (SZ & AW & WS & RG)]; [left; exact E |]. right.
      assert (AW' := AW). destruct AW' as (AM & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW).
      split; [| split; [| split; [exact WS | exact RG]]].
      - destruct SZ as (rr & RL & U). exists rr. split; [exact RL |].
        unfold Arr.u8ro, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at in *.
        destruct U as (U0 & U1 & U2). split; [exact U0 |]. split; [exact U1 |].
        intros i Hi. rewrite <- (U2 i Hi). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd.
        unfold LayoutA.amem_rng,
               LayoutA.HIGHMEM_LO in AM.
        change (2 ^ 47) with 140737488355328 in AM.
        unfold ShadowA.SHB in AM.
        assert (LEN : (length (ShadowA.shz_bytes (NI + r) (av - r) rr)
                       <= ShadowA.nshz (NI + r) (av - r))%nat).
        { unfold ShadowA.shz_bytes. rewrite length_app, repeat_length. cbn [length].
          unfold ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert ((NI + r) / 8 <= (NI + r + (av - r) - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
        assert (HI : Z.of_nat i <= (NI + r + (av - r) - 1) / 8 - (NI + r) / 8).
        { unfold ShadowA.nshz in LEN. rewrite !Z.shiftr_div_pow2 in LEN by lia.
          change (2 ^ 3) with 8 in LEN. lia. }
        set (x := ShadowA.shadow_of (NI + r) + Z.of_nat i) in *.
        set (y := 8 * ((NI + r) / 8 + Z.of_nat i)).
        assert (YX : ShadowA.shadow_of y = x).
        { unfold x, y, ShadowA.shadow_of. rewrite !Z.shiftr_div_pow2 by lia.
          change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_mul by lia. lia. }
        assert (YR : 0 <= y < 2 ^ 47).
        { change (2 ^ 47) with 140737488355328.
          assert ((NI + r + (av - r) - 1) / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
          assert (0 <= (NI + r) / 8) by (apply Z.div_pos; lia). unfold y. lia. }
        assert (XR : 0 <= x < 2 ^ 64).
        { change (2 ^ 64) with 18446744073709551616. change (2 ^ 47) with 140737488355328 in YR.
          rewrite <- YX. unfold ShadowA.shadow_of,
                                ShadowA.SHB.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (0 <= y / 8 <= 17592186044416) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia). lia. }
        assert (NOTW : ~ (p + 136 <= x < p + 148)).
        { intros Hx. destruct (BOK x ltac:(lia)) as (k & Hk & Hr).
          apply (O_SH L RNG2 _ _ m2 k y AH2 Hk YR). rewrite YX. lia. }
        rewrite (MU3 (wa x)); [reflexivity |].
        rewrite wa_unsigned by (change (2 ^ 64) with 18446744073709551616 in XR |- *; lia).
        cbn [MemFrame.outside].
        split; [lia | split; [lia | exact I]].
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win.
        split; [exact AM |]. split; [exact AN |]. exists RLO, RHI.
        split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [exact R4 |].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *.
        destruct SW as (W0 & W1 & W2). split; [exact W0 |]. split; [exact W1 |].
        intros k Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs in *. apply WM3. exact (W2 k Hk). }
    exact (K m3 MU3 WM3 MI3 GB3 RP3 FR3 ST3 C120' C136' C144' BA3).
  Qed.

  

  Lemma gzca_dafter_doneA :
    forall (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNG2 : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p NI av : Z) (frame : list cell) (m2 : mem) (d2 : DSA) (F : bvmap 5 word)
           (x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      call_postA CD sp tp L RNG LB LBL FK (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B RNG2 ->
      (forall a, X a -> exists k, In k (LB ++ LBL) /\ ab3_addr k <= a < ab3_addr k + ab3_size k) ->
      (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> gz_blkA m2 p -> gz_fpA RNG2 p ->
      0 < av < 2 ^ 31 -> 0 < NI -> NI + av <= 2 ^ 64 ->
      rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAS m2 ->
      rw_cells psegsAS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsAS m2 (p + 144) [C4 (wz av)] ->
      (forall m3 : mem,
         MemFrame.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 -> MemFrame.wmono psegsAS m2 m3 -> mem_inv psegsAS m3 ->
         gz_blkA m3 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 ->
         rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAS m3 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAS m3 (p + 136) [C8 (wz (NI + av))] -> rw_cells psegsAS m3 (p + 144) [C4 (wz 0)] ->
         evtF psegsAS RNG2 Q
           (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (NI + av)) (wz av)
              (wz av) (wz NI) a4 a5 a6 a7 s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10
              (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_1708 fc0 m3)) ->
      evtF psegsAS RNG2 Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz av) a1 a2 a3 a4 a5 a6 a7
           s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_364 fc0 m2).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p NI av frame m2 d2 F
           x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6
           PRE0 RP XIN XSB P0 PB GB GF AVR NI0 NIB FR FRS STk MI C136 C144 K.
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2) &
                      XP & ND & IDS).
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    assert (CDF : 288 + 4176 <= CD).
    { pose proof CD_GE as H. pose proof TSW_FIT as H2.
      unfold GzWriteSA.GZCOMP_NOREC_DEPTH_A,
             GzWriteSA.GZCOMP_CALLEES_A in H.
      unfold TrampSysStmt2SA.WRITE_DEPTH_A,
             TrampSysStmt.WRITE_DEPTH,
             TrampSysStmt2SA.SYS_ICPT_STK,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in H2.
      unfold GzWriteDSA.GZCOMP_FRAME_A in H.
      lia. }
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (S47 : SP <= 2 ^ 47) by lia.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    assert (LA : ATOP <= lo) by (unfold GzCallA.GZA_PAGE in P9; lia).
    assert (STL : lo <= SP - 288 - 4176) by lia.
    assert (RIMG : rng RNG2 AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    apply (@gzc_p364A RNG2 Q p av av NI SP m2 F fc0 x1 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10
             t3 t4 t5 t6 RIMG MI P0 GB GF C144 ltac:(lia) C136 ltac:(right; lia)).
    { intros E. exfalso. lia. }
    intros _ m3 MU3 WM3 MI3 GB3 C144' C136'. split; [| intros E; exfalso; exact (E eq_refl)]. intros _.
    rewrite Z.sub_diag in C144'.
    set (Wb := map (fun i => (p + 136 + Z.of_nat i, p + 136 + Z.of_nat i + 1)) (seq 0 12)).
    assert (MUb : MemFrame.munch Wb m2 m3).
    { intros x Hx. apply MU3. unfold Wb in Hx. cbn [map seq MemFrame.outside] in Hx |- *.
      split; [| split; [| exact I]]; intros Hr; lia. }
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (WOKb : GzCallA.gz_wr_okA (GzCallA.gz_blocksA LB LBL FK) lo SP Wb).
    { unfold GzCallA.gz_wr_okA, Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; apply BOK; lia |]). apply Forall_nil. }
    assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                    (forall a, fst iv <= a < snd iv -> X a \/ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                         Wb).
    { unfold Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; intros a Ha; left; apply XSB; lia |]). apply Forall_nil. }
    assert (BLW : forall b, In b (GzCallA.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
    destruct (W_STKSH L RNG2 _ _ m2 m3 lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM3 WOKb) as (K1 & K2).
    assert (RP3 : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2).
    { split; [| split; [exact XP | split; [exact ND | exact IDS]]].
      split; [exact FPK |]. split; [exact MI3 |].
      split; [apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo SP STK2 MU3 WM3);
              cbn; lia |].
      split; [exact (W_RAUXV L RNG2 _ _ m2 m3 lo SP Wb B RX2 AH2 P9 S47 P5 MUb WM3 WOKb) |].
      split; [exact (W_AHEAP L RNG2 _ _ m2 m3 lo SP Wb AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact LR2 |].
      split.
      { apply (A_TRANS _ SP _ m0 m2 m3).
        - apply (A_MONO _ SP SP _ _ m0 m2 AP2 (Z.le_refl _)). intros a [[H | []] | H]; [left; exact H | right; exact H].
        - exact (W_APRES _ lo SP _ Wb m2 m3 LA BLW MUb WM3 WXb). }
      split; [exact (W_SYS L RNG2 _ _ m2 m3 lo SP Wb _ SC2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact (W_ERRNO L RNG2 _ _ m2 m3 lo SP Wb tp _ EC2 AH2 P9 S47 X1 MUb WM3 WOKb) |].
      split; [exact (W_SCHED L RNG2 _ _ m2 m3 lo SP Wb d2 SR2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [intros k Hk; destruct (KP2 k Hk) as [H | H];
              [left; exact H | right; intros a Ha; destruct (H a Ha) as [H' | []]; exact H'] |].
      split; [exact (W_RT L RNG2 _ _ m2 m3 lo SP Wb RT2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact (W_GLOB L RNG2 _ _ m2 m3 lo SP Wb GL2 AH2 P9 S47 MUb WM3 WOKb) |].
      split; [exact K1 | exact K2]. }
    assert (FR3 : rw_cells psegsAS m3 (SP - 288) frame).
    { apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ frame FR MU3 WM3).
      rewrite FRS. cbn. lia. }
    assert (ST3 : stk psegsAS m3 lo (SP - 288)).
    { apply (MemFrame.stk_transport_disjoint psegsAS _ m2 m3 lo (SP - 288) STk MU3 WM3).
      cbn. lia. }
    exact (K m3 MU3 WM3 MI3 GB3 RP3 FR3 ST3 C136' C144').
  Qed.

  

  Lemma gzca_dloopA :
    forall (f : nat) (Q : machine_state -> Prop) (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PStateA) (d0 : DSA)
           (L : alayout) (RNG RNGk : footprint) (LB LBL : list ablk3) (FK : list ablock) (lo B : Z) (X : Z -> Prop)
           (p ia fd : Z) (frame : list cell) (F : bvmap 5 word) (ext : list Z) (g : gzst) (mk : mem) (dk : DSA)
           (ag : word) (x1 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word),
      call_preA CD CT L RNG m0 st0 d0 LB LBL FK ra sp tp fc0 lo B ->
      (forall a, X a -> exists k, In k (LB ++ LBL) /\ ab3_addr k <= a < ab3_addr k + ab3_size k) ->
      (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> -2 ^ 31 <= fd < 2 ^ 31 -> gz_fd g = fd -> cells_size frame = Z.to_nat FRAME_A ->
      0 <= GzWrite_m.ptr_off (gz_next_in g) -> 0 < in_addr ia g ->
      (forall a, in_addr ia g <= a < in_addr ia g + gz_avail_in g ->
         ~ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a) ->
      (in_addr ia g + gz_avail_in g <= lo \/ bv_unsigned sp <= in_addr ia g) ->
      (in_addr ia g + gz_avail_in g <= p \/ p + 248 <= in_addr ia g) ->
      0 < gz_avail_in g < 2 ^ 31 -> (Z.to_nat (gz_avail_in g) < f)%nat ->
      length (GzWrite_m.in_src g ext) = Z.to_nat (gz_avail_in g) ->
      Forall (fun b => 0 <= b < 256) (GzWrite_m.in_src g ext) ->
      call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 dk mk LBL fc0 B RNGk ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = zexitP (gs0S dk) d0 ->
      gz_blkA mk p -> gz_fpA RNGk p ->
      rw_cells psegsAS mk (bv_unsigned sp - FRAME_A) frame -> stk psegsAS mk lo (bv_unsigned sp - FRAME_A) ->
      rw_cells psegsAS mk (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
      rw_cells psegsAS mk (p + 136) [C8 (wz (in_addr ia g))] ->
      rw_cells psegsAS mk (p + 144) [C4 (wz (gz_avail_in g))] ->
      rw_cells psegsAS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsAS mk (p + 76) [C4 ag] ->
      bytes_at psegsAS mk (in_addr ia g) (map (Z_to_bv 8) (GzWrite_m.in_src g ext)) ->
      TrampSysStmt2SA.buf_asanA mk RNGk (in_addr ia g) (gz_avail_in g) ->
      (forall (gh' : ZHooksS.zgS) (m3 : mem) (d3 : DSA)
              (y0 y1 y2 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         GzWrite_m.wr_direct (ZHooksS.hooksS ZHooksD.G0) f g ext (gs0S dk) =
           Prog.MRet ((true, fst (GzWrite_m.in_adv (gz_set_again 0 g) ext (gz_avail_in g)),
                       snd (GzWrite_m.in_adv (gz_set_again 0 g) ext (gz_avail_in g))), gh') ->
         gh' = gs0S d3 -> d3 = zexitP (gs0S d3) d0 ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d3 m3 LBL fc0 B RNGk ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         rw_cells psegsAS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAS m3 lo (bv_unsigned sp - FRAME_A) ->
         mem_inv psegsAS m3 -> MemFrame.wmono psegsAS mk m3 -> gz_blkA m3 p ->
         rw_cells psegsAS m3 (p + 136) [C8 (wz (in_addr ia g + gz_avail_in g))] ->
         rw_cells psegsAS m3 (p + 144) [C4 (wz 0)] -> rw_cells psegsAS m3 (p + 76) [C4 (wz 0)] ->
         (forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 136 <= bv_unsigned x < p + 148) -> m3 x = mk x) ->
         evtF psegsAS RNGk Q
           (gzc_any (wz GZC_364) (bv_unsigned sp) gp tp y0 y1 y2 (wz (shadow_of p + 18)) (wz (p + 136)) y10 y11 y12 y13
              y14 y15 y16 y17 (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
              (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17))
              y28 y29 y30 y31 F GZC_1708 fc0 m3)) ->
      (forall (k : Z) (gh' : ZHooksS.zgS) (m2 : mem) (d2 : DSA)
              (y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < gz_avail_in g ->
         GzWrite_m.wr_direct (ZHooksS.hooksS ZHooksD.G0) f g ext (gs0S dk) =
           Prog.MRet ((false, fst (GzWrite_m.in_adv (gz_set_again 0 g) ext k),
                       snd (GzWrite_m.in_adv (gz_set_again 0 g) ext k)), gh') ->
         gh' = gs0S d2 -> d2 = zexitP (gs0S d2) d0 ->
         0 <= DslZlibS.zt_errno (DState.d_t d2) < 2 ^ 31 ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m2 LBL fc0 B RNGk ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells psegsAS m2 (bv_unsigned sp - FRAME_A) frame -> stk psegsAS m2 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAS m2 (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
         mem_inv psegsAS m2 -> MemFrame.wmono psegsAS mk m2 -> gz_blkA m2 p ->
         rw_cells psegsAS m2 (p + 136) [C8 (wz (in_addr ia g + k))] ->
         rw_cells psegsAS m2 (p + 144) [C4 (wz (gz_avail_in g - k))] ->
         rw_cells psegsAS m2 (p + 76) [C4 (wz 0)] ->
         (forall x : word, (exists k', In k' (LB ++ LBL) /\ ab3_addr k' <= bv_unsigned x < ab3_addr k' + ab3_size k') ->
            ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 136 <= bv_unsigned x < p + 148) -> m2 x = mk x) ->
         evtF psegsAS RNGk Q
           (gzc_any (wz GZC_364) (bv_unsigned sp) gp tp y0 y1 y2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (-1)) y11 y12
              y13 y14 y15 y16 y17 (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28))
              (wz (shadow_of p + 3)) (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9))
              (wz (shadow_of p + 17)) y28 y29 y30 y31 F GZC_1396 fc0 m2)) ->
      evtF psegsAS RNGk Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) a0 a1 a2 a3 a4 a5 a6 a7
           (wz (errno_addrA tp)) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
           (wz (shadow_of (errno_addrA tp))) (wz (2 ^ 31 - 1)) s9 (wz (shadow_of p + 9)) (wz (shadow_of p + 17))
           t3 t4 t5 t6 F GZC_288 fc0 mk).
  Proof.
    induction f as [| f IH];
      intros Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p ia fd frame F ext g mk dk ag
             x1 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6
             PRE0 XIN XSB P0 PB FDR GFD FRS NOFF IA0 NXS HPOS HPOSP AVR FUEL SRCL SRCR RP SCH CFG ALN DKE GB GF FR STk
             C120 C136 C144 C28 C76 BAT BA K1 K2;
      [exfalso; (first [clear - AVR FRS FUEL H_ERRPLACE RATPA SRCL errno_addrA ext frame g rc; lia | lia]) |].
    pose proof PRE0 as ((P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) &
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)).
    pose proof RP as ((FPK & _) & _).
     
    assert (AV0 : gz_avail_in g <> 0) by (first [clear - AVR FRS FUEL RATPA SRCL errno_addrA ext f frame g ra rc sp; lia | lia]).
    pose proof (GzCompModelL.wr_direct_step f g ext (gs0S dk) AV0) as WSTEP.
    cbv zeta in WSTEP.
    change (ZHooksS.gs_sys (gs0S dk)) with (DslZlibS.zt_sys (DState.d_t dk)) in WSTEP.
    rewrite GFD in WSTEP.
    assert (NBS : Prelim.zlength (GzWrite_m.zfirst (Z.min (gz_avail_in g) GzWrite_m.WMAX) (GzWrite_m.in_src g ext))
                  = Z.min (gz_avail_in g) (2 ^ 30)).
    { first [ unfold Prelim.zlength, GzWrite_m.zfirst; rewrite length_firstn, SRCL; unfold GzWrite_m.WMAX; (first [clear - AVR FRS FUEL H_ERRPLACE RATPA SRCL errno_addrA ext f frame g ra rc sp; lia | lia])
            | fail ]. }
     
    apply (gzca_dstep_callA Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p (in_addr ia g) (gz_avail_in g) fd ag
             (GzWrite_m.in_src g ext) frame mk dk F x1 gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6
             PRE0 RP XIN XSB SCH CFG ALN P0 PB GB GF AVR FDR IA0 NXS HPOS HPOSP SRCL SRCR FR FRS STk C120 C136 C144 C28 C76
             BAT BA).
    intros r e' s' m2 y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           SWR RP2 FR2 ST2 C120' MI2 WM2 GB2 C136' C144' C28' C76' BAT2 BA2 KEEP2.
    rewrite SWR in WSTEP. cbv beta iota in WSTEP.
    set (G1 := ZHooksS.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) in *.
    set (d2 := zexitP G1 dk) in *.
     
    assert (RR : r = -1 \/ 0 <= r <= Z.min (gz_avail_in g) (2 ^ 30)).
    { first [ pose proof (GzRunFacts.sys_write_res (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                      (GzWrite_m.zfirst (Z.min (gz_avail_in g) GzWrite_m.WMAX) (GzWrite_m.in_src g ext))
                      (Prelim.zlength (GzWrite_m.zfirst (Z.min (gz_avail_in g) GzWrite_m.WMAX) (GzWrite_m.in_src g ext))) false
                      ltac:((first [clear - AVR FRS FUEL H_ERRPLACE NBS RATPA SRCL errno_addrA ext f frame g ra rc sp; lia | lia]))) as H;
              rewrite SWR, NBS in H; cbn [fst] in H; exact H
            | fail ]. }
    assert (RNZ : r <> 0).
    { first [ pose proof (GzCompModelL.sys_write_pos (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                      (GzWrite_m.zfirst (Z.min (gz_avail_in g) GzWrite_m.WMAX) (GzWrite_m.in_src g ext))
                      (Prelim.zlength (GzWrite_m.zfirst (Z.min (gz_avail_in g) GzWrite_m.WMAX) (GzWrite_m.in_src g ext)))
                      ltac:((first [clear - AVR FRS FUEL H_ERRPLACE NBS RATPA SRCL errno_addrA ext f frame g ra rc sp; lia | lia]))) as H;
              rewrite SWR in H; cbn [fst] in H; exact H
            | fail ]. }
     
    assert (GH1 : gs0S d2 = G1) by (first [ reflexivity | fail ]).
    assert (ZZ : forall (g1 g2 : ZHooksS.zgS) (dd : DSA), zexitP g2 (zexitP g1 dd) = zexitP g2 dd).
    { intros g1' g2' dd. destruct dd. repeat match goal with t : DslZlibS.zt |- _ => destruct t end. reflexivity. }
    assert (DK2 : d2 = zexitP (gs0S d2) d0).
    { first [ rewrite GH1; unfold d2; transitivity (zexitP G1 (zexitP (gs0S dk) d0));
              [ f_equal; exact DKE | apply ZZ ]
            | fail ]. }
    assert (SCH2 : DState.d_sched32 d2 = DState.d_sched32 d0) by (first [ exact SCH | fail ]).
    assert (CFG2 : DState.d_cfg d2 = DState.d_cfg d0) by (first [ exact CFG | fail ]).
    assert (ALN2 : DState.d_alloc_n d2 = DState.d_alloc_n d0) by (first [ exact ALN | fail ]).
    assert (WG1 : ZHooksS.gs_with (gs0S dk) (ZHooksS.gs_tick (gs0S dk)) s' e' (ZHooksS.gs_log (gs0S dk)) = G1)
      by (first [ reflexivity | fail ]).
    rewrite WG1 in WSTEP.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    unfold GzWriteDSA.GZCOMP_FRAME_A in *.
    assert (RIMG : rng RNGk AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk L RNG RNGk _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    assert (NI64 : in_addr ia g + gz_avail_in g <= 2 ^ 64).
    { first [ destruct BAT as (_ & B1 & _); rewrite length_map, SRCL in B1; (first [clear - AVR B1 FRS FUEL H_ERRPLACE RATPA SP SPR SRCL errno_addrA ext f frame g ia ra rc sp; lia | lia]) | fail ]. }
    destruct RR as [RM1 | RPOS].
    -  
      subst r.
      apply (@gzc_p364A RNGk Q p (-1) (gz_avail_in g) (in_addr ia g) SP m2 F fc0 (wz GZC_364) gp tp y0 y1 y2
               y11 y12 y13 y14 y15 y16 y17 (wz (errno_addrA tp)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
               (wz (shadow_of (errno_addrA tp))) s9 (wz (shadow_of p + 9)) y28 y29 y30 y31 RIMG MI2 P0 GB2 GF C144' AVR C136'
               ltac:(left; reflexivity)).
      + intros _ y11'.
        first [
          apply (K2 0 G1 m2 d2 y0 y1 y2 y11' y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ltac:((first [clear - AVR FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ra rc sp; lia | lia])));
          first [ (rewrite GzCompModelL.in_adv_zero, WSTEP; reflexivity)
                | (symmetry; exact GH1) | exact DK2
                | (pose proof (GzCompModelL.sys_write_enonneg
                                 (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                                 (GzWrite_m.zfirst (Z.min (gz_avail_in g) GzWrite_m.WMAX) (GzWrite_m.in_src g ext))
                                 (Prelim.zlength (GzWrite_m.zfirst (Z.min (gz_avail_in g) GzWrite_m.WMAX) (GzWrite_m.in_src g ext)))
                                 false ltac:((first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ra rc sp; lia | lia]))) as H; rewrite SWR in H; cbn [fst snd] in H; exact H)
                | exact SCH2 | exact CFG2 | exact ALN2 | exact FR2 | exact ST2 | exact C120' | exact MI2 | exact WM2
                | exact GB2 | exact C76'
                | (rewrite Z.add_0_r; exact C136') | (rewrite Z.sub_0_r; exact C144')
                | (intros x Hb H76 _; exact (KEEP2 x Hb H76))
                | (destruct RP2 as ((FPK2 & MI2' & STK2' & RX2' & AH2' & LR2' & AP2' & SC2' & EC2' & SR2' & KP2' & RT2' & GL2'
                                     & SZ2' & SW2') & XP' & ND' & IDS');
                   split; [| split; [exact XP' | split; [exact ND' | exact IDS']]];
                   split; [exact FPK2 |]; split; [exact MI2' |]; split; [exact STK2' |]; split; [exact RX2' |];
                   split; [exact AH2' |]; split; [exact LR2' |];
                   split; [apply (A_MONO _ SP SP _ _ m0 m2 AP2' (Z.le_refl _));
                           intros a [[H | []] | H]; [left; exact H | right; exact H] |];
                   split; [exact SC2' |]; split; [exact EC2' |]; split; [exact SR2' |];
                   split; [intros k Hk; destruct (KP2' k Hk) as [H | H];
                           [left; exact H | right; intros a Ha; destruct (H a Ha) as [H' | []]; exact H'] |];
                   split; [exact RT2' |]; split; [exact GL2' |]; split; [exact SZ2' | exact SW2'])
                | fail ]
        | fail ].
      + intros H. exfalso. (first [clear - FRS FUEL H RATPA SP SPR SRCL errno_addrA ext f frame g ra rc sp; lia | lia]).
    - destruct (Z.eq_dec r (gz_avail_in g)) as [RA | RA].
      +  
        first [
          subst r;
          apply (gzca_dafter_doneA Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p (in_addr ia g) (gz_avail_in g)
                   frame m2 d2 F (wz GZC_364) gp y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 (wz (errno_addrA tp)) (wz (p + 76))
                   (wz (p + 28)) (wz (shadow_of p + 3)) (wz (shadow_of (errno_addrA tp))) s9 (wz (shadow_of p + 9))
                   y28 y29 y30 y31 PRE0 RP2 XIN XSB P0 PB GB2 GF AVR IA0 NI64 FR2 FRS ST2 MI2 C136' C144');
          intros m3 MU3 WM3 MI3 GB3 RP3 FR3 ST3 C136'' C144'';
          apply (K1 G1 m3 d2 y0 y1 y2 (wz (in_addr ia g + gz_avail_in g)) (wz (gz_avail_in g)) (wz (gz_avail_in g))
                   (wz (in_addr ia g)) y14 y15 y16 y17 y28 y29 y30 y31);
          first [ (rewrite WSTEP;
                   replace (gz_avail_in g <? 0) with false by (symmetry; apply Z.ltb_ge; (first [clear - AVR FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ra rc sp; lia | lia]));
                   destruct (GzWrite_m.in_adv (gz_set_again 0 g) ext (gz_avail_in g)) as [g2 ext2] eqn:EA;
                   pose proof (GzCompModelL.in_adv_facts ia g ext (gz_avail_in g)
                                 NOFF ltac:((first [clear - AVR FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ra rc sp; lia | lia])) SRCL) as (_ & _ & AV2 & _ & _);
                   rewrite EA in AV2; cbn [fst] in AV2;
                   destruct f; cbn [GzWrite_m.wr_direct];
                   [ reflexivity | replace (gz_avail_in g2 =? 0) with true by (symmetry; apply Z.eqb_eq; (first [clear - AV2 AVR FRS FUEL H_ERRPLACE RATPA SP SPR SRCL errno_addrA ext f frame g g2 ra rc sp; lia | lia])); reflexivity ])
                | (symmetry; exact GH1) | exact DK2 | exact RP3 | exact SCH2 | exact CFG2 | exact ALN2 | exact FR3 | exact ST3
                | exact MI3 | exact (MemFrame.wmono_trans psegsAS mk m2 m3 WM2 WM3)
                | exact GB3 | exact C136'' | exact C144''
                | (apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C76' MU3 WM3);
                   cbn; (first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g p ra rc sp; lia | lia]))
                | (intros x Hb H76 H136; rewrite (MU3 x) by (cbn [MemFrame.outside]; (first [clear - AV0 AVR FRS FUEL H136 RATPA RNZ SP SPR SRCL errno_addrA ext f frame g p ra rc sp x; lia | lia]));
                   exact (KEEP2 x Hb H76))
                | fail ]
        | fail ].
      +  
        first [
          assert (R1 : 1 <= r < gz_avail_in g) by (first [clear - AV0 AVR FRS FUEL H_ERRPLACE RA RATPA RNZ RPOS SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia]);
          apply (gzca_dafter_moreA Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p (in_addr ia g) (gz_avail_in g) r
                   frame m2 d2 F (wz GZC_364) gp y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 (wz (errno_addrA tp)) (wz (p + 76))
                   (wz (p + 28)) (wz (shadow_of p + 3)) (wz (shadow_of (errno_addrA tp))) s9 (wz (shadow_of p + 9))
                   y28 y29 y30 y31 PRE0 RP2 XIN XSB P0 PB GB2 GF R1 ltac:((first [clear - AVR FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ra rc sp; lia | lia])) IA0 NI64 FR2 FRS ST2 MI2 C120' C136' C144' BA2);
          intros m3 MU3 WM3 MI3 GB3 RP3 FR3 ST3 C120'' C136'' C144'' BA3;
          destruct (GzWrite_m.in_adv (gz_set_again 0 g) ext r) as [g2 ext2] eqn:EA;
          pose proof (GzCompModelL.in_adv_facts ia g ext r NOFF ltac:((first [clear - FRS FUEL R1 RATPA RPOS SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia])) SRCL)
            as (SRC2 & IA2 & AV2 & NOFF2 & FD2);
          rewrite EA in SRC2, IA2, AV2, NOFF2, FD2; cbn [fst snd] in SRC2, IA2, AV2, NOFF2, FD2;
           
          assert (WST2 : GzWrite_m.wr_direct (ZHooksS.hooksS ZHooksD.G0) (S f) g ext (gs0S dk)
                         = GzWrite_m.wr_direct (ZHooksS.hooksS ZHooksD.G0) f g2 ext2 (gs0S d2))
            by (rewrite WSTEP, GH1; replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; (first [clear - FRS FUEL RATPA RPOS SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia])); first [rewrite EA; reflexivity | reflexivity]);
          assert (KP3 : forall x : word, (exists k, In k (LB ++ LBL) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
                          ~ (p + 76 <= bv_unsigned x < p + 80) -> ~ (p + 136 <= bv_unsigned x < p + 148) -> m3 x = mk x)
            by (intros x Hb H76 H136; rewrite (MU3 x) by (cbn [MemFrame.outside]; (first [clear - AV0 AVR FRS FUEL H136 R1 RA RATPA RNZ RPOS SP SPR SRCL errno_addrA ext f frame g p r ra rc sp x; lia | lia]));
                exact (KEEP2 x Hb H76));
          assert (WM23 : MemFrame.wmono psegsAS mk m3)
            by exact (MemFrame.wmono_trans psegsAS mk m2 m3 WM2 WM3);
          apply (IH Q ra sp tp fc0 m0 st0 d0 L RNG RNGk LB LBL FK lo B X p ia fd frame F ext2 g2 m3 d2 (wz 0)
                   (wz GZC_364) gp y0 y1 y2 (wz (in_addr ia g + r)) (wz r) (wz (gz_avail_in g)) (wz (in_addr ia g))
                   y14 y15 y16 y17 s9 y28 y29 y30 y31);
          first [ exact PRE0 | exact XIN | exact XSB | exact P0 | exact PB | exact FDR | (rewrite FD2; exact GFD) | exact FRS
                | exact NOFF2 | (rewrite IA2; (clear - AV0 AV2 AVR FRS FUEL HPOS HPOSP H_ERRPLACE IA0 R1 RA RATPA RNZ RPOS SP SPR SRCL errno_addrA ext f frame g g2 ia lo p r ra rc sp; lia))
                | (rewrite IA2, AV2; intros a Ha; apply NXS; (first [clear - AVR FRS FUEL H_ERRPLACE Ha R1 RATPA SP SPR SRCL a errno_addrA ext f frame g ia r ra rc sp; lia | lia]))
                | (rewrite IA2, AV2; fail)
                | (rewrite AV2; (clear - AVR FRS FUEL H_ERRPLACE R1 RATPA SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia))
                | (rewrite SRC2, length_skipn, SRCL; (first [clear - AV2 AVR FRS FUEL H_ERRPLACE R1 RATPA SP SPR SRCL errno_addrA ext f frame g g2 r ra rc sp; lia | lia]))
                | (rewrite SRC2; apply GzCompModelL.forall_skipn_keep; exact SRCR)
                | exact RP3 | exact SCH2 | exact CFG2 | exact ALN2 | exact DK2 | exact GB3 | exact GF | exact FR3 | exact ST3
                | exact C120'' | (rewrite IA2; exact C136'') | (rewrite AV2; exact C144'')
                | (apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C28' MU3 WM3);
                   cbn; (first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g p ra rc sp; lia | lia]))
                | (apply (MemFrame.rw_cells_transport psegsAS _ m2 m3 _ _ C76' MU3 WM3);
                   cbn; (first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g p ra rc sp; lia | lia]))
                | (rewrite IA2, AV2; exact BA3)
                | (rewrite IA2, SRC2;
                   rewrite <- GzCompModelL.skipn_map_comm;
                   replace (in_addr ia g + r) with (in_addr ia g + Z.of_nat (Z.to_nat r)) by (first [clear - AVR FRS FUEL H_ERRPLACE R1 RATPA SP SPR SRCL errno_addrA ext f frame g ia r ra rc sp; lia | lia]);
                   apply GzCompModelL.bytes_at_skip;
                   [ rewrite length_map, SRCL; (first [clear - AVR FRS FUEL H_ERRPLACE R1 RATPA SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia])
                   | apply (MemFrame.bytes_at_transport psegsAS _ m2 m3 _ _ BAT2 MU3);
                     rewrite length_map, SRCL, Z2Nat.id by (first [clear - AVR FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ra rc sp; lia | lia]);
                     cbn [MemFrame.disjoint_from]; repeat split; (first [clear - FRS FUEL HPOSP RATPA SP SPR SRCL errno_addrA ext f frame g ia p ra rc sp; lia | lia]) ])
                 
                | (intros gh' m4 d4 z0 z1 z2 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
                          EQ GHD D4 RP4 S4 C4 A4 FR4 ST4 MI4 WM4 GB4 C136D C144D C76D KEEPD;
                   apply (K1 gh' m4 d4 z0 z1 z2 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31);
                   first [ (rewrite WST2, EQ, AV2;
                            rewrite (GzCompModelL.in_adv_compose g ext r
                                       (gz_avail_in g - r) g2 ext2 ltac:((first [clear - FRS FUEL RATPA RPOS SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia])) ltac:((first [clear - FRS FUEL R1 RATPA SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia])) EA);
                            replace (r + (gz_avail_in g - r)) with (gz_avail_in g) by (first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia]); reflexivity)
                         | exact GHD | exact D4 | exact RP4 | exact S4 | exact C4 | exact A4 | exact FR4 | exact ST4
                         | exact MI4 | exact (MemFrame.wmono_trans psegsAS mk m3 m4 WM23 WM4)
                         | exact GB4 | exact C76D
                         | (rewrite IA2, AV2 in C136D; replace (in_addr ia g + gz_avail_in g) with (in_addr ia g + r + (gz_avail_in g - r))
                              by (first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ia r ra rc sp; lia | lia]); exact C136D)
                         | exact C144D
                         | (intros x Hb H76 H136; rewrite (KEEPD x Hb H76 H136); exact (KP3 x Hb H76 H136))
                         | fail ])
                | (intros k gh' m4 d4 z0 z1 z2 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31
                          KR EQ GHD D4 EN4 RP4 S4 C4 A4 FR4 ST4 C1204 MI4 WM4 GB4 C136D C144D C76D KEEPD;
                   rewrite AV2 in KR;
                   apply (K2 (r + k) gh' m4 d4 z0 z1 z2 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 ltac:((first [clear - AVR FRS FUEL H_ERRPLACE KR R1 RATPA SP SPR SRCL errno_addrA ext f frame g k r ra rc sp; lia | lia])));
                   first [ (rewrite WST2, EQ;
                            rewrite (GzCompModelL.in_adv_compose g ext r
                                       k g2 ext2 ltac:((first [clear - FRS FUEL RATPA RPOS SP SPR SRCL errno_addrA ext f frame g r ra rc sp; lia | lia])) ltac:((first [clear - FRS FUEL KR RATPA SP SPR SRCL errno_addrA ext f frame g k r ra rc sp; lia | lia])) EA); reflexivity)
                         | exact GHD | exact D4 | exact EN4 | exact RP4 | exact S4 | exact C4 | exact A4 | exact FR4 | exact ST4
                         | exact C1204 | exact MI4
                         | exact (MemFrame.wmono_trans psegsAS mk m3 m4 WM23 WM4)
                         | exact GB4 | exact C76D
                         | (rewrite IA2 in C136D; replace (in_addr ia g + (r + k)) with (in_addr ia g + r + k) by (first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g ia k r ra rc sp; lia | lia]); exact C136D)
                         | (rewrite AV2 in C144D; replace (gz_avail_in g - (r + k)) with (gz_avail_in g - r - k) by (first [clear - FRS FUEL RATPA SP SPR SRCL errno_addrA ext f frame g k r ra rc sp; lia | lia]); exact C144D)
                         | (intros x Hb H76 H136; rewrite (KEEPD x Hb H76 H136); exact (KP3 x Hb H76 H136))
                         | fail ])
                | fail ]
        | fail ].
  Qed.

  

End Compression.
