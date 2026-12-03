(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectCallAU.
 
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
  Hypothesis H_SYSSHZ0 : forall m : mem, glob_shzS m ->
    ShadowA.shz0 psegsAUS m (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
  Hypothesis H_WRITE : TrampSysStmt2SAU.tramp_sys_writeSAU_stmt.
  Hypothesis H_TP_BIND : RATPA = ABase.ATP.
  Hypothesis H_LOC_BIND : LOCPS = AciLocaleSAU.LOCP_SAU.
  Hypothesis S_FPR : GzCallAU.GZA_SYS_FP_RANGE AddrAUS.d_fabsent sys_fpA.
  Hypothesis E_SAPART : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= errno_addrA (Z_to_bv 64 RATPA)
    \/ errno_addrA (Z_to_bv 64 RATPA) + 4 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent.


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
    TrampSysStmt2SAU.buf_asanA m RNG P n ->
    0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
    TrampSysStmt2SAU.buf_asanA m RNG P' n'.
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
      1 <= r < av -> av < 2 ^ 31 -> 0 < NI -> NI + av <= 2 ^ 64 -> NI + 2^31 < 2^64 ->
      rw_cells psegsAUS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAUS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAUS m2 ->
      rw_cells psegsAUS m2 (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
      rw_cells psegsAUS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsAUS m2 (p + 144) [C4 (wz av)] ->
      TrampSysStmt2SAU.buf_asanA m2 RNG2 NI av ->
      (forall m3 : mem,
         MemFrame.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 -> MemFrame.wmono psegsAUS m2 m3 -> mem_inv psegsAUS m3 ->
         gz_blkA m3 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 ->
         rw_cells psegsAUS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS m3 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAUS m3 (bv_unsigned sp - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))] ->
         rw_cells psegsAUS m3 (p + 136) [C8 (wz (NI + r))] -> rw_cells psegsAUS m3 (p + 144) [C4 (wz (av - r))] ->
         TrampSysStmt2SAU.buf_asanA m3 RNG2 (NI + r) (av - r) ->
         forall u10 u11 u12 : word, evtF psegsAUS RNG2 Q
           (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) u10 u11 u12 a3 a4 a5 a6 a7 s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10
              (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_312 fc0 m3)) ->
      evtF psegsAUS RNG2 Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
           s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_388 fc0 m2).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p NI av r frame m2 d2 F
           x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6
           PRE0 RP XIN XSB P0 PB GB GF RR AVR NI0 NIB NIW FR FRS STk MI C120 C136 C144 BA K.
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
    assert (RIMG : rng RNG2 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    apply (@gzc_p388AU RNG2 Q p r av NI SP m2 F fc0 x1 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10
             t3 t4 t5 t6 RIMG MI P0 GB GF C144 ltac:(lia) C136 NI0 NIW ltac:(right; lia)).
    { intros E. exfalso. lia. }
    intros _ m3 MU3 WM3 MI3 GB3 C144' C136'. split; [intros E; exfalso; lia |]. intros _ u10 u11 u12.
     
    set (Wb := map (fun i => (p + 136 + Z.of_nat i, p + 136 + Z.of_nat i + 1)) (seq 0 12)).
    assert (MUb : MemFrame.munch Wb m2 m3).
    { intros x Hx. apply MU3. unfold Wb in Hx. cbn [map seq MemFrame.outside] in Hx |- *.
      split; [| split; [| exact I]]; intros Hr; lia. }
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (WOKb : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP Wb).
    { unfold GzCallAU.gz_wr_okA, Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; apply BOK; lia |]). apply Forall_nil. }
    assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                    (forall a, fst iv <= a < snd iv -> X a \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                         Wb).
    { unfold Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; intros a Ha; left; apply XSB; lia |]). apply Forall_nil. }
    assert (BLW : forall b, In b (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
    destruct (W_STKSH L RNG2 _ _ m2 m3 lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM3 WOKb) as (K1 & K2).
    assert (RP3 : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2).
    { split; [| split; [exact XP | split; [exact ND | exact IDS]]].
      split; [exact FPK |]. split; [exact MI3 |].
      split; [apply (MemFrame.stk_transport_disjoint psegsAUS _ m2 m3 lo SP STK2 MU3 WM3);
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
    assert (FR3 : rw_cells psegsAUS m3 (SP - 272) frame).
    { apply (MemFrame.rw_cells_transport psegsAUS _ m2 m3 _ frame FR MU3 WM3).
      rewrite FRS. cbn. lia. }
    assert (ST3 : stk psegsAUS m3 lo (SP - 272)).
    { apply (MemFrame.stk_transport_disjoint psegsAUS _ m2 m3 lo (SP - 272) STk MU3 WM3).
      cbn. lia. }
    assert (C120' : rw_cells psegsAUS m3 (SP - 120) [C8 (wz (Z.land (errno_addrA tp) 7 + 3))]).
    { apply (MemFrame.rw_cells_transport psegsAUS _ m2 m3 _ _ C120 MU3 WM3).
      cbn. lia. }
     
    assert (BA3 : TrampSysStmt2SAU.buf_asanA m3 RNG2 (NI + r) (av - r)).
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
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
        split; [exact AM |]. split; [exact AN |]. exists RLO, RHI.
        split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [exact R4 |].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *.
        destruct SW as (W0 & W1 & W2). split; [exact W0 |]. split; [exact W1 |].
        intros k Hk. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs in *. apply WM3. exact (W2 k Hk). }
    exact (K m3 MU3 WM3 MI3 GB3 RP3 FR3 ST3 C120' C136' C144' BA3 u10 u11 u12).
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
      0 < av < 2 ^ 31 -> 0 < NI -> NI + av <= 2 ^ 64 -> NI + 2^31 < 2^64 ->
      rw_cells psegsAUS m2 (bv_unsigned sp - FRAME_A) frame -> cells_size frame = Z.to_nat FRAME_A ->
      stk psegsAUS m2 lo (bv_unsigned sp - FRAME_A) -> mem_inv psegsAUS m2 ->
      rw_cells psegsAUS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsAUS m2 (p + 144) [C4 (wz av)] ->
      (forall m3 : mem,
         MemFrame.munch [(p + 136, p + 144); (p + 144, p + 148)] m2 m3 -> MemFrame.wmono psegsAUS m2 m3 -> mem_inv psegsAUS m3 ->
         gz_blkA m3 p ->
         call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2 ->
         rw_cells psegsAUS m3 (bv_unsigned sp - FRAME_A) frame -> stk psegsAUS m3 lo (bv_unsigned sp - FRAME_A) ->
         rw_cells psegsAUS m3 (p + 136) [C8 (wz (NI + av))] -> rw_cells psegsAUS m3 (p + 144) [C4 (wz 0)] ->
         forall u10 u11 u12 : word, evtF psegsAUS RNG2 Q
           (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) u10 u11 u12 a3 a4 a5 a6 a7 s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10
              (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_1804 fc0 m3)) ->
      evtF psegsAUS RNG2 Q
        (gzc_any x1 (bv_unsigned sp) gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz av) a1 a2 a3 a4 a5 a6 a7
           s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_388 fc0 m2).
  Proof.
    intros Q ra sp tp fc0 m0 st0 d0 L RNG RNG2 LB LBL FK lo B X p NI av frame m2 d2 F
           x1 gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6
           PRE0 RP XIN XSB P0 PB GB GF AVR NI0 NIB NIW FR FRS STk MI C136 C144 K.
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
    assert (RIMG : rng RNG2 AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { destruct P15 as (_ & _ & R3 & _).
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk L RNG RNG2 _ _ FPK R3).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img. vm_compute. discriminate. }
    apply (@gzc_p388AU RNG2 Q p av av NI SP m2 F fc0 x1 gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10
             t3 t4 t5 t6 RIMG MI P0 GB GF C144 ltac:(lia) C136 NI0 NIW ltac:(right; lia)).
    { intros E. exfalso. lia. }
    intros _ m3 MU3 WM3 MI3 GB3 C144' C136'. split; [| intros E; exfalso; exact (E eq_refl)]. intros _ u10 u11 u12.
    rewrite Z.sub_diag in C144'.
    set (Wb := map (fun i => (p + 136 + Z.of_nat i, p + 136 + Z.of_nat i + 1)) (seq 0 12)).
    assert (MUb : MemFrame.munch Wb m2 m3).
    { intros x Hx. apply MU3. unfold Wb in Hx. cbn [map seq MemFrame.outside] in Hx |- *.
      split; [| split; [| exact I]]; intros Hr; lia. }
    assert (BOK : forall a, p <= a < p + 248 -> exists k : ablk3, In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)
                    /\ ab3_addr k <= a /\ a + 1 <= ab3_addr k + ab3_size k).
    { intros a Ha. destruct (XIN a (XSB a Ha)) as (k & Hk & Hr). exists k. split; [| lia].
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. exact Hk. }
    assert (WOKb : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo SP Wb).
    { unfold GzCallAU.gz_wr_okA, Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; apply BOK; lia |]). apply Forall_nil. }
    assert (WXb : Forall (fun iv => (lo <= fst iv /\ snd iv <= SP) \/
                                    (forall a, fst iv <= a < snd iv -> X a \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp a))
                         Wb).
    { unfold Wb. cbn [map seq].
      repeat (apply Forall_cons; [right; cbn [fst snd]; intros a Ha; left; apply XSB; lia |]). apply Forall_nil. }
    assert (BLW : forall b, In b (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b + ABase.ab_size b <= ATOP)
      by (intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ AH2 Hb)))).
    destruct (W_STKSH L RNG2 _ _ m2 m3 lo SP Wb CD SZ2 SW2 AH2 P9 S47 LD MUb WM3 WOKb) as (K1 & K2).
    assert (RP3 : call_postA CD sp tp L RNG LB LBL FK X lo m0 st0 d2 m3 LBL fc0 B RNG2).
    { split; [| split; [exact XP | split; [exact ND | exact IDS]]].
      split; [exact FPK |]. split; [exact MI3 |].
      split; [apply (MemFrame.stk_transport_disjoint psegsAUS _ m2 m3 lo SP STK2 MU3 WM3);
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
    assert (FR3 : rw_cells psegsAUS m3 (SP - 272) frame).
    { apply (MemFrame.rw_cells_transport psegsAUS _ m2 m3 _ frame FR MU3 WM3).
      rewrite FRS. cbn. lia. }
    assert (ST3 : stk psegsAUS m3 lo (SP - 272)).
    { apply (MemFrame.stk_transport_disjoint psegsAUS _ m2 m3 lo (SP - 272) STk MU3 WM3).
      cbn. lia. }
    exact (K m3 MU3 WM3 MI3 GB3 RP3 FR3 ST3 C136' C144' u10 u11 u12).
  Qed.
End Compression.
