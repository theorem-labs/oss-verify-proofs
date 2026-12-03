(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShadowA GzCallAU GzWriteSAU GzOpenSAU GzDeflCvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzCompPfAU GzCompPf3AU GzCompPf5AU GzCompPf6AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrLitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation gzc_any := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPfAU.gzc_any.
#[local] Abbreviation munch := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch.
#[local] Abbreviation wmono := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono.
#[local] Abbreviation WDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.WRITE_DEPTH_A.
#[local] Abbreviation SEDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StrErrorStmtSAU.STRERROR_DEPTH_AU.
#[local] Abbreviation lsan_cnt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StrErrorStmtSAU.lsan_cnt.
#[local] Abbreviation PLAN_TABA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
#[local] Abbreviation SYS_ENDA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent).

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.

Section GzCompKitSA.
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
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
   
  Variable str_out : Z -> Z -> Prop.
   
  Variables (DEFLATE_STK_A DRESET_STK_A : Z).
  Hypothesis DEFL_FIT : 0 <= DEFLATE_STK_A <= DEFL_DEPTH_A.
  Hypothesis DRST_FIT : 0 <= DRESET_STK_A <= DEFL_DEPTH_A.
  

  Variables (CD CT : Z).
  Hypothesis CD_GE : GzWriteSAU.GZCOMP_NOREC_DEPTH_AU DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A
                       MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A <= CD.
  Hypothesis CT_GE : 1 <= CT.

   
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation whA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation whcA := (GzWriteSAU.gz_whandle_cAU gz_defrep gz_infrep).

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_OFFH : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_OFFL : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis ID_EQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis F_AHEAP : @GzCallAU.GZA_AHEAP_FRAME rc psegsAUS AHEAPS.
  Hypothesis F_RAUXV : @GzCallAU.GZA_RAUXV_FRAME rc psegsAUS rauxv_okA.
  Hypothesis F_SCHED : @GzCallAU.GZA_SCHED_FRAME rc psegsAUS sched_rep.
  Hypothesis F_RT : @GzCallAU.GZA_RT_FRAME rc psegsAUS rt_cellsS.
  Hypothesis F_GLOB : @GzCallAU.GZA_GLOB_FRAME rc psegsAUS glob_shzS.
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
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : @GzCallAU.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis FDK : GzStateKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzStateKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
  

  Hypothesis T_SCHED : GzCallAU.GZA_SCHED_T sched_rep.
  Hypothesis SW_AHEAP : @GzCallAU.GZA_AHEAP_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA.
  Hypothesis SW_RAUXV : @GzCallAU.GZA_RAUXV_SWR rc psegsAUS AHEAPS rauxv_okA errno_addrA sys_fpA RATPA.
  Hypothesis SW_SCHED : @GzCallAU.GZA_SCHED_SWR rc psegsAUS AHEAPS sched_rep errno_addrA sys_fpA RATPA.
  Hypothesis SW_RT : @GzCallAU.GZA_RT_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA rt_cellsS.
  Hypothesis SW_GLOB : @GzCallAU.GZA_GLOB_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA glob_shzS.
  Hypothesis SW_STKSH : @GzCallAU.GZA_STKSH_SWR rc psegsAUS AHEAPS errno_addrA sys_fpA RATPA.
  Hypothesis AWIN : GzCallAU.GZA_AHEAP_WIN AHEAPS.
  Hypothesis ABLK_SH : GzCallAU.GZA_AHEAP_BLK_SH psegsAUS AHEAPS.
  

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
  

  Hypothesis B_EQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  Hypothesis O_SH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis TSW_FIT : TrampSysStmt2SAU.WRITE_DEPTH_A <= TSWRITE_DEPTH_A.
  Hypothesis STR_FIT : StrErrorStmtSAU.STRERROR_DEPTH_AU <= STRERR_DEPTH_A.
  

  Hypothesis K_SOR : GzErrLitPfAU.GZ_STR_OUT_RO_A str_out.

   
  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
  

  Hypothesis H_SYSSHZ0 : forall m : mem, glob_shzS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS m (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).

   
  Hypothesis HINIT : @GzWriteSAU.gz_init_stmtAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                       sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS RESV
                       gz_defrep gz_infrep DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A.
  Hypothesis HDEFL : @GzDeflCvSAU.gz_deflate_cv_stmtSAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                       sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep DEFLATE_STK_A.
  Hypothesis HDRST : @GzDeflCvSAU.gz_deflateReset_cv_stmtSAU rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                       errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep
                       DRESET_STK_A.
  Hypothesis HGZE : @GzOpenSAU.gz_error_spec_sAU_stmtD rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                      sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out
                      gz_defrep gz_infrep GZERROR_DEPTH_A LOCPS.
  Hypothesis H_WRITE : TrampSysStmt2SAU.tramp_sys_writeSAU_stmt.
  Hypothesis H_STRERR : @StrErrorStmtSAU.strerrorSAU_stmt rc.
   

  

  Lemma gzca_sys_icptA : forall (L : alayout) (RNG : footprint) (st : astateA) (LBs : list ablock) (m : mem) (sp : word)
      (lo D : Z),
    AHEAPS L RNG st LBs m -> rt_cellsS m -> glob_shzS m ->
    GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG lo ->
    AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= bv_unsigned sp - D ->
    bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m (bv_unsigned sp) D ->
    TrampSysStmt2SAU.sys_icpt_preA D m RNG sp lo.
  Proof.
    intros L RNG st LBs m sp lo D Kah Krt Kgs Kfp Klo Khm Ksp Kal Kst.
    destruct (S_WIN L RNG m lo Kfp Kgs) as [Kw Kwr].
    unfold TrampSysStmt2SAU.sys_icpt_preA, TrampSysStmt2SAU.sys_asanA.
    exact (conj Klo (conj Khm (conj Ksp (conj Kal (conj Kst (conj (H_RTCELLS m Krt)
      (conj (I_IMEM L RNG st LBs m Kah) (conj (H_SYSSHZ0 m Kgs) (conj Kw Kwr))))))))).
  Qed.

  

  Lemma gzca_errno_shfpA : forall (L : alayout) (RNG : footprint) (lo : Z),
    GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG lo ->
    rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (errno_addrA (Z_to_bv 64 RATPA))) 1.
  Proof.
    intros L RNG lo H0.
    unfold GzCallAU.gz_fp0A in H0.
    destruct H0 as (_ & _ & _ & HS).
    pose proof H_ERRPLACE as (E1 & E2 & E3).
    assert (H8 : AddrAUS.img_hi mod 8 < 4) by (vm_compute; reflexivity).
    apply (ExecF.rng_sub RNG _ _ _ _ HS);
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of;
      rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia.
  Qed.

  

  Definition gzca_wcall_at (R : Z) : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (s : SysState.sysS) (errv : word) (fd n : Z) (src : list byte) (lo sp : Z)
      (gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - 272 -> sp <= 2 ^ 47 ->
    sys_cellsA m s ->
    rw_cells psegsAUS m (errno_addrA tp) [C4 errv] ->
    stk psegsAUS m lo (sp - 272) -> lo <= sp - 272 - WDA ->
    - 2 ^ 31 <= fd < 2 ^ 31 -> 0 <= n < 2 ^ 64 ->
    (bv_unsigned a1 <> 0 -> bytes_at psegsAUS m (bv_unsigned a1) src /\
                            length src = Z.to_nat (TrampSysStmt.write_src_len n)) ->
    mem_inv psegsAUS m ->
    (errno_addrA tp + 4 <= sp - 272 - WDA \/ sp - 272 <= errno_addrA tp) ->
    (SYS_ENDA <= sp - 272 - WDA \/ sp - 272 <= PLAN_TABA) ->
    (SYS_ENDA <= errno_addrA tp \/ errno_addrA tp + 4 <= PLAN_TABA) ->
    (bv_unsigned a1 <> 0 ->
       (bv_unsigned a1 + TrampSysStmt.write_src_len n <= PLAN_TABA \/ SYS_ENDA <= bv_unsigned a1) /\
       (bv_unsigned a1 + TrampSysStmt.write_src_len n <= sp - 272 - WDA \/ sp - 272 <= bv_unsigned a1) /\
       (bv_unsigned a1 + TrampSysStmt.write_src_len n <= errno_addrA tp \/ errno_addrA tp + 4 <= bv_unsigned a1)) ->
    164 <= bv_unsigned tp ->
    TrampSysStmt2SAU.sys_icpt_preA WDA m RNG (wz (sp - 272)) lo ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (errno_addrA tp) 4 ->
    (bv_unsigned a1 <> 0 -> TrampSysStmt2SAU.buf_asanA m RNG (bv_unsigned a1) (TrampSysStmt.write_src_len n)) ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (sp - 272 - lo) -> rng RNG (errno_addrA tp) 4 ->
    (let '(r, e', s') := SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0) in
     forall (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
       munch [(sp - 272 - WDA, sp - 272); (PLAN_TABA, SYS_ENDA); (errno_addrA tp, errno_addrA tp + 4);
              TrampSysStmt2SAU.stk_shadow_ivlA (wz (sp - 272)) WDA] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 272) ->
       sys_cellsA m' s' -> rw_cells psegsAUS m' (errno_addrA tp) [C4 (wz e')] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m' (sp - 272) WDA ->
       evtF psegsAUS RNG Q
         (gzc_any (wz R) sp gp tp u0 u1 u2 s0 s1 (wz r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            u3 u4 u5 u6 F R fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any (wz R) sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F AddrAUS.f_tramp_sys_write fc m).

  Lemma gzca_wcallA : forall R : Z, 0 <= R < 2 ^ 64 -> R mod 2 = 0 -> gzca_wcall_at R.
  Proof.
    intros R HR HE. unfold gzca_wcall_at.
    intros RNG Q m F fc s errv fd n src lo sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 SPL SPH SC EC ST LOW FDR NR SRC MI EAP SAP ESA BAP TP IPRE AMR BAS RIMG RSTK RERR K.
    rewrite H_EADDR in EC, EAP, ESA, BAP, AMR, RERR, K.
    assert (USP : bv_unsigned (wz (sp - 272)) = sp - 272).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SPL. lia. }
    pose proof (H_WRITE RNG (wz R) (wz (sp - 272)) gp tp t0 t1 t2 s0 s1 (wz fd) a1 (wz n) a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv fd n src lo) as HW.
    rewrite USP in HW.
    specialize (HW (proj1 (H_SYSC m s) SC) EC ST LOW eq_refl FDR eq_refl NR SRC MI EAP SAP ESA BAP TP IPRE AMR BAS
                  RIMG RSTK RERR).
    revert K HW.
    destruct (SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0))
      as [[r e'] s'].
    intros K HW.
    unfold gzc_any.
    eapply ExecF.evtF_cut; [exact HW|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & ST' &
                SC' & EC' & SZ').
    subst ms'.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even R HR HE).
    rewrite USP in MU, ST', SZ'.
    exact (K u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' MU WM MI' ST' (proj2 (H_SYSC m' s') SC') EC' SZ').
  Qed.

   
  Lemma gzca_wcall180A : gzca_wcall_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPf5AU.GZC_388.
  Proof.
    apply gzca_wcallA; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPf5AU.GZC_388;
      [first [lia | vm_compute; split; [discriminate | reflexivity]] | first [reflexivity | vm_compute; reflexivity]].
  Qed.

   
  Lemma gzca_wcall478A : gzca_wcall_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPf6AU.GZC_1148.
  Proof.
    apply gzca_wcallA; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPf6AU.GZC_1148;
      [first [lia | vm_compute; split; [discriminate | reflexivity]] | first [reflexivity | vm_compute; reflexivity]].
  Qed.

  

  Definition gzca_scall_at (R : Z) : Prop :=
    forall (RNG : footprint) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (e : Z)
      (L c cnt : word) (lo sp : Z)
      (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= sp - 272 -> sp <= 2 ^ 47 ->
    - 2 ^ 31 <= e < 2 ^ 31 -> 48 <= bv_unsigned tp ->
    ro_cells psegsAUS m (bv_unsigned tp - 48) [C8 L] -> ro_cells psegsAUS m (bv_unsigned L + 40) [C8 c] ->
    c = Z_to_bv 64 0 ->
    mem_inv psegsAUS m ->
    stk psegsAUS m lo (sp - 272) -> lo <= sp - 272 - SEDA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo ->
    rw_cells psegsAUS m AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] ->
    StrErrorStmtSAU.strerror_cellsSAU m tp cnt ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (sp - 272 - lo) ->
    rng RNG (lsan_cnt tp) 4 -> rng RNG (bv_unsigned tp - 48) 8 -> rng RNG (bv_unsigned L + 40) 8 ->
    (forall (u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
       AddrAUS.d_errmsgstr <= bv_unsigned b0 ->
       bv_unsigned b0 + Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m e)) + 1
         <= AddrAUS.d_errmsgstr + AddrAUS.dz_errmsgstr ->
       bytes_at psegsAUS m' (bv_unsigned b0)
         (map (Z_to_bv 8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.StrError.strerror_m e ++ [0])) ->
       munch [(sp - 272 - SEDA, sp - 272); (lsan_cnt tp, lsan_cnt tp + 4)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 272) ->
       rw_cells psegsAUS m' AddrAUS.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)] ->
       rw_cells psegsAUS m' (lsan_cnt tp) [C4 cnt] ->
       evtF psegsAUS RNG Q
         (gzc_any (wz R) sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
            u3 u4 u5 u6 F R fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any (wz R) sp gp tp t0 t1 t2 s0 s1 (wz e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_strerror fc m).

  Lemma gzca_scallA : forall R : Z, 0 <= R < 2 ^ 64 -> R mod 2 = 0 -> gzca_scall_at R.
  Proof.
    intros R RR R2. unfold gzca_scall_at.
    intros RNG Q m F fc e L c cnt lo sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SPL SPH HE HT RL RC C0 MI ST LO KH RI SC RIMG RLO RCNT RTP RL40 K.
     
    assert (EU : bv_unsigned (Z_to_bv 64 (sp - 272)) = sp - 272).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SPL.
      rewrite Z_to_bv_unsigned. apply bv_wrap_small.
      assert (M64 : bv_modulus 64 = 18446744073709551616) by reflexivity. rewrite M64. lia. }
    rewrite <- EU in ST, LO, RLO.
     
    pose proof (H_STRERR RNG (wz R) (wz (sp - 272)) gp tp t0 t1 t2 s0 s1 (wz e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6 F fc m e L c cnt lo eq_refl HE HT RL RC C0 MI ST LO KH RI SC RIMG RLO RCNT RTP RL40)
      as HS.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPfAU.gzc_any.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut; [exact HS |].
    intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & E & B1 & B2 & BA & MU & WM & MI'
                & ST' & RI' & CN').
    subst ms'.
    rewrite EU in MU, ST'.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even R RR R2).
    exact (K u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' B1 B2 BA MU WM MI' ST' RI' CN').
  Qed.

   
  Lemma gzca_scall608A : gzca_scall_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPf3AU.GZC_1548.
  Proof.
    apply gzca_scallA.
    - split; [vm_compute; discriminate | vm_compute; reflexivity].
    - vm_compute; reflexivity.
  Qed.

   
  Lemma gzca_scall6acA : gzca_scall_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzCompPf3AU.GZC_1712.
  Proof.
    apply gzca_scallA.
    - split; [vm_compute; discriminate | vm_compute; reflexivity].
    - vm_compute; reflexivity.
  Qed.

  

  Lemma gzca_buf_asan_blkA : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3)
      (B n : Z),
    AHEAPS L RNG s LBs m -> In (GzCallAU.to_ablockS k) LBs ->
    LibBlkMapA.ab3_addr k <= B -> B + n <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k -> 0 <= n ->
    TrampSysStmt2SAU.buf_asanA m RNG B n.
  Proof using L4 AWIN ABLK_SH.
    intros L RNG s LBs m k B n H Hk HB HE Hn.
    unfold TrampSysStmt2SAU.buf_asanA.
    destruct (Z.eq_dec n 0) as [E | NE]; [left; exact E | right].
    assert (Hp : 0 < n) by (clear - Hn NE; lia).
    destruct (AWIN L RNG s LBs m k B n H Hk HB HE Hp) as [AW WS].
    pose proof (ABLK_SH L RNG s LBs m k B n H Hk HB HE Hp) as SH.
    destruct (L4 L RNG s LBs m k H Hk) as [FP _].
    split; [exact SH |]. split; [exact AW |]. split; [exact WS |].
    eapply ExecF.rng_sub; [exact FP | clear - HB; lia | clear - HE; lia].
  Qed.
End GzCompKitSA.
