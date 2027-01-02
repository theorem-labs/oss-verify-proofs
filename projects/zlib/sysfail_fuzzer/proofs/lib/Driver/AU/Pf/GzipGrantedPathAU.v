(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU GzOpenSAU ZliftSKitA GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipErrorCasesAU GzErrorWalkSAU GzipErrorWriteTailAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA CalleeI6a GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorStrlenKitSAU GzErrorMsgRouteKit3SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseDPathSAU GzErrorMsgPre2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipMallocSpecAU GzipErrorAllocPostAU GzErrMsgH3A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipMessageAllocationAU GzipMessageEntryAU GzipMessageModelAU GzipDirectMemoryAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseDSAU GzipReadLiteralAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA CalleeSnpSH6a CalleeSnp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrPathBr2AU GzErrMsgRo2A.
Section Granted.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable RESV : list (Z * Z).
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_DEPTH_SA : Z.
  Variable LOCPS : Z.

  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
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
   
  Hypothesis HMALLOC : @GzipMallocSpecAU.malloc_spec_sAU_stmt rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK.
  Hypothesis HMDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK <= GZERROR_DEPTH_SA.
  Hypothesis HSDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK <= GZERROR_DEPTH_SA.
  Hypothesis H_TAIL8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMallocTail.ablock_tail8 AI.
  Hypothesis H_RTC : forall m : mem, rt_cellsS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m.
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis W_LOC : @GzCallAU.GZA_LOCALE_WR rc psegsAUS AHEAPS RATPA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis X_BELOW : GzCallAU.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_OFFH : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis APRES_STK : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis APRES_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis APRES_SHIFT : @GzCallAU.GZA_APRES_SHIFT rc apresS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallAU.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis GLOBALS : forall m, glob_shzS m -> GlobShzA.glob_shz_tabA m.
  Hypothesis RO_KEEP : forall blocks q tp (m m' : mem),
    tp = Z_to_bv 64 RATPA ->
    apresS blocks q (fun x => False \/ GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA tp x) m m' ->
    forall x, AddrAUS.img_lo <= x < AddrAUS.seg1_lo -> m' (wa (shadow_of x)) = m (wa (shadow_of x)).
  Hypothesis ROWS : forall L, atraces_okS L -> In [ABase.AMALLOC_PC; AddrAUS.f_gz_error + 248] (ABase.al_U L).
  Definition ready_to_format (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 msg : word)
    (F : bvmap 5 word) (fc : bv 32) L RNG (m : mem) (d : DSA) LB LBL FK p g err (s : list Z) lo B
    (res : gzst * DSA) st' R ms : Prop :=
    let n := gz_msg_size g s in
    let id := Z.to_N (DState.d_alloc_n d) in
    let '(g',d') := res in
    exists (fresh : ablk3) (ar pa : Z) (junk : list byte) (stored current : mem)
      (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word),
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 ar) (Z_to_bv 64 n) (Z_to_bv 64 GzipErrorWriteTailAU.GEA_FMT)
                 (Z_to_bv 64 pa) (Z_to_bv 64 GzipErrorWriteTailAU.GEA_SEP) msg a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_snprintf) fc None current (seg_rom psegsAUS) /\
      g' = gz_set_errmsg err (GzMsg id (gz_path g ++ [58;32] ++ s)) g /\
      d' = DState.sd_alloc_n (DState.sd_t (DState.sd_blocks d ((id,(fst (fst fresh),n)) :: DState.d_blocks d))
             (GzMallocCalleeSAU.malloc_tA d (DslZlibS.zt_errno (DState.d_t d)))) (DslBytes.m32 (DState.d_alloc_n d + 1)) /\
      LibBlkMapA.ab3_addr fresh = ar /\ LibBlkMapA.ab3_size fresh = n /\ 0 < ar /\ 0 <= pa < 2^64 /\
      @GzOpenSAU.cpostA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS
        GZERROR_DEPTH_SA sp tp L RNG LB LBL FK (GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g)
        lo m st' d' stored (fresh::LBL) fc B R /\
      GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) stored current /\
      GzCallAU.gz_bkeepA d d' LBL (fun _ => False) /\ GzCallAU.gz_lkeepA d d' LBL (fresh::LBL) /\
      AHEAPS L R (ModelA.psa_m st') (GzCallAU.gz_blocksA LB (fresh::LBL) FK) current /\
      mem_inv psegsAUS current /\ stk psegsAUS current lo (bv_unsigned sp) /\ glob_shzS current /\
      rw_cells psegsAUS current (p+120) [C4 (Z_to_bv 64 err)] /\ rw_cells psegsAUS current (p+128) [C8 (Z_to_bv 64 ar)] /\
      rw_cells psegsAUS current ar [CB (Z.to_nat n) junk] /\ GzLeafStateAU.blk_shA current ar n /\
      CalleeSnpSH6a.hstrA R current ar n lo (bv_unsigned sp) pa (gz_path g) /\
      CalleeSnp6a.astr_ok R current (bv_unsigned msg) s.

  Definition granted_execution : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      GzipErrorCasesAU.gzerr_msg_okA sched_fp errno_addrA sys_fpA aclientS str_out RNG m LB LBL FK sp tp d p g a2 (Some s) ->
      GzPathS.gz_path_ok g ->
      GzOpenSAU.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      @GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      GzipErrorCasesAU.gzerr_aefA d = false ->
      ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st
        (ready_to_format ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m d LB LBL FK p g err s lo B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Lemma after_allocation :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z) (ms : machine_state),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      0 < p -> gz_s32 err ->
      GzipErrorCasesAU.gzerr_msg_okA sched_fp errno_addrA sys_fpA aclientS str_out RNG m LB LBL FK sp tp d p g a2 (Some s) ->
      GzPathS.gz_path_ok g ->
      GzOpenSAU.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      @GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      GzipErrorCasesAU.gzerr_aefA d = false ->
      GzipMessageAllocationAU.prefix AI apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
        sys_cellsA errno_addrA sys_fpA rt_cellsS glob_shzS atraces_okS aresv_okS RESV GZERROR_DEPTH_SA
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m st d LB LBL FK p g err s lo B ms ->
      ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err (Some s) d) st
        (ready_to_format ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m d LB LBL FK p g err s lo B) ms.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m st d LB LBL FK p g err s lo B ms Em NEM Hp Herr Hmsg HPO Hrep Hheap Hloc Hpre AB prefix.
    pose proof Hpre as Hpre0. unfold GzOpenSAU.cpreA in Hpre0.
    eapply (GzipMessageModelAU.granted RESV RNG g err s d st _ _ _ Em NEM AB).
    - exact prefix.
    - intros d1 st1 RNG1 ms1 (before & ready & HQ1).
      destruct ready as (ks & j8 & m2 & m3 & m4 & t0c & t1c & t2c & a1c & a2c & a3c & a4c & a5c & a6c & a7c &
      t3c & t4c & t5c & t6c & -> & INS & Hka & Hkz & HP0 & HPB & HQA & LOA & LO80 & S47 & FSTK & FIMG & SEP & X1 & P1 & HB & P15 & MU12 & WM12 & WFX & PRE2 & CHG3 & MI3 & PRE3 & CHG4 & MI4 & ST4 & PRE4 & PREM & FR4 & C120d & C128d & BLK4 & path4 & USP).
      pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
      pose proof (proj1 (proj1 PRE4)) as HA4.
      destruct HQ1 as (t0d & t1d & t2d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & m5 & LBL5 & ar
                       & -> & CP5 & BK5 & LK5 & MR5).
      destruct MR5 as (_ & _ & positive & align & fresh & junk & -> & addr & size & model & dest & dest_shadow).
      rewrite (GzipMessageEntryAU.gecdo_ret_pcA (AddrAUS.f_gz_error + 248) ltac:(vm_compute; reflexivity)).
      destruct (GzErrorCaseDSAU.gecdo_malloc_midA AI apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
            rt_cellsS glob_shzS aclientS L4 C_APRES C_ABOVE X_BELOW C_HEAP X_OFFH
            L RNG RNG1 m4 m5 st st1 d d1 LB LBL (fresh::LBL) FK sp tp fc lo B p ks err 0 _ X1 HA4 INS Hka
            Hkz BLK4 HP0 HPB LOA LO80 S47 FSTK FIMG FR4 ltac:(reflexivity) C120d C128d CP5)
        as (IkS5 & FR5 & C120e & C128e & BLK5 & FPA5 & FSTK5 & FIMG5 & MI5 & ST5).
      pose proof (proj1 CP5) as (_ & _ & _ & _ & heap5 & _ & keep5 & _).
      assert (path5 : GzipMessageEntryAU.path_at_malloc LBL m5 p g).
      { eapply GzErrorCaseDSAU.malloc_keeps_path; [exact C_APRES|exact C_HEAP|exact X_OFFH|exact X1|exact HA4|exact heap5|exact keep5| |exact INS|exact Hka|exact Hkz|exact path4].
        intros k in_old. now right. }
      destruct path5 as (pa & kp & in_path & path_addr & path_cap & path_apart & C32e & path_data & path_shadow).
      pose proof (rw_cells_bound psegsAUS _ _ _ dest) as [blo bhi].
      pose proof (rw_cells_bound psegsAUS _ _ _ path_data) as [plo phi].
      assert (msgsize : 1 <= gz_msg_size g s).
      { unfold gz_msg_size. lia. }
      assert (ar64 : ar < 2^64).
      { cbn [cells_size csize] in bhi. rewrite Nat.add_0_r, Z2Nat.id in bhi by lia. lia. }
      eapply GzipErrorWriteTailAU.gea_m_okA with (pa := pa) (w128 := Z_to_bv 64 0).
      + exact Hp.
      + lia.
      + lia.
      + cbn [cells_size csize] in phi. lia.
      + exact MI5.
      + exact C128e.
      + exact C32e.
      + exact BLK5.
      + exact FPA5.
      + intros m6 MU6 WM6 MI6 C128f C32f SZ6.
        pose proof (proj1 PREM) as (_ & _ & _ & _ & _ & syspre & _ & _ & page & _).
        pose proof (proj2 (proj2 (L1 _ _ _ _ _ _ syspre))) as room. rewrite USP in room.
        pose proof (proj1 CP5) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rt5 & glob5 & zero5 & window5).
        rewrite USP in zero5, window5.
        set (q := bv_unsigned sp - 80) in *.
        assert (live : forall b, In b (fresh::LBL) -> In (GzCallAU.to_ablockS b) (GzCallAU.gz_blocksA LB (fresh::LBL) FK)).
        { intros k member. unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. now right. }
        assert (write_ok : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB (fresh::LBL) FK) lo q [(p+128,p+136)]).
        { constructor; [|constructor]. right. exists ks. split; [exact (live ks IkS5)|]. cbn. lia. }
        assert (q47 : q <= 2^47) by (unfold q; lia).
        pose proof (W_AHEAP _ _ _ _ m5 m6 lo q _ heap5 page q47 MU6 WM6 write_ok) as heap6.
        pose proof (W_RT _ _ _ _ m5 m6 lo q _ rt5 heap5 page q47 MU6 WM6 write_ok) as rt6.
        pose proof (W_STKSH _ _ _ _ m5 m6 lo q _ ABase.AMALLOC_STACK zero5 window5 heap5 page q47 room MU6 WM6 write_ok) as [zero6 window6].
        assert (path6 : rw_cells psegsAUS m6 pa [CB (length (gz_path g) + 1) (GzStateP.zbytes (gz_path g ++ [0]))]).
        { eapply rw_cells_transport; [exact path_data|exact MU6|exact WM6|].
          cbn [disjoint_from cells_size csize]. lia. }
        assert (stack6 : stk psegsAUS m6 lo q).
        { eapply stk_transport_disjoint; [exact ST5|exact MU6|exact WM6|]. cbn [disjoint_from]. lia. }
        pose proof (GzipDirectMemoryAU.block_shadow AI _ _ _ _ _ _ _ m5 m6 kp heap5 heap6 (live kp (or_intror in_path))) as [_ sh].
        assert (sh6 : GzLeafStateAU.blk_shA m6 pa (Z.of_nat (length (gz_path g)) + 1)).
        { apply (GzLeafStateAU.blk_shA_agree m5 m6 pa _ plo path_shadow); intros; apply sh; lia. }
        assert (nonul : ~ In (Z_to_bv 8 0) (GzStateP.zbytes (gz_path g))).
        { apply GzErrorCaseDPathSAU.gecdo_zb_nonulA. apply GzErrorCaseDPathSAU.gecdo_path_bytesA.
          destruct Hrep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & ranges & _).
          exact ranges. }
        pose proof (GzErrorCaseDPathSAU.gecdo_cells_str_bytesA psegsAUS m6 pa (gz_path g) path6) as bytes6.
        assert (zlen : length (GzStateP.zbytes (gz_path g)) = length (gz_path g)) by apply length_map.
        assert (imglo : AddrAUS.img_hi <= lo).
        { eapply Z.le_trans; [|exact LOA]. eapply Z.le_trans; [|exact ALO]. apply Z.leb_le. reflexivity. }
        assert (path_call : exists slack, A_strlenA.strlen_okA RNG1 m6 q pa (GzStateP.zbytes (gz_path g)) slack).
        { apply (GzErrorMsgRouteKit3SAU.gemr_strlen_heap2A AI H_TAIL8 L RNG1 _ _ m6 (fst (fst kp)) pa (LibBlkMapA.ab3_size kp) q _ heap6).
          - rewrite <- path_addr. exact (live kp (or_intror in_path)).
          - rewrite zlen. exact path_cap.
          - exact bytes6.
          - exact nonul.
          - rewrite zlen. exact (proj1 sh6).
          - exact (H_RTC m6 rt6).
          - exact (GlobRelroHeapA.rtsl_heapA AI _ _ _ _ _ heap6).
          - exact MI6.
          - change (HIGHMEM_LO <= q - ABase.AMALLOC_STACK). unfold HIGHMEM_LO in *. lia.
          - exact q47.
          - exact zero6.
          - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrB.mapped_of_stk m6 lo q); [exact stack6|exact room|unfold Callee6a.AM_STK; lia|exact imglo].
          - change (ATOP + 8 <= q - ABase.AMALLOC_STACK). unfold GzCallAU.GZA_PAGE in page. lia.
          - exact FIMG5.
          - apply (ExecF.rng_sub RNG1 lo (bv_unsigned sp - lo)); [exact FSTK5|exact room|unfold q, Callee6a.AM_STK; lia].
          - exact plo. }
        destruct path_call as [slackp okp]. rewrite <- USP in okp.
        eapply GzErrorStrlenKitSAU.gea_strlen_callA with (s := pa) (str := GzStateP.zbytes (gz_path g)) (slack := slackp);
          [exact okp|reflexivity|].
        intros t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e m7 keep7.
        rewrite (GzipMessageEntryAU.gecdo_ret_pcA (AddrAUS.f_gz_error + 288) ltac:(vm_compute; reflexivity)).
        apply GzipErrorWriteTailAU.gea_sl3A.
        rewrite USP in keep7.
        assert (highroom : HIGHMEM_LO <= q - ABase.AMALLOC_STACK) by (unfold HIGHMEM_LO; lia).
        assert (chg7 : GzCallAU.gz_stk_chgA psegsAUS lo q m6 m7).
        { apply (GzErrorMsgPre2SAU.gea_strlen_chgA m6 m7 lo q ABase.AMALLOC_STACK keep7 zero6); first [exact room|exact highroom|exact q47|apply Z.le_refl]. }
        pose proof (GzErrorCaseDPathSAU.gecdo_chg_munchA m6 m7 lo q chg7) as MU7.
        assert (stack_write : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB (fresh::LBL) FK) lo q [(lo,q)]).
        { constructor; [left; cbn; lia|constructor]. }
        pose proof (W_AHEAP _ _ _ _ m6 m7 lo q _ heap6 page q47 MU7 (proj1 chg7) stack_write) as heap7.
        pose proof (W_RT _ _ _ _ m6 m7 lo q _ rt6 heap6 page q47 MU7 (proj1 chg7) stack_write) as rt7.
        pose proof (W_GLOB _ _ _ _ m5 m6 lo q _ glob5 heap5 page q47 MU6 WM6 write_ok) as glob6.
        pose proof (W_GLOB _ _ _ _ m6 m7 lo q _ glob6 heap6 page q47 MU7 (proj1 chg7) stack_write) as glob7.
        destruct Hmsg as ((read_msg & chars & _) & _ & _ & bounded & slack0 & _ & _ & (sh_msg & _) & (low & high) & _).
        set (a := bv_unsigned a2) in *.
        assert (total : length (GzStateP.zbytes s) = length s) by apply length_map.
        pose proof (GzDpostSeqAU.gz_fp0A_fpkA AddrAUS.img_lo AddrAUS.img_hi L RNG RNG1 lo ltac:(apply Z.leb_le; reflexivity) ltac:(apply Z.leb_le; reflexivity)
                      LOA (proj1 (proj1 CP5)) P15) as fp7.
        assert (shadow7 : shz psegsAUS m7 a (Z.of_nat (length s) + 1)).
        { assert (hold : forall x, a <= x < a + Z.of_nat (length s) + 1 -> m7 (wa (shadow_of x)) = m (wa (shadow_of x))).
          { intros x in_string. assert (image_byte : AddrAUS.img_lo <= x < AddrAUS.seg1_lo) by lia.
            pose proof (GzipReadLiteralAU.shadow_window p lo (bv_unsigned sp) x (proj2 (proj2 BLK4)) LOA ltac:(lia) image_byte) as (fr & handle & free).
            assert (xb : 0 <= shadow_of x < 2^64).
            { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
            rewrite (GzipReadLiteralAU.shadow_keep _ _ _ x MU7 free xb), (GzipReadLiteralAU.shadow_keep _ _ _ x MU6 handle xb).
            rewrite (RO_KEEP _ _ _ _ _ X1 keep5 _ image_byte).
            change (m4 (wa (shadow_of x)) = m (wa (shadow_of x))).
            rewrite (GzipReadLiteralAU.shadow_keep _ _ _ x (GzErrorCaseDPathSAU.gecdo_chg_munchA _ _ _ _ CHG4) free xb).
            rewrite (GzipReadLiteralAU.shadow_keep _ _ _ x (GzErrorCaseDPathSAU.gecdo_chg_munchA _ _ _ _ CHG3) free xb).
            exact (GzipReadLiteralAU.shadow_keep _ _ _ x MU12 fr xb). }
          eapply (GzLeafStateAU.shz_agreeA psegsAUS m m7 a _ ltac:(lia) sh_msg); intros; apply hold; lia. }
        pose proof (proj2 (proj2 (proj2 keep7))) as MI7.
        assert (stack7 : stk psegsAUS m7 lo q).
        { apply (GzErrorCaseDPathSAU.gecdo_stk_definedA m6 m7 lo q stack6 (proj1 chg7) (proj1 (proj2 (proj2 keep7))) imglo). }
        assert (okm : exists slack, A_strlenA.strlen_okA RNG1 m7 q a (GzStateP.zbytes s) slack).
        { apply (GzipReadLiteralAU.message_length RNG1 m m7 a _ q).
          - destruct Hpre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _) _]. exact inv.
          - exact MI7.
          - apply GzErrorCaseDPathSAU.gecdo_str_bytesA. exact read_msg.
          - now apply GzErrorCaseDPathSAU.gecdo_zb_nonulA.
          - exact low.
          - now rewrite total.
          - now rewrite total.
          - exact (GLOBALS _ glob7).
          - exact (H_RTC m7 rt7).
          - exact (GlobRelroHeapA.rtsl_heapA AI _ _ _ _ _ heap7).
          - exact highroom.
          - exact q47.
          - exact (proj1 (proj2 keep7)).
          - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_mnBrB.mapped_of_stk m7 lo q); [exact stack7|exact room|unfold Callee6a.AM_STK; lia|exact imglo].
          - exact FIMG5.
          - exact (proj2 (proj2 (proj2 fp7))).
          - apply (ExecF.rng_sub RNG1 lo (bv_unsigned sp - lo)); [exact FSTK5|exact room|unfold q, Callee6a.AM_STK; lia]. }
        destruct okm as [slack okm]. rewrite <- USP in okm.
        eapply GzErrorStrlenKitSAU.gea_strlen_callA with (s := a) (str := GzStateP.zbytes s) (slack := slack);
          [exact okm|symmetry; apply Z_to_bv_bv_unsigned|].
        intros t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f m8 keep8.
        rewrite (GzipMessageEntryAU.gecdo_ret_pcA (AddrAUS.f_gz_error + 300) ltac:(vm_compute; reflexivity)).
        rewrite USP in keep8.
        assert (chg8 : GzCallAU.gz_stk_chgA psegsAUS lo q m7 m8).
        { apply (GzErrorMsgPre2SAU.gea_strlen_chgA m7 m8 lo q ABase.AMALLOC_STACK keep8 (proj1 (proj2 keep7)));
            first [exact room|exact highroom|exact q47|apply Z.le_refl]. }
        pose proof (GzErrorCaseDPathSAU.gecdo_chg_munchA m7 m8 lo q chg8) as MU8.
        pose proof (W_AHEAP _ _ _ _ m7 m8 lo q _ heap7 page q47 MU8 (proj1 chg8) stack_write) as heap8.
        pose proof (W_GLOB _ _ _ _ m7 m8 lo q _ glob7 heap7 page q47 MU8 (proj1 chg8) stack_write) as glob8.
        assert (stack8 : stk psegsAUS m8 lo q).
        { apply (GzErrorCaseDPathSAU.gecdo_stk_definedA m7 m8 lo q stack7 (proj1 chg8) (proj1 (proj2 (proj2 keep8))) imglo). }
        assert (frame6 : rw_cells psegsAUS m6 (bv_unsigned sp + -80) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { eapply rw_cells_transport; [exact FR5|exact MU6|exact WM6|]. cbn [disjoint_from cells_size csize]. unfold q in *. lia. }
        assert (outside_frame : disjoint_from [(lo,q)] (bv_unsigned sp + -80) 80).
        { cbn [disjoint_from]. unfold q. lia. }
        pose proof (rw_cells_transport psegsAUS [(lo,q)] m6 m7 _ _ frame6 MU7 (proj1 chg7) outside_frame) as frame7.
        pose proof (rw_cells_transport psegsAUS [(lo,q)] m7 m8 _ _ frame7 MU8 (proj1 chg8) outside_frame) as frame8.
        pose proof (proj2 (proj2 (proj2 keep8))) as MI8.
        eapply GzipErrorWriteTailAU.gea_tailA with (j8 := j8).
        * lia.
        * lia.
        * unfold GzStateP.zbytes. rewrite !length_map. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HPO. lia.
        * exact MI8.
        * exact stack8.
        * exact frame8.
        * exact LO80.
        * exact S47.
        * exact FSTK5.
        * intros full_stack8.
          assert (stack6full : stk psegsAUS m6 lo (bv_unsigned sp)).
          { apply (stk_merge psegsAUS m6 lo q); [exact stack6| |unfold q; lia].
            pose proof (stk_of_rw_cells psegsAUS m6 _ _ frame6) as inside.
            replace (bv_unsigned sp) with (bv_unsigned sp + -80 + 80) by lia. exact inside. }
          assert (stores : munch [(p+128,p+136);(p+120,p+124)] m5 m6).
          { intros x (first & _). apply MU6. exact (conj first I). }
          assert (stack3 : stk psegsAUS m3 lo q).
          { destruct PRE3 as [(_ & _ & _ & _ & _ & sys3 & _) _].
            destruct (L1 _ _ _ _ _ _ sys3) as (_ & stack3 & _).
            change (stk psegsAUS m3 lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)))) in stack3. now rewrite USP in stack3. }
          pose proof (GzipErrorAllocPostAU.gecdo_fold_mallocA AI apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
            errno_addrA sys_fpA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS L1 L2 L3 W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO
            W_RT W_GLOB W_STKSH W_APRES A_TRANS A_MONO HPF C_APRES APRES_STK APRES_LIST APRES_SHIFT C_STKSH X_STKSH
            GZERROR_DEPTH_SA _ _ _ _ L RNG RNG1 m m2 m3 m4 m5 m6 st st1 d d1 LB LBL (fresh::LBL) FK ra _ _ _ sp tp fc fc lo B p
            (GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) ks Hpre0 HMDEPTH MU12 WM12 WFX PRE2 CHG3 MI3 stack3
            PRE3 CHG4 MI4 ST4 PRE4 CP5 stores WM6 IkS5 Hka Hkz ltac:(intros x [he|hm]; [left; exact he|right; left; exact hm]) MI6 stack6full) as post6.
          assert (changes : GzCallAU.gz_stk_chgA psegsAUS lo q m6 m8).
          { split; [exact (wmono_trans _ _ _ _ (proj1 chg7) (proj1 chg8))|].
            intros x off. rewrite ((proj2 chg8) x off). exact ((proj2 chg7) x off). }
          assert (carry : forall x cs, x + Z.of_nat (cells_size cs) <= lo -> rw_cells psegsAUS m6 x cs -> rw_cells psegsAUS m8 x cs).
          { intros x cs bound entry. eapply rw_cells_transport; [exact entry|exact (GzErrorCaseDPathSAU.gecdo_chg_munchA _ _ _ _ changes)|exact (proj1 changes)|].
            cbn [disjoint_from]. exact (conj (or_introl bound) I). }
          assert (er6 : rw_cells psegsAUS m6 (p+120) [C4 (Z_to_bv 64 err)]).
          { eapply rw_cells_transport; [exact C120e|exact MU6|exact WM6|]. cbn [disjoint_from cells_size csize]. lia. }
          pose proof (carry (p+120) [C4 (Z_to_bv 64 err)] ltac:(cbn; lia) er6) as er8.
          pose proof (carry (p+128) [C8 (Z_to_bv 64 ar)] ltac:(cbn; lia) C128f) as msg8.
          pose proof (L3 L RNG1 _ _ m6 (GzCallAU.to_ablockS fresh) heap6 (live fresh (or_introl eq_refl))) as bounds_new.
          change (0 <= LibBlkMapA.ab3_addr fresh /\ 0 <= LibBlkMapA.ab3_size fresh /\ LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh <= ATOP) in bounds_new.
          assert (fresh6 : rw_cells psegsAUS m6 ar [CB (Z.to_nat (gz_msg_size g s)) junk]).
          { eapply rw_cells_transport; [exact dest|exact MU6|exact WM6|].
            pose proof (AMalloc_iface.AI_blocks_disjoint AI L RNG1 _ _ m5 (GzCallAU.to_ablockS ks) (GzCallAU.to_ablockS fresh) heap5
              (live ks IkS5) (live fresh (or_introl eq_refl))) as apart_fresh.
            assert (diff : GzCallAU.to_ablockS ks <> GzCallAU.to_ablockS fresh).
            { intros eqblock. apply (GzipMessageAllocationAU.fresh_id AI L RNG1 _ LB LBL FK m5 fresh ks heap5 INS).
              destruct ks as [[id1 a1'] n1], fresh as [[id2 a2'] n2]. inversion eqblock. reflexivity. }
            specialize (apart_fresh diff). change (LibBlkMapA.ab3_addr ks + LibBlkMapA.ab3_size ks <= LibBlkMapA.ab3_addr fresh \/
               LibBlkMapA.ab3_addr fresh + LibBlkMapA.ab3_size fresh <= LibBlkMapA.ab3_addr ks) in apart_fresh.
            cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia. }
          pose proof (carry ar [CB (Z.to_nat (gz_msg_size g s)) junk] ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; lia) fresh6) as dest8.
          pose proof (L3 L RNG1 _ _ m8 (GzCallAU.to_ablockS kp) heap8 (live kp (or_intror in_path))) as path_bounds.
          change (0 <= LibBlkMapA.ab3_addr kp /\ 0 <= LibBlkMapA.ab3_size kp /\ LibBlkMapA.ab3_addr kp + LibBlkMapA.ab3_size kp <= ATOP) in path_bounds.
          pose proof (carry pa [CB (length (gz_path g)+1) (GzStateP.zbytes (gz_path g ++ [0]))] ltac:(cbn; lia) path6) as path8.
          assert (sh_path8 : GzLeafStateAU.blk_shA m8 pa (Z.of_nat (length (gz_path g)) + 1)).
          { pose proof (proj2 (GzipDirectMemoryAU.block_shadow AI _ _ _ _ _ _ _ m5 m8 kp heap5 heap8 (live kp (or_intror in_path)))) as preserve.
            apply (GzLeafStateAU.blk_shA_agree m5 m8 pa _ plo path_shadow); intros; apply preserve; lia. }
          assert (sh_dest8 : GzLeafStateAU.blk_shA m8 ar (gz_msg_size g s)).
          { pose proof (proj2 (GzipDirectMemoryAU.block_shadow AI _ _ _ _ _ _ _ m5 m8 fresh heap5 heap8 (live fresh (or_introl eq_refl)))) as preserve.
            apply (GzLeafStateAU.blk_shA_agree m5 m8 ar _ blo dest_shadow); intros; apply preserve; lia. }
          assert (path_chars : Forall (fun c => 0 < c < 256) (gz_path g)).
          { apply GzErrorCaseDPathSAU.gecdo_path_bytesA.
            destruct Hrep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & ranges & _). exact ranges. }
          assert (argument_path : CalleeSnpSH6a.hstrA RNG1 m8 ar (gz_msg_size g s) lo (bv_unsigned sp) pa (gz_path g)).
          { apply (GzErrPathBr2AU.gz_heap_hstr_bodyA2 AI H_TAIL8 L RNG1 _ _ m8 (fst (fst kp)) (fst (fst fresh))
                   pa (LibBlkMapA.ab3_size kp) ar (LibBlkMapA.ab3_size fresh) _ _ _ _ heap8).
            - rewrite <- path_addr. exact (live kp (or_intror in_path)).
            - exact path_cap.
            - rewrite <- addr. exact (live fresh (or_introl eq_refl)).
            - exact (GzipMessageAllocationAU.fresh_id AI L RNG1 _ LB LBL FK m8 fresh kp heap8 in_path).
            - lia.
            - exact (GzErrorCaseDPathSAU.gecdo_cells_str_bytesA psegsAUS m8 pa (gz_path g) path8).
            - exact path_chars.
            - exact (proj1 sh_path8).
            - unfold GzCallAU.GZA_PAGE in page. lia. }
          assert (shadow8 : shz psegsAUS m8 a (Z.of_nat (length s) + 1)).
          { assert (same : forall x, a <= x < a + Z.of_nat (length s) + 1 -> m8 (wa (shadow_of x)) = m7 (wa (shadow_of x))).
            { intros x range. destruct (GzipReadLiteralAU.shadow_window p lo (bv_unsigned sp) x (proj2 (proj2 BLK4)) LOA ltac:(lia) ltac:(lia)) as (_ & _ & outside).
              apply (GzipReadLiteralAU.shadow_keep _ _ _ x MU8 outside). unfold shadow_of, SHB.
              rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
            apply (GzLeafStateAU.shz_agreeA psegsAUS m7 m8 a _ ltac:(lia) shadow7); intros; apply same; lia. }
          assert (argument_msg : CalleeSnp6a.astr_ok RNG1 m8 a s).
          { apply (GzErrMsgH3A.gem_astr_okA RNG1 (fun _ _ => True) m8 a s).
            - split; [|exact (conj chars I)].
              apply (GzipReadLiteralAU.readonly_bytes m m8); [|exact MI8|exact low| |exact read_msg].
              + destruct Hpre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & inv & _) _]. exact inv.
              + unfold GzStateP.zbytes. rewrite length_map, length_app. cbn. lia.
            - exact shadow8.
            - exact (conj low high).
            - eapply GzErrMsgRo2A.gem_ro_asan_winA; [exact (GLOBALS _ glob8)|exact low|lia|lia].
            - exact (proj2 (proj2 (proj2 fp7))). }
          apply ExecF.evtF_done. unfold ready_to_format.
          exists fresh, ar, pa, junk, m6, m8, t0f, t1f, t2f, a6f, a7f, t3f, t4f, t5f, t6f.
          split; [unfold gz_msg_size; rewrite zlen, total; reflexivity|].
          split; [reflexivity|]. split; [exact model|]. split; [exact addr|]. split; [exact size|].
          split; [exact positive|]. split; [cbn [cells_size csize] in phi; lia|].
          split; [exact post6|]. split; [exact changes|]. split; [exact BK5|]. split; [exact LK5|].
          split; [exact heap8|]. split; [exact MI8|]. split; [exact full_stack8|]. split; [exact glob8|].
          split; [exact er8|]. split; [exact msg8|]. split; [exact dest8|]. split; [exact sh_dest8|].
          exact (conj argument_path argument_msg).
  Qed.

  Theorem reaches_formatter : granted_execution.
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
       F fc L RNG m st d LB LBL FK p g err s lo B Em NEM Ha0 Hp Ha1 Herr Hmsg HPO Hrep Hheap Hloc Hpre AB.
    eapply after_allocation; try eassumption.
    eapply GzipMessageAllocationAU.through_call with (AI := AI) (gz_defrep := gz_defrep) (gz_infrep := gz_infrep)
        (str_out := str_out) (aclientS := aclientS) (LOCPS := LOCPS) (s := s) (g := g) (p := p) (err := err)
        (L := L) (LB := LB) (LBL := LBL) (FK := FK) (st := st) (d := d) (lo := lo) (B := B);
        first [eassumption|intros _; apply ROWS; destruct (proj2 Hpre) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & traces & _); exact traces].
  Qed.
End Granted.
