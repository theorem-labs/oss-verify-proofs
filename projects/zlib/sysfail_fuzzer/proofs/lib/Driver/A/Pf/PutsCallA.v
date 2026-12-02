(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterDirectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzPutSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require NativeWriteSpecA PinnedSequenceA LocPin0SA LocPin0InstSA GzBufAsanKeepA GzPostFoldA GzFpKeepSA GzRclientLawsA GzAclientDownA GzKeepTransA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WriterClientA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require WriterDirectA PublicWriteModelA GzErrorCaseStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf GzWriteRunNoWf.
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzReadSA ZliftSKitA GzWriteDSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzRdOpsNrPfA GzAvailIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteLeafPfA GzWriteFPfA GzWriteIdleWalk2A GzWriteIdlePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzDpostSeqA ZliftDexitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePf2A GzWriteWPreWalkA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallA.gz_stk_chgA psegsAS).

#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PutsBindingA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA GzCallInstSA GzWDepthBindA GzStackDepthsSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.

Section Entry.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation gd := GzRepsCA.gz_defrepCA.
  #[local] Abbreviation gi := GzRepsCA.gz_infrepCA.
  #[local] Abbreviation gr := GzRhinvCA.gz_rhinvCA.
  #[local] Abbreviation state_blocks d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
  #[local] Abbreviation handle := (GzWriteSA.gz_ahandleA gd gi gr).
  #[local] Abbreviation depth := (GzPutSA.GZPUTS_DEPTH_A GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
    GzStackDepthsSA.FREE_STACK_SA GzWDepthBindA.TSWRITE_DEPTH_BA GzStackDepthsSA.GZERROR_STACK_SA
    GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA GzWDepthBindA.STRERR_DEPTH_BA GzStackDepthsSA.ERRNO_STACK_SA 4096).
  #[local] Abbreviation entry_pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (GzCallInstSA.gzc_AHEAPA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA (fun L=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L resv)).
  #[local] Abbreviation wpost := (@GzWriteSA.gz_w_postA rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
     GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA
     GzCallInstSA.gzc_sys_fpA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA).
  #[local] Abbreviation keep := (GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
        GzCallInstSA.gzc_sys_fpA (GzCallInstSA.gzc_aclientA AI)).
  Definition entry : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (buf : Z) (src : list Z) (lo B : Z),
      let len:=GzWrite_m.zlen src in bv_unsigned a0=p -> 0<p -> bv_unsigned a1=buf -> len<2^31 ->
      handle m d LBL p g ->
      0<buf -> Mem.bytes_at psegsAS m buf (GzStateP.zbytes (src++[0])) ->
      Forall (fun c=>0<c<256) src -> (exists k, In k LB /\ LibBlkMapA.ab3_addr k<=buf /\
        buf+len+1<=LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k) ->
      keep (GzCallA.gz_blocksA LB LBL FK) sp tp buf (len+1) -> (WriterDirectA.gwdA_hull GzCallInstSA.gzc_glob_shzA (GzCallInstSA.gzc_aclientA AI) buf len) -> TrampSysStmt2SA.buf_asanA m RNG buf len ->
      (forall x,buf<=x<buf+len+1 -> ~GzStateBlkA.gzfpA (state_blocks d LBL) p g x) ->
      gz_pos g+gz_skip g+gz_have g+len<=GZ_OFF_MAX ->
      (gz_size g=0 -> 2*gz_want g<=ABase.AREQMAX) ->
      GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
      entry_pre depth GzPutSA.GZPUTS_TICKS_A AL RNG m st d LB LBL FK ra sp tp fc lo B ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (GzPutSA.gzputs_zA resv g buf src d) st
        (wpost depth handle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzputs) fc None m (seg_rom psegsAS)).
  Theorem call (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv) : entry.
  Proof.
    intros until B. intros len pointer positive source length handle0 nonzero data chars allocated kept hull asan separate position capacity pin pre.
    destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [mode|mode].
    2:{ eapply (PutsBindingA.wrong_mode resv ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m AL RNG st d LB LBL FK p buf g src lo B);eassumption. }
    destruct (Z.eq_dec (gz_again g) 0) as [again|again].
    1:destruct (Z.eq_dec (gz_err g) ZIface.Z_OK) as [err|err].
    2:{ eapply (PutsBindingA.sticky resv ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m AL RNG st d LB LBL FK p buf g src lo B);eassumption. }
    all:eapply (PutsBindingA.positive resv comp init ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m AL RNG st d LB LBL FK p g buf src lo B);first [eassumption|left;exact err|right;exact again].
  Qed.
End Entry.
