(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzErrorS StrError ZHooksS GzWriteRun GzCompRunPf SysState DslZlibS GzRunFacts GzRunS GzBoundS DeflMuFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CharContinuation GzipReplayIds.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroLiftF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model G_zero_skip.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU GzWriteSAU GzRepsCAU AsanW.AciLocaleSAU
  TrampSysStmt2SAU GzLiftSeqA ZliftDexitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU WriterBindingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation whandle:=(GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition depth:=GzWriteSAU.GZZERO_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
  GzStackDepthsSA.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA.
Section Calls.
Context {rc:runConstT}.
Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation ret:=(wz (addr! (AddrAUS.f_gzputc+0x198))).
Local Notation loc:=AciLocaleSAU.LOCP_SAU.
Local Notation post:=(@GzWriteSAU.gz_w_postAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
  GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA depth whandle).
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma redirect resv D T T' L R m st d LB bs FK ra ra' sp tp fc lo B:
  write_prekit44 AI resv D T L R m st d LB bs FK ra sp tp fc lo B ->
  T'<=T -> bv_unsigned ra' mod 2=0 ->
  write_prekit44 AI resv D T' L R m st d LB bs FK ra' sp tp fc lo B.
Proof.
  intros [P (TP & SP & OLD & F & B47 & LOC & S & N & TICKS & C & I & W & A & R0)] LE EVEN.
  split;[exact P|]. split;[exact TP|]. split;[exact SP|]. split;[exact EVEN|]. split;[exact F|]. split;[exact B47|].
  split;[exact LOC|]. split;[exact S|]. split;[exact N|]. split;[lia|]. exact (conj C (conj I (conj W (conj A R0)))).
Qed.
Lemma pending resv (zero:WriterBindingAU.zero resv) R F fc m st d L LB bs FK lo B p g ab c Q
  sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :
  bv_unsigned (wz p)=p -> 0<gz_skip g -> whandle m d bs p g ->
  gz_pos g+gz_skip g+gz_have g<=GzBoundS.GZ_OFF_MAX ->
  (gz_size g=0 -> 2*gz_want g<=ABase.AREQMAX) ->
  GzipRuntimePinAU.pin psegsAUS loc m tp ->
  write_prekit44 AI resv depth GzWriteSAU.GZZERO_TICKS_AU L R m st d LB bs FK ret sp tp fc lo B ->
  (forall r g' d' st' R' ms',post ret sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d
      ((r,g'),d') st' R' ms' ->
    (r=0 \/ r= -1) -> (r<> -1 -> gz_skip g'=0) ->
    (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum g'<=GzBoundS.gz_sum g) ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d ->
    DState.d_alloc_n d<=DState.d_alloc_n d'<=DState.d_alloc_n d+8 ->
    gz_self g'=gz_self g -> GzZeroLiftF.gz_oldkeepF d d' ->
    (forall id,In id (gz_blks g') -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id) ->
    impl R' (lift resv (CharContinuation.after_seek ab c (r,g')) d') st' Q ms') ->
  impl R (lift resv (G_putc_model.putc_cont ab c g) d) st Q
    (MS (mkR ret sp gp tp t0 t1 t2 s0 s1 (wz p) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gz_zero) fc None m (seg_rom psegsAUS)).
Proof.
  intros P SK H SUM SZ PIN PRE K.
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 H))))) as W.
  pose proof (CharContinuation.seek_run g W) as RUN.
  pose proof PRE as [(_ & _ & ND & _ & _ & SY & _) (_ & _ & _ & _ & _ & _ & _ & NONNEG & TICKS & _)].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SY) as (CELLS & _).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ CELLS) as WF.
  destruct (GzCompRunPf.gz_zero_run_fine_pb g W SK (ZHooksS.gs0 d) WF)
    as (rg & gh & es & TRACE & LOG & _ & _ & EV & TICK & COUNT & _ & _ & _ & (_ & PERM & SELF & _) & _ & POS & _).
  pose proof (G_zero_skip.gz_zero_skip0_at DeflMuFuel.dloop_fuel g (ZHooksS.gs0 d) rg gh W SK WF TRACE) as [RESULT CLEARED].
  pose proof (zero ret sp gp tp t0 t1 t2 s0 s1 (wz p) (wz 0) a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK p g lo B P H SK SUM SZ PIN PRE) as CALL.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk=>GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) d rg gh st _ _ TRACE CALL) as RETURNS.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_tblA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk=>GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) d rg gh st _ _ TRACE RETURNS) as TABLE.
  assert (NT:Z.of_nat (GzRunS.gz_ntick es)<=8) by (destruct (gz_size (snd rg)=?0);lia).
  assert (T:ZHooksS.gs_tick gh=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
  { rewrite TICK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs0 ZHooksS.gs_tick].
    all: change GzWriteSAU.GZZERO_TICKS_AU with 16 in TICKS;lia. }
  lazymatch goal with |- impl _ _ _ _ ?ms => change (impl R (lift resv (fun hk=>ZIface.sbind (CharContinuation.seek g hk)
    (fun rg=>CharContinuation.after_seek ab c rg hk)) d) st Q ms) end.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD
    R _ _ ZHooksD.G0 (CharContinuation.seek g) (CharContinuation.after_seek ab c) d 8 8 8 8 (gz_blks g) _
    (fun rg=>gz_blks (snd rg)) (fun _ _ _=>True)).
  - exact RUN.
  - intros x kept [W' _]. now apply CharContinuation.after_seek_run.
  - apply CharContinuation.after_seek_logs.
  - unfold CharContinuation.seek. rewrite (proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)). exact TABLE.
  - intros [r gr] d' st' R' ms' [(POST & E & DS & DC & DA) TB].
    cbn [fst snd] in E,DS,DC,DA,TB. subst rg. cbn [fst snd] in RESULT,CLEARED,POS.
    cbn [ZHooksS.gs0 ZHooksS.gs_log] in LOG. rewrite app_nil_r in LOG.
    pose proof (GzipReplayIds.history d d' _ es g gr NONNEG ltac:(change GzWriteSAU.GZZERO_TICKS_AU with 16 in TICKS;lia) ND LOG TB EV PERM) as HIST.
    eapply K;[exact POST|exact RESULT|exact CLEARED|exact POS|exact DS|exact DC|lia|exact SELF|exact (proj1 HIST)|exact (proj2 HIST)].
Qed.
End Calls.
