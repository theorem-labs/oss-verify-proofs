(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState AddrEval InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzErrorS StrError ZHooksS GzWriteRun GzCompRunPf SysState DslZlibS GzRunFacts GzRunS GzBoundS GzStateBlkA LibBlkMapA GzPutcAddr GzipInputOrigin GzWriteRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CharContinuation GzipReplayIds.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroLiftF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require G_putc_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU GzWriteSAU GzRepsCAU AsanW.AciLocaleSAU
  TrampSysStmt2SAU GzLiftSeqA ZliftDexitA ZliftTblA ZliftSKitA TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU WriterBindingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz z:=(Z_to_bv 64 z).
Local Notation whandle:=(GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Definition depth:=GzWriteSAU.GZWRITE_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA
  GzStackDepthsSA.MEMSET_STACK_SA GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA.
Section Calls.
Context {rc:runConstT}.
Local Notation AI:=(@AInstanceFSAU.AI_SA rc).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation ret:=(wz (addr! (AddrAUS.f_gzputc+0x32c))).
Local Notation loc:=AciLocaleSAU.LOCP_SAU.
Local Notation post:=(@GzWriteSAU.gz_w_postAU rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
  GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA depth whandle).
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Local Notation wr g a c hk:=(GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a [c mod 256] 1).
Local Notation kept:=(GzCallAU.gz_str_keptA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  (GzCallInstSAU.gzc_aclientA AI)).
Lemma no_seek resv R st d ms Q g a c :
  gz_skip g=0 ->
  impl R (lift resv (CharContinuation.after_seek a c (0,g)) d) st Q ms ->
  impl R (lift resv (G_putc_model.putc_cont a c g) d) st Q ms.
Proof. intros E K. unfold G_putc_model.putc_cont. rewrite E,Z.eqb_refl. exact K. Qed.

Lemma inline resv R st d ms Q g a c :
  gz_skip g=0 -> 1<gz_size g -> gz_u32 (gz_size g) -> 0<=G_putc_model.putc_have g<gz_size g ->
  evtF psegsAUS R (Q ((c mod 256,G_putc_model.putc_g' g c),d) st R) ms ->
  impl R (lift resv (CharContinuation.after_seek a c (0,g)) d) st Q ms.
Proof.
  intros SK READY U [LO HI] K.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (CharContinuation.after_seek a c (0,g)) (c mod 256,G_putc_model.putc_g' g c) d st);[|exact K].
  pose proof (G_putc_model.putc_cont_eq a c g (ZHooksS.gs0 d) SK READY U LO HI) as X.
  unfold G_putc_model.putc_cont in X. rewrite SK,Z.eqb_refl in X. exact X.
Qed.

Lemma failed resv R st d ms Q g a c :
  evtF psegsAUS R (Q ((-1,g),d) st R) ms ->
  impl R (lift resv (CharContinuation.after_seek a c (-1,g)) d) st Q ms.
Proof.
  intro K. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (CharContinuation.after_seek a c (-1,g)) (-1,g) d st);[reflexivity|exact K].
Qed.

Lemma fallback resv (writer:WriterBindingAU.write resv) R F fc m st d L LB bs FK lo B p g buf ab c Q
  sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 :
  bv_unsigned (wz p)=p -> bv_unsigned (wz buf)=buf -> AddrAUS.img_hi<=buf -> 0<buf -> whandle m d bs p g ->
  gz_pos g+gz_skip g+gz_have g+1<=GzBoundS.GZ_OFF_MAX ->
  bytes_at psegsAUS m buf (GzStateP.zbytes [c mod 256]) ->
  kept (GzCallAU.gz_blocksA LB bs FK) sp tp buf 1 ->
  TrampSysStmt2SAU.buf_asanA m R buf 1 ->
  (forall x,buf<=x<buf+1 -> ~GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) bs) p g x) ->
  (gz_size g=0 -> 2*gz_want g<=ABase.AREQMAX) -> GzipRuntimePinAU.pin psegsAUS loc m tp ->
  write_prekit44 AI resv depth GzWriteSAU.GZWRITE_TICKS_AU L R m st d LB bs FK ret sp tp fc lo B ->
  (forall r g' d' st' R' ms',post ret sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d
      ((r,g'),d') st' R' ms' ->
    (r=0 \/ r=1) -> DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d ->
    DState.d_alloc_n d<=DState.d_alloc_n d'<=DState.d_alloc_n d+8 ->
    gz_self g'=gz_self g -> GzZeroLiftF.gz_oldkeepF d d' ->
    (forall id,In id (gz_blks g') -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id) ->
    evtF psegsAUS R' (Q ((if r=?1 then c mod 256 else -1,g'),d') st' R') ms') ->
  impl R (lift resv (CharContinuation.after_seek ab c (0,g)) d) st Q
    (MS (mkR ret sp gp tp t0 t1 t2 s0 s1 (wz p) (wz buf) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gz_write) fc None m (seg_rom psegsAUS)).
Proof.
  intros P BUF HIGH POS H SUM BYTES KEEP ASAN OFF SZ PIN PRE K.
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 H))))) as W.
  assert (LIST:GzWrite_m.byte_list [c mod 256]) by (constructor;[apply Z.mod_pos_bound;lia|constructor]).
  pose proof (writer ret sp gp tp t0 t1 t2 s0 s1 (wz p) (wz buf) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m L R st d LB bs FK p g buf 1 [c mod 256] lo B (GzipInputOrigin.one_byte _ _ _) P BUF eq_refl
    ltac:(lia) (fun _=>POS) H SUM BYTES ltac:(change (1<=1);lia) LIST KEEP ltac:(lia) ASAN OFF SZ PIN PRE) as CALL.
  pose proof (GzWriteRunNoWf.gz_write_runL_nowf g buf [c mod 256] 1 W ltac:(lia) ltac:(change (1<=1);lia) LIST) as RUN.
  destruct (RUN (ZHooksS.gs0 d)) as (rg & gh & es & TRACE & LOG & _ & _ & EV & TICK & NT & _ & _ & (_ & PERM & SELF & _) & RG).
  pose proof W as [(MODE & MIN & _ & _ & _ & _ & _ & _ & _ & READY) _].
  pose proof (GzPutcAddr.write1_addr (ZHooksS.hooksS ZHooksD.G0) _ StrError.strerror_m
    (fun g0 e msg s g' s' X=>GzPutcAddr.err_sw _ _ g0 e msg s g' s' X) g buf ab [c mod 256] (ZHooksS.gs0 d) (rg,gh)
    ltac:(lia) ltac:(intro E;pose proof (proj1 (READY E));lia) TRACE) as SAME.
  pose proof PRE as [(_ & _ & ND & _) (_ & _ & _ & _ & _ & _ & _ & NONNEG & BUD & _)].
  assert (T:ZHooksS.gs_tick gh=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
  { rewrite TICK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs0 ZHooksS.gs_tick].
    all: change GzWriteSAU.GZWRITE_TICKS_AU with 24 in BUD;lia. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk=>wr g buf c hk) (fun hk=>wr g ab c hk) d st _ _ ltac:(cbv beta;rewrite TRACE;exact (eq_sym SAME)) CALL) as AT.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftDexitA.zliftS_dexitA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk=>wr g ab c hk) d rg gh st _ _ SAME AT) as OUT.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_tblA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0
    (fun hk=>wr g ab c hk) d rg gh st _ _ SAME OUT) as TABLE.
  unfold CharContinuation.after_seek. change (0=? -1) with false. cbv iota.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seq_nowfA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0
    (fun hk=>wr g ab c hk) (fun x _=>CharContinuation.reported c x) d 8 8 0 0 (gz_blks g) _
    (fun x=>gz_blks (snd x)) (fun _ _ _=>True)).
  - exact (GzWriteRunNoWf.gz_write_runL_nowf g ab [c mod 256] 1 W ltac:(lia) ltac:(change (1<=1);lia) LIST).
  - intros [r gr] kept _. apply GzRunNoWf.gz_runL_ret_nowf;auto;lia.
  - intros [r gr]. apply GzRunFacts.gz_lfr_ret.
  - exact TABLE.
  - intros [r gr] d' st' R' ms' [(POST & E & DS & DC & DA) TB]. cbn [fst snd] in E,DS,DC,DA,TB. subst rg. cbn [fst snd] in RG.
    cbn [ZHooksS.gs0 ZHooksS.gs_log] in LOG. rewrite app_nil_r in LOG.
    pose proof (GzipReplayIds.history d d' _ es g gr NONNEG ltac:(change GzWriteSAU.GZWRITE_TICKS_AU with 24 in BUD;lia) ND LOG TB EV PERM) as HIST.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R' _ ZHooksD.G0
      (fun _=>CharContinuation.reported c (r,gr)) (if r=?1 then c mod 256 else -1,gr) d' st');[reflexivity|].
    eapply K;[exact POST|lia|exact DS|exact DC|lia|exact SELF|exact (proj1 HIST)|exact (proj2 HIST)].
Qed.
End Calls.
