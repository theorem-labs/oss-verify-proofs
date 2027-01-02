(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk ZBridge Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets GzBoundS GzBoundS_proof GzReadM GzGetsM
  StrError GzErrorS GzRdSFuel GzReadFuel ZHooksS GzipGetsRefillModel GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP ZliftSKitP GzReadP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_loop gzgets_siteP_model gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzReadSAU GzReadSAUW2 GzCallAU GzStateAU GzRepsCAU GzWriteSAU stage_siteSA_io_proof LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzRhinvCAU A_minvA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU DriverAstrGetsAU BufferContractAU GzipGetsRefillEntryAU
  GzipGetsNativeFetchAU GzipGetsFetchFrameAU GzipGetsLayoutFetchLoopAU GzipGetsFetchFiledAU GzipGetsReplayAU GzipGetcCallerAU GzipGetcIdleAU
  GzipReadBufferLoopFrameAU GzipGetsPublicEntryAU GzipGetsBufferedRefillEntryAU GzipGetsLayoutEmptyFetchAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
Import ListNotations. Local Open Scope Z_scope.
Module Frame := GzipGetsFetchFrameAU.
Module Loop := GzipGetsLayoutFetchLoopAU.
Module Row := SA_A43_proof.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation ra := (wz DriverAstrGetsContextAU.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation chunk := GzipBufferedGets.chunk.
Lemma model d n g : GzipBufferedGets.accepted g -> GzReadM.gz_rhinv g -> 0<gz_have g<n-1 ->
  GzGetsM.eol_index (chunk g (n-1)) 0=None ->
  Row.mGG43 resv n g d=lift (gzgets_siteP_loop.LM fuel n (Z.to_nat (n-2)) (n-gz_have g-1)
    (chunk g (n-1)) (GzGetsM.gz_x_consume (gz_have g) g)) d.
Proof.
  intros accepted rh short miss.
  rewrite (GzipGetsLayoutEmptyFetchAU.model resv d n g accepted ltac:(lia)),!ZliftSKitP.zliftS_gs0.
  replace (Z.to_nat (n-1)) with (S (Z.to_nat (n-2))) by lia.
  rewrite gzgets_siteP_loop.LM_have by lia.
  pose proof (GzipGetsRefillModel.positive fuel n (Z.to_nat (n-2)) (n-1) [] g g 0
    (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) rh (proj1 short) ltac:(lia)) as step.
  change (gzgets_siteP_loop.kround fuel n (Z.to_nat (n-2)) (n-1) [] g (0,g)) with
    (gzgets_siteP_model.gm_kround fuel n (Z.to_nat (n-2)) (n-1) [] g (0,g)). rewrite step.
  unfold GzipGetsFileLoop.stopped;rewrite miss,(proj2 (Z.leb_gt (n-1) (gz_have g)) ltac:(lia));cbn [app].
  replace (n-1-gz_have g) with (n-gz_have g-1) by ring;reflexivity.
Qed.
Theorem run D child F FB R d0 d s m c sv i e g p n fc ms :
  GzipFetchIndexedAU.specification resv child -> 0<child<=D-144 -> child mod 8=0 -> 4528<=D<=ARM_STACK_A-SAU_DS_FRAME ->
  DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv -> Row.room43 d0 0 d -> Row.hslot43 d c i e p ->
  h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> GzipBufferedGets.accepted g -> 0<gz_have g<n-1 -> GzGetsM.eol_index (GzipBufferedGets.chunk g (n-1)) 0=None ->
  (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) -> GzReadSAUW2.rd_f2sA g d ->
  1<n<=32768 -> GzBoundS.gz_runU (d_steps d-1) g -> frm0 fc ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) mx m) ->
  GzipGetsPublicEntryAU.callsite F FB p n fc m ms ->
  impl R (Row.mGG43 resv n g d) s (DriverAstrGetsAU.call_return F FB R d0 m sv i (h_n e) p n) ms.
Proof.
  intros fetch fits aligned depth ctx state room slot kind payload accepted short miss fresh usable width bound form runtime site.
  apply BufferContractAU.implMDA_prefix37. eapply evtF_cut.
  - exact (GzipGetsBufferedRefillEntryAU.run resv D F FB R d0 d s m c sv i e g p n fc ms depth ctx state room slot payload accepted short (proj2 width) miss form runtime site).
  - intros cut (la & lib & er & junk & s9 & old & cursor & m1 & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
      t3 & t4 & t5 & t6 & fr & -> & opened & hand & pre0 & buf0 & topw & hand1 & empty & klen & octets & position & prefix & buf1 & saved & pref & pin1 & first).
    set (bytes:=chunk g (n-1)) in *. set (h:=GzGetsM.gz_x_consume (gz_have g) g) in *.
    assert (err:er=wz (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in opened;tauto). subst er.
    pose proof ctx as (ok & ds & fb & slen & reserved). pose proof state as (foot & _) . pose proof room as (arm & gzip & effect & inv).
    pose proof accepted as (read & again & skip & guard).
    apply evtF_done. apply (GzipGetsFetchFiledAU.join F FB R d m p n g resv D d0 s c sv i e la lib);
      try solve [assumption|lia].
    pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect) as spent.
    assert (enough:d_alloc_n d+15<2^31) by (destruct arm as ((_ & limit & _) & _);unfold ARM_TICKS_MAX in limit;lia).
    set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (lb:=ac_lb F++la) in *. set (fk:=ac_fk (arm_ctxA F FB)) in *.
    set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *. set (L:=ac_L F) in *.
    pose proof (proj1 (GzipGetcCallerAU.ready resv F FB R d s m c la lib ra fc D 15 ok ds foot opened inv ltac:(lia)
      enough form eq_refl reserved runtime)) as before. fold lb fk sp lo B L in before.
    assert (started:pre resv D 15 L R m1 s d lb lib fk ra sp thread fc lo B).
    { destruct pref as [machine (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & _ & tail)].
      exact (conj machine (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7 (conj h8 (conj enough tail)))))))))). }
    set (tracked:=Frame.tracked D L lb fk lo B p n sp thread R m d lib g).
    assert (initial:tracked R m1 s d lib h).
    { unfold tracked,Frame.tracked. unfold h. rewrite gzgets_siteP_runW.gzs43_self_consume,gzgets_siteP_runW.gzs43_blks_consume.
      exact (Frame.start D L lb fk lo B p n sp thread R m s d lib g R m1 fc first). }
    pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read)) as rh.
    assert (bnd:GzBoundS.gz_bndU g).
    { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact bound].
      pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm). pose proof (vw_budget _ vm). pose proof (vw_step_max _ vm).
      pose proof (ArmKitPA.mf_stepsA _ _ _ effect);pose proof (proj1 gzip);unfold GzBoundS.GZ_STEPS_MAX;lia. }
    assert (lower:0<=gz_pos h) by (destruct bnd as [[_ low] _];lia).
    assert (upper:gz_pos h+(n-gz_have g-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
      by (destruct bnd as [_ sum];unfold GzBoundS.gz_sum,GzBoundS.GZ_STEP in *;lia).
    pose proof (GzReadSkipW.psiL_range h) as psi.
    pose proof (Loop.run resv D child L lb fk lo B p n ra sp (wz (ac_gp F)) thread
      (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
      junk fuel fetch (GzipFetchIndexedAU.driver F FB (proj1 ctx) (proj1 (proj2 (proj2 ctx)))) fits aligned (proj1 depth) (proj1 slot) (Nat.le_refl _)
      tracked (Frame.fetched D L lb fk lo B p n ra sp thread resv 15 R m s d lib g fc before ltac:(lia))
      (Frame.stored D L lb fk lo B p n ra sp thread resv 15 R m s d lib g fc before ltac:(lia))
      (Z.to_nat (n-2)) 15 R m1 s d lib h fc fr bytes (GzStateP.zbytes bytes++skipn (length bytes) old) (wz 0) (wz (gz_have g)) (wz cursor) t0 t1 t2
      a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ltac:(lia)
      ltac:(lia) ltac:(lia) lower ltac:(lia)
      initial started pin1 hand1 ltac:(rewrite topw;exact saved) read empty skip fresh usable octets prefix buf1) as loop.
    cbv zeta in loop. rewrite klen,topw in loop.
    rewrite (model d n g accepted rh short miss).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact loop|].
    exact (GzipGetsLayoutEmptyFetchAU.finish D F FB R d m la lib g p n s9).
Qed.
End Public.
