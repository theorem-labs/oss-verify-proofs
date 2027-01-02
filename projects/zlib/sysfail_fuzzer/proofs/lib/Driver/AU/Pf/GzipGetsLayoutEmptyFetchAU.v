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
  StrError GzErrorS GzRdSFuel GzReadFuel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP ZliftSKitP GzReadP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_loop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzReadSAU GzReadSAUW2 GzCallAU GzStateAU GzRepsCAU GzWriteSAU stage_siteSA_io_proof LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzRhinvCAU A_minvA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGetsContextAU DriverAstrRepAU DriverAstrGetsAU BufferContractAU GzipGetsRefillEntryAU
  GzipGetsNativeFetchAU GzipGetsFetchFrameAU GzipGetsLayoutFetchLoopAU GzipGetsFetchFiledAU GzipGetsReplayAU GzipGetcCallerAU GzipGetcIdleAU
  GzipReadBufferLoopFrameAU GzipGetsPublicEntryAU.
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
Lemma model d n g :
  GzipBufferedGets.accepted g -> 1<n -> Row.mGG43 resv n g d=lift (gzgets_siteP_loop.LM fuel n (Z.to_nat (n-1)) (n-1) [] g) d.
Proof.
  intros (read & again & skip & allowed) width. unfold Row.mGG43. rewrite !ZliftSKitP.zliftS_gs0.
  rewrite (GzipBufferedGets.enter StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) _ (GzRdSFuel.GZ_RD_SFUEL g) fuel n g read again skip ltac:(lia)
    ltac:(unfold ZIface.Z_OK,ZIface.Z_BUF_ERROR;intuition lia)).
  rewrite (proj2 (Z.eqb_neq (n-1) 0) ltac:(lia));reflexivity.
Qed.
Lemma finish D F FB R d m la lib g p n s9 :
  let top:=ac_s1 F in let sp:=wz top in let lb:=ac_lb F++la in let fk:=ac_fk (arm_ctxA F FB) in
  let tracked:=Frame.tracked D (ac_L F) lb fk (ac_lo F) (ac_ab F) p n sp thread R m d lib g in
  forall r sx Rx mx, Loop.finished (ac_lo F) p ra sp (wz (ac_gp F)) thread (wz (ac_sp F)) sp
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F)) tracked r sx Rx mx ->
  GzipGetsFetchFiledAU.native F FB R d m p n g D la lib r sx Rx mx.
Proof.
  cbv zeta.
    intros [[out last] dx] sx Rx mx (libx & frx & fcx & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 &
      final & data & eqn & ((fc0 & all) & bk & kept & _) & represented & info & buffer & valid & stack & formed).
    exists final,libx,fcx,s9,(wz SHB),data. split.
    + exact (conj (proj1 all) (conj formed (proj2 (proj2 all)))).
    + split;[exact kept|]. split;[exact represented|]. split;[exact info|]. split;[exact buffer|].
      unfold BufferContractAU.ret37,arm_regsSAU. replace (ret_pc ra) with ra in eqn by (apply bv_eq;reflexivity).
      exists ra,u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,frx. exact eqn.
Qed.

Theorem run D child F FB R d0 d s m c sv i e g p n fc ms :
  GzipFetchIndexedAU.specification resv child -> 0<child<=D-144 -> child mod 8=0 -> 4528<=D<=ARM_STACK_A-SAU_DS_FRAME ->
  DriverAstrGetsContextAU.ctx resv F FB sv -> GzipGetsPublicEntryAU.state_for DriverAstrRepAU.rep F FB R d s m c sv -> Row.room43 d0 0 d -> Row.hslot43 d c i e p ->
  h_kind e=K_GZ -> h_p e=Some (ZO_gz g) -> GzipBufferedGets.accepted g -> gz_have g=0 ->
  (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) -> GzReadSAUW2.rd_f2sA g d ->
  1<n<=32768 -> GzBoundS.gz_runU (d_steps d-1) g -> frm0 fc ->
  (exists mx,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) mx m) ->
  GzipGetsPublicEntryAU.callsite F FB p n fc m ms ->
  impl R (Row.mGG43 resv n g d) s (DriverAstrGetsAU.call_return F FB R d0 m sv i (h_n e) p n) ms.
Proof.
  intros fetch fits aligned depth ctx state room slot kind payload accepted empty fresh usable width bound form runtime site.
  apply BufferContractAU.implMDA_prefix37. eapply evtF_cut.
  - exact (GzipGetsRefillEntryAU.run resv D F FB R d0 d s m c sv i e g p n fc ms depth ctx state room slot payload accepted empty width form runtime site).
  - intros cut (la & lib & er & junk & s9 & m1 & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr &
      -> & opened & hand & pre1 & pin1 & hand1 & saved & size & topw & writes & wm & old & buf & buf1).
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
    { destruct pre1 as [machine (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & _ & tail)].
      exact (conj machine (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7 (conj h8 (conj enough tail)))))))))). }
    assert (first:post D sp thread L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf io n a) lo m s d m1 lib fc B R).
    { pose proof pre1 as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
      destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & _).
      eapply GzipReadBufferLoopFrameAU.caller;first [exact before|exact hand|eassumption|lia|idtac].
      eapply munch_weaken;[|exact writes]. intros a away;rewrite topw in away;cbn [outside] in *;intuition lia. }
    set (tracked:=Frame.tracked D L lb fk lo B p n sp thread R m d lib g).
    pose proof (Frame.start D L lb fk lo B p n sp thread R m s d lib g R m1 fc first) as initial.
    assert (bnd:GzBoundS.gz_bndU g).
    { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact bound].
      pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm). pose proof (vw_budget _ vm). pose proof (vw_step_max _ vm).
      pose proof (ArmKitPA.mf_stepsA _ _ _ effect);pose proof (proj1 gzip);unfold GzBoundS.GZ_STEPS_MAX;lia. }
    assert (lower:0<=gz_pos g) by (destruct bnd as [[_ low] _];rewrite empty in low;lia).
    assert (upper:gz_pos g+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
      by (destruct bnd as [_ sum];unfold GzBoundS.gz_sum in sum;rewrite skip,empty in sum;unfold GzBoundS.GZ_STEP;lia).
    assert (prefix:GzReadSAU.buf_bytesA io [] m1) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_io_proof.rw_cells_CB_prefixA m1 io 0 32769 old buf1).
    pose proof (GzReadSkipW.psiL_range g) as psi.
    pose proof (Loop.run resv D child L lb fk lo B p n ra sp (wz (ac_gp F)) thread
      (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) (wz n) (wz p) (wz (FB+208)) s9 (wz SHB) (wz (V_A F))
      junk fuel fetch (GzipFetchIndexedAU.driver F FB (proj1 ctx) (proj1 (proj2 (proj2 ctx)))) fits aligned (proj1 depth) (proj1 slot) (Nat.le_refl _)
      tracked (Frame.fetched D L lb fk lo B p n ra sp thread resv 15 R m s d lib g fc before ltac:(lia))
      (Frame.stored D L lb fk lo B p n ra sp thread resv 15 R m s d lib g fc before ltac:(lia))
      (Z.to_nat (n-1)) 15 R m1 s d lib g fc fr [] old (wz SHB) (wz p) (wz (FB+208)) t0 t1 t2
      (wz n) (wz (-5)) a3 a4 a5 a6 a7 t3 t4 t5 t6 ltac:(cbn [length];lia)
      ltac:(cbn [length];replace (n-0-1) with (n-1) by ring;lia) ltac:(lia) lower ltac:(cbn [length];lia)
      initial started pin1 hand1 ltac:(rewrite topw;exact saved) read empty skip fresh usable (Forall_nil _) prefix buf1) as loop.
    cbv zeta in loop.
    rewrite (model d n g accepted (proj1 width)).
    change (Z.of_nat (length (@nil Z))) with 0 in loop.
    rewrite Z.add_0_r,Z.sub_0_r,topw in loop.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact loop|].
    exact (finish D F FB R d m la lib g p n s9).
Qed.
End Public.
