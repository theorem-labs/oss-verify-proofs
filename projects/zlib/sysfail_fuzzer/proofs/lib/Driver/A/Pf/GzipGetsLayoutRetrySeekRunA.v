(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchIndexedA GzipFetchLayoutA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame GzHandleSA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_walk GzipGetsOneInputsA GzipGetsPublicEntryA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzOpenSA GzCallInstSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryEntryA GzipGetsRetryCallA GzipGetsNativeFetchA
  GzipGetcIdleA GzipGetcCallerA SA_A43_proof.
Import ListNotations.
Local Open Scope Z_scope.

Module Op := SA_A43_proof.
Module I := GzipGetsOneInputsA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ret := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation back := (wz (AddrAS.f_gzgets+264)).
Local Notation thread := (wz RATP_A).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryTraceA GzipGetsSkipTraceA GzipFetchCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA.
Module Saved := GzipFetchCallerFrameA.
Module Trace := GzipGetsSkipTraceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryActionA GzipGetsRetryFrameA GzipGetsFetchFrameA GzipUngetcCallA GzipReadCallFrameA.
Module Action := GzipGetsRetryActionA.
Module Frame := GzipGetsFetchFrameA.
Module Entry := GzipGetsRetryEntryA.
Module Call := GzipGetsRetryCallA.
Module Fetch := GzipGetsNativeFetchA.
Module C := GzCallInstSA.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation pre := GzipGetcCallerA.pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetryPreparedA GzipGetsRetryNextA GzipGetsLayoutLineResumeA GzipGetsSeekFrameA GzipGetsSeekEntryA GzipReadBufferLoopFrameA.
Module Prepared := GzipGetsRetryPreparedA.
Module Line := GzipGetsLayoutLineResumeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsSeekWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadSzPf GzBoundS GzRdSFuel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzReadSAW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsRetrySeekEntryA GzipGetsLayoutSkipRunA GzipGetsSkipReturnA GzipGetsLayoutSkipInvokeA GzipGetcInvokeA.
Module Head := GzipGetsRetrySeekEntryA.
Module Skip := GzipGetsLayoutSkipRunA.
Module Return := GzipGetsSkipReturnA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Definition physical (F:actxA) (FB p n code:Z) (h:gzst) (s9 s10:word) (last:machine_state) :=
  GzipGetsLayoutSkipInvokeA.pc_result p (ac_s1 F) (wz(ac_gp F)) code h last.
Definition result {rc:runConstT} resv D T F FB R d s m c p g n fc dx h (r:(Z*gzst)*_) sy Ry last :=
  let '((code,v),dy):=r in
  Trace.result dx h dy v /\ GzReadM.gz_rhinv v /\ GzReadSAW2.rd_f2sA v dy /\
  Line.with_frame resv D 1 T F FB R d s m c p g n fc v dy sy Ry last (physical F FB p n code v).

Theorem run {rc:runConstT} resv D child T F FB R d s m c p g n fc h dx sx Rx ms :
  GzipFetchIndexedA.specification resv child -> GzipFetchLayoutA.required (ac_L F) (ac_fk (arm_ctxA F FB)) -> 0<child<=D-176 -> child mod 8=0 -> GzStackDepthsSA.GZERROR_STACK_SA<=child ->
  4528<=D -> 0<=T<=15 -> 0<p<2^64 -> gz_mode h=GZ_READ -> 0<gz_skip h -> 1<=n<=32768 ->
  GzipGetcInvokeA.conditions h -> 0<gz_want h -> GzReadSAW2.rd_f2sA h dx -> GzBoundS.gz_bndU h -> d_alloc_n dx+31<2^31 ->
  Line.with_frame resv D 1 15 F FB R d s m c p g n fc h dx sx Rx ms (Head.site F FB p n) ->
  impl Rx (lift resv (gzgets_siteP_prefix.skl fuel (sf h) h) dx) sx (result resv D T F FB R d s m c p g n fc dx h) ms.
Proof.
  intros fetch layout fits aligned diagnostic depth time pointer mode pending width conditions want files bounded budget
    (la & lib & libx & old & junk & s9 & s10 & opened & orig & original & sofar & current & pinned & hand & saved & data & topw & link & t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & location).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (lb:=ac_lb F++la) in *.
  set (fk:=ac_fk (arm_ctxA F FB)) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
  set (mx:=ms_mem ms) in *. set (fx:=ms_fcsr ms) in *.
  pose proof current as [_ (_ & _ & _ & _ & _ & _ & _ & nonnegative & _ & _ & [prior unique] & _)].
  set (slots:=GzipGetsSeekEntryA.outer F FB p n junk s9 s10).
  set (where_at:=GzipGetsLayoutSkipInvokeA.pc_result p top (wz(ac_gp F))).
  set (Q:=Return.returned resv D sp thread L Rx lb libx fk ret lo B p n h dx mx slots old where_at).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (Trace.observe resv fuel (sf h) Rx mx dx libx p h sx ms Q);try solve [eassumption|exact (proj2 conditions)|lia].
    rewrite location. exact (Skip.run resv D child F FB dx sx Rx la libx p h n mx fx old junk s9 s10
      link t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fetch layout fits aligned diagnostic mode pending width conditions files bounded ltac:(lia) topw current pinned hand saved data).
  - intros [[code v] dy] sy Ry last [tr (liby & post & listed & represented & rh & filey & stack & array & next & pc)].
    assert (timey:d_alloc_n dy+T<2^31) by (pose proof tr as (_ & _ & _ & _ & _ & _ & _ & count);lia).
    destruct (next T timey) as [after pin1].
    pose proof (Return.append resv D 1 15 L lb fk lo B p n ret sp thread R m s d lib g fc Rx mx sx dx libx h fx
      Ry (ms_mem last) sy dy liby v (ms_fcsr last) ltac:(lia) ltac:(lia) original sofar current hand post listed represented tr) as tracked.
    pose proof (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 represented))) as (_ & block & _).
    pose proof (Return.saved_after resv D T L Rx Ry mx dx lb libx fk ret sp thread lo B p h sy dy (ms_mem last) liby (ms_fcsr last) v slots
      post after represented block ltac:(now rewrite topw) stack) as fresh. rewrite topw in fresh.
    split;[exact tr|]. split;[exact rh|]. split;[exact filey|].
    exists la,lib,liby,old,junk,s9,s10.
    exact (conj opened (conj orig (conj original (conj tracked (conj after (conj pin1 (conj represented
      (conj fresh (conj array (conj topw pc)))))))))).
Qed.
