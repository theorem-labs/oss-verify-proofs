(* SPDX-License-Identifier: MIT *)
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
Definition ready {rc:runConstT} resv D T F FB R d s m c p g n fc h dx sx Rx last :=
  let top:=ac_s1 F in let sp:=wz top in let L:=ac_L F in let fk:=ac_fk (arm_ctxA F FB) in
  let lo:=ac_lo F in let B:=ac_ab F in let mf:=ms_mem last in let fcx:=ms_fcsr last in
  exists la lib libx junk scratch s9 s10 old,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) /\ handle m d lib p g /\
    pre resv D 1 L R m s d (ac_lb F++la) lib fk ret sp thread fc lo B /\
    Frame.tracked D L (ac_lb F++la) fk lo B p n sp thread R m d lib g Rx mf sx dx libx h /\
    pre resv D T L Rx mf sx dx (ac_lb F++la) libx fk ret sp thread fcx lo B /\
    GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA mf thread /\ handle mf dx libx p h /\
    Saved.saved Saved.gzgets p mf Rx top lo (Entry.outer F FB p n junk scratch s9 s10) /\
    rw_cells psegsAS mf io [CB 32769 old] /\ bv_unsigned sp=top /\
    rw_cells psegsAS mf (p+112) [C8(wz(gz_skip h))] /\
    h=gz_error_m g 0 None None /\ zt_sys(d_t dx)=zt_sys(d_t d) /\ zt_errno(d_t dx)=zt_errno(d_t d) /\
    exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr, last=MS (mkR back (wz (top-176)) (wz (ac_gp F)) thread t0 t1 t2 (wz SHB) (wz (p+120)) a0 a1 a2 a3 a4 a5 a6 a7
      (wz p) (wz (shadow_of p+15)) (wz (V_A F)) (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) t3 t4 t5 t6) fr back fcx None mf (seg_rom psegsAS).

Theorem run {rc:runConstT} resv D T F FB R d0 d s m c sv p g n fc h dx sx Rx last :
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> 0<=T<=15 -> 1<=n<=32768 -> Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv ->
  Op.room43 d0 0 d -> (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  Trace.result d g dx h -> Action.returned resv D F FB R d s m c p g n fc (h,dx) sx Rx last ->
  ready resv D T F FB R d s m c p g n fc h dx sx Rx last.
Proof.
  intros depth charge width (ok & ds & fb & slen & reserved) (foot & _) (arm & prior & effect & dinv) runtime trace
    (la & lib & er & junk & scratch & s9 & s10 & start & fr0 & libx & fx & old & opened & original & edits & wm & model & raw &
      post & parent & pin & hand & cells & old_data & (_ & _ & data) & schedule & config & count & sys & err &
      initial & initial_hand & saved & topw & listed & fcsr).
  assert (er=wz (zt_errno(d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in opened;
    repeat lazymatch type of opened with | ?A /\ _ => first [exact (proj1 opened)|apply proj2 in opened] end). subst er. subst fx.
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (L:=ac_L F) in *. set (lb:=ac_lb F++la) in *.
  set (fk:=ac_fk (arm_ctxA F FB)) in *. set (lo:=ac_lo F) in *. set (B:=ac_ab F) in *.
  set (mf:=ms_mem last) in *. set (fcx:=ms_fcsr last) in *.
  pose proof initial as [_ (_ & _ & _ & form & _ & _ & _ & _ & budget & _)].
  pose proof (proj1 (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc D 1 ok ds foot opened dinv ltac:(lia)
    budget form eq_refl reserved runtime)) as before. fold L lo B top sp lb fk in before.
  pose proof arm as ((_ & cap & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect).
  assert (budgetx:d_alloc_n dx+T<2^31) by (unfold ARM_TICKS_MAX in cap;lia).
  pose proof (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand))) as (_ & block & _).
  pose proof hand as [((pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao &
     pad1 & pad2 & zr1 & zr2 & _ & fields & _) & _) _].
  assert (skip:rw_cells psegsAS mf (p+112) [C8 (wz (gz_skip h))]) by
    exact (GzipUngetcCallA.field mf p _ 112%nat _ fields eq_refl).
  pose proof (GzipGetsRetryFrameA.restore resv D T R m s d lb lib fk L ret sp thread fc lo B p n g start Rx mf sx dx libx h fcx
    (Entry.outer F FB p n junk scratch s9 s10) ltac:(lia) ltac:(lia) before initial original initial_hand
    ltac:(now rewrite topw) wm post listed trace hand parent budgetx block ltac:(now rewrite topw) ltac:(now rewrite topw)) as (keeps & next & words).
  rewrite topw in words. exists la,lib,libx,junk,scratch,s9,s10,old.
  refine (conj opened (conj original (conj before (conj keeps (conj next (conj pin (conj hand
    (conj words (conj data (conj topw (conj skip (conj model (conj sys (conj err _)))))))))))))).
  destruct raw as (fr & fcx' & _ & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
    t3 & t4 & t5 & t6 & mem' & lib' & eqn & _).
  exists t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. replace (ret_pc back) with back in eqn by (apply bv_eq;reflexivity).
  unfold mf,fcx;rewrite eqn;reflexivity.
Qed.
