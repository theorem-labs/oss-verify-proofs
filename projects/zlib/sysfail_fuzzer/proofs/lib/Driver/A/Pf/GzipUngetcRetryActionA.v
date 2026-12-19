(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge Frame Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcOperation GzRdOpsM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmGzLeafRetSA ArmReadKitSA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzipGetcCallerA GzErrorCallA
  GzipUngetcDriverA SA_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module Site := GzipUngetcSiteA.
Module Walk := GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzBoundS GzipUngetcNoRoom GzipUngetcPosition.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzUngetcWalkA GzUngetcWalkLookA
  GzUngetcWalkChkA GzipUngetcReadyWalkA GzUngetcCutsA GzipUngetcBufferedSiteA GzipUngetcNegativeA GzipUngetcModeA GzipUngetcCallA GzipUngetcRoomModelA GzUngetcWalkSeekA GzUngetcWalkMainA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA.
Module Driver := GzipUngetcDriverA.
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSA F FB)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcClearDispatchA GzipGetcInvokeA.
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcContinuation GzUngetcRunS GzErrorRun GzReadM GzRdSFuel GzErrorS ZHooksS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzOpenSA GzLiftSeqA ZliftTblA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcServiceSiteA GzipUngetcDiagnosticFrameA GzipUngetcRoomFrameA GzipGetsRetryCallA GzipGetcIdleA.
Module Service := GzipUngetcServiceSiteA.
Module C := GzCallInstSA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation delta d lib p g := (GzOpenSA.gz_error_xA (table d lib) p g).
Local Notation depth := (192+GzStackDepthsSA.GZERROR_STACK_SA).
Local Notation cost := GzOpenS.GZERROR_TICKS.
Local Notation go := (Service.link Service.Retry).
Local Notation Qtop F := (wz (ac_s1 F)).
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation slot_saves F FB p ch low s8 s9 s10 s11 := (GzUngetcWalkA.gzua_frame0 low ret (wz(ac_sp F)) (wz(ac_s1 F))
    (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipErrorSavedRegionA GzRdOpsNrPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
Section Retry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation pre := (GzipGetcCallerA.pre resv).
Local Notation post := GzipGetcIdleA.native_post.

Definition returned F FB R d s m c p g ch low s8 s9 s10 s11 (output:gzst*dstate AsanCtrl.aptr zt zobj) sx Rx ms :=
 let '(h,dx):=output in
 exists la lib libx fc fcx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr mm,
   ms=MS (mkR go (wz(ac_s1 F-192)) (wz(ac_gp F)) thread t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
     (wz SHB) (wz(Z.shiftr p 3)) (wz(V_A F)) (wz(p+72)) (wz(Z.shiftr p 3+SHB+9)) (wz ch) s8 s9 s10 s11 t3 t4 t5 t6)
     fr go fcx None mm (seg_rom psegsAS) /\
   h=gz_error_m g 0 None None /\ d_alloc_n dx=d_alloc_n d /\ d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\
   zt_sys (d_t dx)=zt_sys (d_t d) /\ zt_errno (d_t dx)=zt_errno (d_t d) /\
   M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno (d_t d))) /\
   pre depth cost (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (Qtop F) thread fc (ac_lo F) (ac_ab F) /\
   handle m d lib p g /\ rw_cells psegsAS mm (ac_s1 F + -192) (slot_saves F FB p ch low s8 s9 s10 s11) /\
   rw_cells psegsAS mm (ac_s1 F + -112) [C8 (wz(p+120))] /\ rw_cells psegsAS mm (ac_s1 F + -128) [C8 (wz(Z.shiftr p 3+SHB+15))] /\
   post depth (Qtop F) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (delta d lib p g)
     (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx /\
   GzCallA.gz_bkeepA d dx lib (delta d lib p g) /\ GzCallA.gz_lkeepA d dx lib libx /\
   GzOpenSA.gz_error_lookup_keepA g d dx /\ GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m thread /\ handle mm dx libx p h.
Definition resumed_from accepts Q := forall F FB R (d:DS) s m c sv idx e g p ch low
   (s8 s9 s10 s11:word) fc,
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  Service.called Service.Retry g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAS m -> stk psegsAS m (ac_lo F) (ac_s1 F + -192) ->
  Walk.nrl_geoA 192 (ac_s1 F) (ac_lo F) -> Walk.nrl_fpA R 192 (ac_s1 F) ->
  rw_cells psegsAS m (ac_s1 F + -192) (slot_saves F FB p ch low s8 s9 s10 s11) ->
  (rw_cells psegsAS m (ac_s1 F + -112) [C8 (wz(p+120))] /\
    rw_cells psegsAS m (ac_s1 F + -128) [C8 (wz(Z.shiftr p 3+SHB+15))]) ->
  forall h dx sx Rx final,accepts F FB R d s m c p g ch low s8 s9 s10 s11 (h,dx) sx Rx final ->
    impl Rx (lift (GzUngetcRunS.ug_after_ac (sf g) fuel ch h) dx) sx
      (Q F FB R d s m c sv idx e g p ch s9 s10 s11) final.

Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Definition resumed_to := resumed_from returned.
Definition resumed := resumed_to Service.arm_post.
Theorem call_to Q : resumed_to Q -> Service.entry_to resv Service.Retry Q.
Proof.
  intros finish F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp memory saved_driver fake inv cursor alloc frm range src steps current file absent reserved kit
    called top valid lower geo foot saved spill_at.
  destruct (spill_at ltac:(discriminate)) as [spill shadow].
  pose proof called as (mode & conditions & bypass & outstanding).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p memory inv src) as (la & lib & opened & hand).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  pose proof (GzipGetcInvokeA.msgok m d lib p g hand) as msg.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (read & wq & ui & wb & copy).
  assert (read_inv:GzReadSkipW.INVW g) by exact (conj (conj read msg) (conj wb (conj wq ui))).
  destruct (GzipUngetcDiagnosticFrameA.prepare resv F FB R d s m c la lib ret fc
      ok sp fp opened inv alloc frm eq_refl reserved kit) as (parent & _ & pinned).
  assert (spword:bv_unsigned (Qtop F)=ac_s1 F) by (apply unsigned_lit;lia).
  unfold Site.push. eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None)
    (fun h=>GzUngetcRunS.ug_after_ac (sf g) fuel ch h hk)).
  { symmetry;exact (GzipUngetcContinuation.retry (sf g) fuel ch g _ _ mode bypass ltac:(lia)). }
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g 0 None)
    (GzUngetcRunS.ug_after_ac (sf g) fuel ch) d 0 0 7 7 (gz_blks g) _ gz_blks (fun _ _ _=>True) s
    (returned F FB R d s m c p g ch low s8 s9 s10 s11) _ _).
  - exact wf.
  - exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) msg (Permutation_refl _)).
  - intros h kept [_ ->]. apply GzUngetcRunS.ug_after_ac_runL. apply GzReadReadW.rdl_INVW_error;[exact read_inv|now left].
  - apply GzUngetcRunS.ug_after_ac_lfr.
  - pose proof (GzipGetsRetryCallA.run_from resv 192 ltac:(lia) eq_refl depth cost (ac_L F) R m s d (ac_lb F++la)
      lib (win F FB) ret go (Qtop F) (wz(ac_gp F)) thread fc (ac_lo F) (ac_ab F) p g
      t0 t1 t2 (wz ch) (wz p) a3 (wz(p+120)) a5 a6 a7 (wz SHB) (wz(Z.shiftr p 3)) (wz(V_A F)) (wz(p+72)) (wz(Z.shiftr p 3+SHB+9))
      (wz ch) s8 s9 s10 s11 t3 t4 t5 t6 fr (returned F FB R d s m c p g ch low s8 s9 s10 s11)) as clear.
    cbv zeta in clear;rewrite spword in clear. eapply clear;try solve [eassumption|exact (proj1 src)|exact eq_refl|lia].
    intros dx sx Rx final raw schedule config count sys err.
    destruct raw as (frx & fcx & floating & v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 &
      v3 & v4 & v5 & v6 & mm & libx & physical & child_post & kept & listed & represented & owned & lookup).
    pose proof (GzipUngetcRoomFrameA.pop resv depth cost (ac_L F) R Rx m mm s sx d dx (ac_lb F++la) lib libx
      (win F FB) ret (Qtop F) fc fcx (ac_lo F) (ac_ab F) p g (slot_saves F FB p ch low s8 s9 s10 s11)) as pop.
    cbv zeta in pop;rewrite spword in pop.
    destruct (pop ltac:(unfold GzStackDepthsSA.GZERROR_STACK_SA;lia) eq_refl parent hand saved child_post) as (restored & outer).
    pose proof parent as [(heap & _ & _ & _ & stack_low & sys_pre & _ & _ & page & _) (_ & _ & _ & _ & upper & _)].
    destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys_pre) as (_ & _ & floor). rewrite ?spword in stack_low,floor,upper.
    pose proof GzRdOpsNrPfA.atop_geoA as (above & _). unfold GzCallA.GZA_PAGE,ABase.AMALLOC_STACK in *.
    assert (ge:ATOP<=ac_s1 F-192) by (unfold GzStackDepthsSA.GZERROR_STACK_SA in *;lia).
    assert (wordq:bv_unsigned (wz(ac_s1 F-192))=ac_s1 F-192) by (apply unsigned_lit;lia).
    pose proof (proj1 (proj2 (proj2 geo))) as top_bound.
    pose proof (GzipErrorSavedRegionA.saved GzStackDepthsSA.GZERROR_STACK_SA (ac_L F) R m _ d (ac_lb F++la) lib (win F FB)
      p g (wz(ac_s1 F-192)) (ac_lo F) sx dx mm libx fcx (ac_ab F) Rx (ac_s1 F-192) 192 heap hand child_post
      ltac:(rewrite wordq;lia) ge ltac:(lia)) as region.
    assert (preserve:forall offset v,0<=offset<=184 -> rw_cells psegsAS m (ac_s1 F-192+offset) [C8 v] ->
      rw_cells psegsAS mm (ac_s1 F-192+offset) [C8 v]).
    { intros offset v range0 initial. eapply GzStateKeepA.rw_cells_agree_wkA;[exact initial| |];intros a inside;
       change (ac_s1 F-192+offset<=a<ac_s1 F-192+offset+8) in inside;
       first [apply (proj2 (region a ltac:(lia)))|apply (proj1 (region a ltac:(lia)))]. }
    assert (preserved_spill:rw_cells psegsAS mm (ac_s1 F + -112) [C8 (wz(p+120))]).
    { replace (ac_s1 F + -112) with (ac_s1 F-192+80) in * by ring;apply preserve;[lia|exact spill]. }
    assert (preserved_shadow:rw_cells psegsAS mm (ac_s1 F + -128) [C8 (wz(Z.shiftr p 3+SHB+15))]).
    { replace (ac_s1 F + -128) with (ac_s1 F-192+64) in * by ring;apply preserve;[lia|exact shadow]. }
    assert (updated:handle mm dx libx p (gz_error_m g 0 None None)).
    { split;[|exact owned]. split;[exact represented|]. split.
      - intros _. exact (conj (GzGetcAgainP.ag_rhinv0 g read) (conj wq (conj ui (conj wb copy)))).
      - intros write. change (gz_mode g=GZ_WRITE) in write. unfold GZ_READ,GZ_WRITE in *;lia. }
    unfold returned;cbn zeta.
    exists la,lib,libx,fc,fcx,v0,v1,v2,b0,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,frx,mm.
    replace (ret_pc go) with go in physical by (apply bv_eq;vm_compute;reflexivity).
    repeat first [solve [assumption|reflexivity]|split].
  - intros h dx sx Rx final state. eapply finish;try eassumption. now split.
Qed.
Theorem call : resumed -> Service.entry resv Service.Retry.
Proof. exact (call_to Service.arm_post). Qed.
End Retry.
