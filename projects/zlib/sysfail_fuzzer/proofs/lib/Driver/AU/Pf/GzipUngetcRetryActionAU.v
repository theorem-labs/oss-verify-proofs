(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval MState Walk FP RunConst ZBridge Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcNoRoom GzipUngetcOperation GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA Sp.ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk GzRdOpsNrLeafPfAU GzipUngetcRoomReturnAU DriverAstrCallsAU BufferContractAU GzipFreadInertAU
  GzipGetcCallerAU GzipUngetcRoomWalkAU DriverAstrUngetcRoomModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUngetcRoomSiteAU GzipUngetcServicesAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module Site := DriverAstrUngetcSiteAU.
Local Notation kept F FB := (presFA AI (arm_ctxA F FB) (winArmSAU F FB)).
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP GzReadSkipW GzReadReadW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcContinuation GzUngetcRunS GzErrorRun GzReadM GzRdSFuel GzErrorS ZHooksS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzOpenSAU GzLiftSeqA ZliftTblA GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUngetcServiceSiteAU GzipUngetcRoomPrepareAU GzipUngetcRoomFrameAU GzipGetsRetryCallAU GzipGetcIdleAU.
Module Service := DriverAstrUngetcServiceSiteAU.
Module C := GzCallInstSAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation delta d lib p g := (GzOpenSAU.gz_error_xA (table d lib) p g).
Local Notation depth := (64+GzStackDepthsSA.GZERROR_STACK_SA).
Local Notation cost := GzOpenS.GZERROR_TICKS.
Local Notation go := (Service.link Service.Retry).
Local Notation Qtop F := (wz (ac_s1 F)).
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation sf g := (GzRdSFuel.GZ_RD_SFUEL g).
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation slot_saves F FB low := (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (Qtop F)
  (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
Section Retry.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation pre := (GzipGetcCallerAU.pre resv).
Local Notation post := GzipGetcIdleAU.native_post.

Definition returned F FB R d s m c p g ch low s8 s9 s10 (output:gzst*dstate AsanCtrl.aptr zt zobj) sx Rx ms :=
 let '(h,dx):=output in
 exists la lib libx fc fcx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr mm,
   ms=MS (mkR go (wz(ac_s1 F-64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120)) a0 a1 a2 a3 a4 a5 a6 a7
     (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
     fr go fcx None mm (seg_rom psegsAUS) /\
   h=gz_error_m g 0 None None /\ d_alloc_n dx=d_alloc_n d /\ d_sched32 dx=d_sched32 d /\ d_cfg dx=d_cfg d /\
   zt_sys (d_t dx)=zt_sys (d_t d) /\ zt_errno (d_t dx)=zt_errno (d_t d) /\
   M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno (d_t d))) /\
   pre depth cost (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (Qtop F) thread fc (ac_lo F) (ac_ab F) /\
   handle m d lib p g /\ rw_cells psegsAUS mm (ac_s1 F + -64) (slot_saves F FB low) /\
   post depth (Qtop F) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (delta d lib p g)
     (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx /\
   GzCallAU.gz_bkeepA d dx lib (delta d lib p g) /\ GzCallAU.gz_lkeepA d dx lib libx /\
   GzOpenSAU.gz_error_lookup_keepA g d dx /\ GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread /\ handle mm dx libx p h.
Definition resumed_from accepts Q := forall F FB R (d:dstate AsanCtrl.aptr zt zobj) s m c sv idx e g p ch low
    (s8 s9 s10:word) fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) -> Service.called Service.Retry g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_s1 F + -64) ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  rw_cells psegsAUS m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))) ->
  forall r dx sx Rx final,accepts F FB R d s m c p g ch low s8 s9 s10 (r,dx) sx Rx final ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA Rx (lift (GzUngetcRunS.ug_after_ac (sf g) fuel ch r) dx) sx
      (Q F FB R d s m c sv idx e g p ch s9 s10) final.

Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.
Definition resumed_to := resumed_from returned.
Definition resumed := resumed_to Service.arm_post.
Theorem call_to Q : resumed_to Q -> Service.entry_to resv Service.Retry Q.
Proof.
  intros finish F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp memory saved_driver fake inv cursor alloc frm range src steps current file reserved kit
    absent called top valid lower geo foot saved.
  pose proof called as (mode & conditions & bypass & outstanding).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [plain held].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p plain inv src) as (la & lib & opened & hand).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  pose proof (GzipGetcInvokeAU.msgok m d lib p g hand) as msg.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (read & wq & ui & wb & copy).
  assert (read_inv:GzReadSkipW.INVW g) by exact (conj (conj read msg) (conj wb (conj wq ui))).
  destruct (GzipUngetcRoomPrepareAU.prepare resv F FB R d s m c la lib ret fc
      ok sp fp opened inv alloc frm eq_refl reserved kit) as (parent & _ & pinned).
  assert (spword:bv_unsigned (Qtop F)=ac_s1 F) by (apply unsigned_lit;lia).
  unfold Site.push. eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (GzErrorS.gz_error_h hk g 0 None)
    (fun h=>GzUngetcRunS.ug_after_ac (sf g) fuel ch h hk)).
  { symmetry;exact (GzipUngetcContinuation.retry (sf g) fuel ch g _ _ mode bypass outstanding). }
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (fun hk=>GzErrorS.gz_error_h hk g 0 None)
    (GzUngetcRunS.ug_after_ac (sf g) fuel ch) d 0 0 7 7 (gz_blks g) _ gz_blks (fun _ _ _=>True) s
    (returned F FB R d s m c p g ch low s8 s9 s10) _ _).
  - exact wf.
  - exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g 0 (gz_blks g) msg (Permutation_refl _)).
  - intros h kept [_ ->]. apply GzUngetcRunS.ug_after_ac_runL. apply GzReadReadW.rdl_INVW_error;[exact read_inv|now left].
  - apply GzUngetcRunS.ug_after_ac_lfr.
  - pose proof (GzipGetsRetryCallAU.run_from resv 64 ltac:(lia) eq_refl depth cost (ac_L F) R m s d (ac_lb F++la)
      lib (win F FB) ret go (Qtop F) (wz(ac_gp F)) thread fc (ac_lo F) (ac_ab F) p g
      t0 t1 t2 (wz p) (wz(p+120)) a3 a4 a5 a6 a7 (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) (wz p)
      (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6 fr (returned F FB R d s m c p g ch low s8 s9 s10)) as clear.
    cbv zeta in clear;rewrite spword in clear. eapply clear;try solve [eassumption|exact (proj1 src)|exact eq_refl|lia].
    intros dx sx Rx final raw schedule config count sys err.
    destruct raw as (frx & fcx & floating & v0 & v1 & v2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 &
      v3 & v4 & v5 & v6 & mm & libx & physical & child_post & kept & listed & represented & owned & lookup).
    pose proof (GzipUngetcRoomFrameAU.pop resv depth cost (ac_L F) R Rx m mm s sx d dx (ac_lb F++la) lib libx
      (win F FB) ret (Qtop F) fc fcx (ac_lo F) (ac_ab F) p g (slot_saves F FB low)) as pop.
    cbv zeta in pop;rewrite spword in pop.
    destruct (pop ltac:(unfold GzStackDepthsSA.GZERROR_STACK_SA;lia) eq_refl parent hand saved child_post) as (restored & outer).
    assert (updated:handle mm dx libx p (gz_error_m g 0 None None)).
    { split;[|exact owned]. split;[exact represented|]. split.
      - intros _. exact (conj (GzGetcAgainP.ag_rhinv0 g read) (conj wq (conj ui (conj wb copy)))).
      - intros write. change (gz_mode g=GZ_WRITE) in write. unfold GZ_READ,GZ_WRITE in *;lia. }
    unfold returned;cbn zeta.
    exists la,lib,libx,fc,fcx,v0,v1,v2,b0,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,frx,mm.
    replace (ret_pc go) with go in physical by (apply bv_eq;vm_compute;reflexivity).
    exact (conj physical (conj eq_refl (conj count (conj schedule (conj config (conj sys (conj err
       (conj opened (conj parent (conj hand (conj restored (conj outer (conj kept (conj listed (conj lookup (conj pinned updated)))))))))))))))).
  - intros h dx sx Rx final state. eapply finish;try eassumption.
Qed.
Theorem call : resumed -> Service.entry resv Service.Retry.
Proof. exact (call_to Service.arm_post). Qed.
End Retry.
