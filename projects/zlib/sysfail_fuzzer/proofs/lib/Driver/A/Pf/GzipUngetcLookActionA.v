(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Walk FP Step Frame Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel GzUngetcRunS GzStateBlkA LibBlkMapA ZHooksS SysState SysAbsentOk GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadP GzRdOpsP SysCellsP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA GzCallA GzRepsCA GzReadSAW2 GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA LibRepA DriverRuntimeKitA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A42_walk GzipUngetcServiceSiteA GzipUngetcDiagnosticFrameA GzUngetcWalkA
  GzRdOpsNrLeafPfA GzipUngetcLookCallA GzipGetcCallerA GzipGetcInvokeA GzipGetcIdleA.
Import ListNotations. Local Open Scope Z_scope.
Module N := GzipUngetcLookCallA.
Module Service := GzipUngetcServiceSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA.
Module Site := GzipUngetcSiteA.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module W := GzReadSAW2.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi rh).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Local Notation ret := (wz SA_A42_walk.SA42_RET_UNG).
Local Notation go := (Service.link Service.Look).
Local Notation thread := (wz RATP_A).
Local Notation cost := GzRdOpsP.GZUNGETC_TICKS_W.
Definition depth := ARM_STACK_A-SA_DS_FRAME.
Definition child := depth-192.
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation pre := (GzipGetcCallerA.pre resv).
Local Notation post := GzipGetcIdleA.native_post.
Local Opaque GzReadM.GZ_RD_FUEL GzRdSFuel.GZ_RD_SFUEL.

Definition returned F FB R (d:DS) s m c p g ch low s8 s9 s10 s11 fc (result:(Z*gzst)*DS) sx Rx last :=
  let '((v,h),dx):=result in
  exists la lib libx fcx t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr mm,
    last=MS (mkR go (wz(ac_s1 F-192)) (wz(ac_gp F)) thread t0 t1 t2 (wz ch) (wz p) (wz v) a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz (Z.shiftr p 3)) (wz (V_A F)) (wz (p+72)) (wz (Z.shiftr p 3+SHB+9)) (wz ch) s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc go) fcx None mm (seg_rom image) /\
    M.MemInvAo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA hp AI (arm_ctxA F FB) R d s m c la lib (wz(zt_errno (d_t d))) /\
    pre depth cost (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) /\
    GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA m thread /\ handle m d lib p g /\ rw_cells image mm (ac_s1 F-192) (GzUngetcWalkA.gzua_frame0 low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11) /\
    post depth (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB) (GzStateBlkA.gzfpA (table d lib) p g)
      (ac_lo F) m sx dx mm libx fcx (ac_ab F) Rx /\
    GzCallA.gz_lkeepA d dx lib libx /\ W.blk_mkeepA g h (table d lib) (table dx libx) /\ W.rd_f2sA h dx /\ handle mm dx libx p h.

Definition resumed_from accepts Q := forall F FB R (d:DS) s m c sv idx e g p ch (low:list byte) (s8 s9 s10 s11:word) fc,
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  Service.called Service.Look g -> 0<=ac_s1 F<2^64 -> GzRdOpsNrLeafPfA.nrl_geoA 192 (ac_s1 F) (ac_lo F) ->
  GzRdOpsNrLeafPfA.nrl_fpA R 192 (ac_s1 F) ->
  forall r dx sx Rx last, accepts F FB R d s m c p g ch low s8 s9 s10 s11 fc (r,dx) sx Rx last ->
  N.observed d g r dx ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA Rx
    (lift (GzUngetcRunS.ug_rest (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL ch (snd r)) dx) sx
    (Q F FB R d s m c sv idx e g p ch s9 s10 s11) last.

Definition resumed_to := resumed_from returned.
Definition resumed := resumed_to Service.arm_post.
Theorem call_to Q : resumed_to Q -> Service.entry_to resv Service.Look Q.
Proof.
  intros finish F FB R d s m c sv idx e g p ch low t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp memory driver_frame fake inv cursor alloc frm range src steps current file absent reserved kit 
    called top valid lower geo foot saved unneeded.
  pose proof called as (mode & conditions & how & have).
  pose proof memory as plain.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p plain inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as law.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct law as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (system:N.C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  assert (files:W.rd_f2sA g d).
  { split;[|exact (conj wf errno)]. intro desc. unfold SysState.sysm_file_size in file;now rewrite (proj1 absent (gz_fd g) desc) in file. }
  pose proof (GzipGetcInvokeA.msgok m d lib p g hand) as msg.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (read & wq & ui & wb & copy).
  assert (read_inv:GzReadSkipW.INVW g) by exact (conj (conj read msg) (conj wb (conj wq ui))).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc depth cost ok sp fp opened inv
    ltac:(unfold depth,ARM_STACK_A,SA_DS_FRAME;lia) ltac:(unfold cost,ARM_TICKS_MAX in *;lia) frm eq_refl reserved kit) as [parent _].
  destruct (GzipUngetcDiagnosticFrameA.prepare resv F FB R d s m c la lib ret fc ok sp fp opened inv alloc frm eq_refl reserved kit) as (_ & _ & pinned).
  assert (topword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  pose proof (vw_alloc_n _ (di_wf _ inv)) as base. destruct (di_ids _ inv) as [ids unique].
  unfold Site.push. eapply (N.sequence resv R d s g ch (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL _
    (returned F FB R d s m c p g ch low s8 s9 s10 s11 fc) _ mode how have read_inv wf ltac:(lia) ltac:(unfold ARM_TICKS_MAX in *;lia) ids unique).
  - pose proof (N.call_from resv 192 depth child cost (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret go (wz(ac_s1 F))
      (wz(ac_gp F)) thread fc (ac_lo F) (ac_ab F) p g t0 t1 t2 (wz ch) (wz p) a1 a2 a3 a4 a5 a6 a7 (wz SHB) (wz (Z.shiftr p 3)) (wz (V_A F)) (wz (p+72)) (wz (Z.shiftr p 3+SHB+9)) (wz ch) s8 s9 s10 s11 t3 t4 t5 t6 fr
      (GzUngetcWalkA.gzua_frame0 low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz(V_A F)) (wz(FB+224)) (wz p) (wz ch) s8 s9 s10 s11) (returned F FB R d s m c p g ch low s8 s9 s10 s11 fc)) as look.
    cbv zeta in look. rewrite topword in look. eapply look.
    + lia.
    + reflexivity.
    + unfold child,depth,ARM_STACK_A,SA_DS_FRAME;lia.
    + reflexivity.
    + vm_compute;discriminate.
    + unfold GzReadP.GZLOOK_TICKS_S,cost;lia.
    + reflexivity.
    + exact parent.
    + exact valid.
    + exact lower.
    + exact pinned.
    + exact hand.
    + exact (proj1 src).
    + exact mode.
    + exact how.
    + exact have.
    + assert (bounded:GzBoundS.gz_bndU g).
      { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact current].
        pose proof (di_wf _ inv) as vm. pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm).
        unfold GzBoundS.GZ_STEPS_MAX;lia. }
      pose proof (proj2 bounded);unfold GzBoundS.GZ_STEP;lia.
    + exact files.
    + reflexivity.
    + exact saved.
    +
    intros code h dx sx Rx v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 fx fcx mm libx state.
    unfold returned. exists la,lib,libx,fcx,v0,v1,v2,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,fx,mm.
    exact (conj eq_refl (conj opened (conj parent (conj pinned (conj hand state))))).
  - intros r dx sx Rx last exit ran;eapply finish;eassumption.
Qed.
Theorem call : resumed -> Service.entry resv Service.Look.
Proof. exact (call_to Service.arm_post). Qed.
End Driver.
