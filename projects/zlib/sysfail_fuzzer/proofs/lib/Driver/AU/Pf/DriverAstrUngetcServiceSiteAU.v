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
Inductive service := Look | Retry | Seek.
Definition active g := gz_mode g=GZ_READ /\ GzipGetcInvokeAU.conditions g /\ ~GzipUngetcNoRoom.positioned g.
Definition called tag g :=
  gz_mode g=GZ_READ /\ GzipGetcInvokeAU.conditions g /\
  match tag with
  | Look=>gz_how g=LOOK /\ gz_have g=0
  | Retry=>(gz_how g<>LOOK \/ 0<gz_have g) /\ gz_again g<>0
  | Seek=>(gz_how g<>LOOK \/ 0<gz_have g) /\ gz_again g=0 /\ 0<gz_size g /\ 0<gz_skip g
  end.
Definition link tag := match tag with
  | Look=>wz (addr! (AddrAUS.f_gzungetc+0xa0))
  | Retry=>wz (addr! (AddrAUS.f_gzungetc+0x12c))
  | Seek=>wz (addr! (AddrAUS.f_gzungetc+0x158))
  end.
Definition target tag := match tag with Look=>AddrAUS.f_gz_look | Retry=>AddrAUS.f_gz_error | Seek=>AddrAUS.f_gz_skip end.

Section Services.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition entry_to tag Q := forall F FB R (d:dstate AsanCtrl.aptr zt zobj) s m c sv idx e g p ch low
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6:word) fr fc,
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> -1<=ch<=256 -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) -> called tag g ->
  0<=ac_s1 F<2^64 -> mem_inv psegsAUS m -> stk psegsAUS m (ac_lo F) (ac_s1 F + -64) ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  rw_cells psegsAUS m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s
    (Q F FB R d s m c sv idx e g p ch s9 s10)
    (MS (mkR (link tag) (wz(ac_s1 F + -64)) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz p)
      (match tag with Look=>wz ch | _=>wz(p+120) end) (wz p)
      (match tag with Retry=>wz 0 | _=>a1 end) (match tag with Retry=>wz 0 | _=>a2 end)
      a3 a4 a5 a6 a7 (wz SHB) (wz 0) (match tag with Look=>wz FB | _=>wz(shadow_of p+15) end)
      (match tag with Look=>wz(FB+224) | _=>wz ch end) (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
      fr (wz (target tag)) fc None m (seg_rom psegsAUS)).

Definition arm_post F FB R (d:dstate AsanCtrl.aptr zt zobj) (s:PStateA) m (c:vmc) sv idx (e:DslState.handle zobj) (g:gzst) p ch s9 s10 :=
  Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10.
Definition entry tag := entry_to tag arm_post.

Theorem reach : entry Look -> entry Retry -> entry Seek ->
  DriverAstrUngetcRoomSiteAU.call_for resv (fun d=>SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) (fun _ g=>active g).
Proof.
  intros look_call retry_call seek_call. apply DriverAstrUngetcRoomSiteAU.from_entered_for.
  intros F FB R d absent s m c sv idx e g p ch low t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp memory frame fake inv cursor alloc frm range src steps hand file reserved kit
    (mode & conds & pending) top valid lower geo foot saved.
  pose proof conds as [eof cold].
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory)) as plain.
  destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok sp block fp plain inv src)
    as (_ & _ & _ & _ & _ & _ & _ & shadow & blk & hf & _).
  destruct (DriverAstrUngetcRoomSiteAU.read_fields F FB R d s m c idx e g p plain inv src mode)
    as (md & hw & hv & er & ag & sz & sk & how & have & err & size & again & skip).
  pose proof (proj1 foot) as image. pose proof (proj1 (proj1 src)) as ptr.
  apply BufferContractAU.implMDA_prefix37.
  assert (branch:(gz_how g=LOOK /\ gz_have g=0) \/ (gz_how g<>LOOK \/ 0<gz_have g)).
  { destruct (Z.eq_dec (gz_how g) LOOK), (Z.eq_dec (gz_have g) 0);intuition lia. }
  destruct branch as [[looking none]|bypassed].
  { rewrite looking in hw;rewrite none in hv. eapply GzipUngetcServicesAU.look;
      [exact ptr|exact valid|exact image|exact shadow|exact blk|exact hf|exact md|exact hw|exact hv|].
    intros y1 y2. apply ExecF.evtF_done. eapply look_call;try eassumption.
    exact (conj mode (conj conds (conj looking none))). }
  assert (positive:0<gz_size g).
  { destruct (Z.eq_dec (gz_size g) 0) as [zero|allocated];[|lia]. pose proof (cold zero) as [look0 _].
    destruct bypassed as [different|buffered];[congruence|].
    destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p plain inv src) as (la & lib & entry0 & ((rep & rh & _) & _)).
    pose proof (rh mode) as ((_ & _ & _ & _ & extent & _) & _);specialize (extent buffered);lia. }
  eapply GzipUngetcRoomWalkAU.mode_ready with (how:=gz_how g)(have:=gz_have g);
    [exact ptr|exact how|exact have|exact bypassed|exact valid|exact image|exact shadow|exact blk|exact hf|exact md|exact hw|exact hv|].
  intros y1 y2. eapply GzipUngetcServicesAU.status with (size:=gz_size g)(err:=gz_err g)(again:=gz_again g);
    [exact ptr|exact err|exact size|exact again|exact valid|exact image|exact blk|exact hf|exact er|exact ag|exact sz|intros;lia|].
  intros x2 x3. eapply GzipUngetcServicesAU.retry with (again:=gz_again g);
    [exact ptr|exact again|exact valid|exact image|exact blk|exact hf|exact ag| |].
  { intro outstanding;apply ExecF.evtF_done. eapply (retry_call F FB R d s m c sv idx e g p ch low t0 t1 t2 y1 x2);
      try eassumption;exact (conj mode (conj conds (conj bypassed outstanding))). }
  intros clear z1 z2. eapply GzipUngetcServicesAU.seek with (skipped:=gz_skip g);
    [exact ptr|exact skip|exact valid|exact image|exact blk|exact hf|exact sk| |].
  { intros skipped q1 q2;apply ExecF.evtF_done;eapply seek_call;try eassumption.
    exact (conj mode (conj conds (conj bypassed (conj clear (conj positive skipped))))). }
  intros stationary;exfalso;apply pending;exact (conj mode (conj clear (conj stationary (conj positive bypassed)))).
Qed.
End Services.
