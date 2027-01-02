(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU GzHeapCloseAU.

 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Walk Cells FP ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof LibBlkMapA GzipUngetcNoRoom.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzOpenSAU GzRepsCAU ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibLawsStateA GzRhinvCAU A_minvA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcIdleAU GzipGetcCallerAU GzipUngetcReplayAU GzipUngetcRoomPrepareAU DriverAstrUngetcRoomFiledAU GzipUngetcRoomServiceAU GzipUngetcRoomReturnAU GzRdOpsNrLeafPfAU SAU_A42_walk.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Site := DriverAstrUngetcSiteAU.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).

Local Notation image := psegsAUS.
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation X d lib p g := (GzOpenSAU.gz_error_xA (table d lib) p g).
Section Room.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Definition returned F FB R d m la lib p g ch (s8 s9 s10:word)
    (r:(Z*gzst)*DS) sx Rx ms :=
  let '((v,gx),dx):=r in
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mm lib',
    ms=MS (arm_regsSAU F FB (wz (FB+224)) ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz v)
      a1 a2 a3 a4 a5 a6 a7 (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr ret fc None mm (seg_rom image) /\
    GzipGetcIdleAU.native_post (64+depth) (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib
        (ac_fk (arm_ctxA F FB)) (X d lib p g) (ac_lo F) m sx dx mm lib' fc (ac_ab F) Rx /\
    GzCallAU.gz_lkeepA d dx lib lib' /\ GzOpenSAU.repA gd gi mm (table dx lib') p gx.
Lemma call F FB R d s m c sv idx e g p ch low
    (t0 t1 t2 a3 a4 a5 a6 a7 u2 u3 u4 u5 s8 s9 s10 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc LR hp AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> d_pc d<=d_fe d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> ShadowGzipHandle.source d c idx e g p ->
  1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  (exists m0,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m0 /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m) ->
  GzipUngetcNoRoom.positioned g -> 0<=ch -> gz_have g=2*gz_size g -> (gz_err g=0 \/ gz_err g=(-5)) ->
  GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) -> GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) ->
  rw_cells image m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (Site.push resv ch g d) s
    (Site.after F FB R d m sv idx (DslState.h_n e) p ch s9 s10)
    (MS (mkR (wz GzipUngetcRoomReturnAU.room_return) (wz (ac_s1 F + -64)) (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 (wz p) (wz (p+120)) (wz p) (wz (-3)) (wz AddrAUS.d_gzread____str__2) a3 a4 a5 a6 a7
       u2 u3 u4 u5 (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6) fr (wz AddrAUS.f_gz_error) fc None m (seg_rom image)).
Proof.
  intros ok stack block len fp memory frame fake inv cursor budget frm src steps current reserved kit ready positive full old geo foot saved.
  pose proof (proj1 ready) as mode.
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [ordinary retained].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p ordinary inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (GzHeapCloseAU.change_rep _ LR _ _ _ _ _ _ _ _ _ opened (conj library retained)) as strong.
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as target.
  assert (errno:ZtInvU.ZT_ERRNO_RANGE d) by (destruct target as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & last);exact last).
  assert (sc:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold M.MemInvAo in opened;tauto).
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ sc) as wf.
  pose proof src as (pv & slot & number & kind & payload & selected_slot & ptr).
  rewrite <-selected_slot in kind,payload.
  assert (bound:GzBoundS.gz_bndU g).
  { apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[|exact current]. pose proof (di_wf _ inv) as vm.
    pose proof (vw_steps _ vm);pose proof (vw_budget _ vm);pose proof (vw_step_max _ vm);unfold GzBoundS.GZ_STEPS_MAX;lia. }

  destruct (GzipUngetcRoomPrepareAU.prepare resv F FB R d s m c la lib ret fc
    ok stack fp opened inv budget frm ltac:(vm_compute;reflexivity) reserved kit) as (outer & inner & pin).
  unfold Site.push. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { apply (GzipUngetcReplayAU.lift resv R m d lib p ch g idx s _
      (returned F FB R d m la lib p g ch s8 s9 s10) hand mode bound inv errno wf payload perm);
      [unfold ARM_TICKS_MAX in budget;lia|].
    eapply GzipUngetcReplayAU.diagnostic;[exact ready|exact positive|exact full|exact old|].
    eapply GzipUngetcRoomServiceAU.returned;first [exact pv|exact geo|exact foot|exact mode|exact hand|exact outer|exact inner|exact pin|exact saved|idtac].
    intros gx dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr' fc' mm lib' post blocks keys rep owned.
    apply ExecF.evtF_done. unfold returned.
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr',fc',mm,lib'.
    replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity).
    exact (conj eq_refl (conj post (conj keys rep))). }
  intros [[v gx] dx] sx Rx ms (called & filed & exit & so & count & lowx & sum & er & gh & trace).
  destruct called as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fr' & fc' & mm & lib' & -> & post & keys & rep).
  destruct (GzipUngetcNoRoom.diagnostic_result _ _ _ _ _ _ ch g _ v gx gh ready positive full old trace) as [-> [allocated shape]].
  subst gx. eapply DriverAstrUngetcRoomFiledAU.returned with (D:=64+depth);
    first [eassumption|exact (DriverAstrUngetcRoomFiledAU.error_handle _ _ _ _ _ _ _ _ _ mode hand rep)
      |solve [split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity]|lia|destruct allocated;reflexivity].
Qed.
End Room.
