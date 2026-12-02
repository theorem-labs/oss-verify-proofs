(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk RunConst Arr Cells Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel DescriptorSelection.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA ArmLocalKitSA DriverRuntimeKitA DriverCallerFrameA ProgramInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorMemoryAU DescriptorModeEntryAU GzipOpenReleaseAU BuildModeDescriptorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Mem:=DescriptorMemoryAU.
Module LR:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module HP:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Inv:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module K:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module I:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module ZN:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Input:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ProgramInputA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation segs := psegsAUS.
#[local] Abbreviation zeros := [C1 (Z_to_bv 8 0);C1 (Z_to_bv 8 0)].
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (fb:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
  (lo mid:list BvBase.byte) (sv:list word) (la lbl:list (AsanCtrl.aptr*Z*Z)) (err:word).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation G := (arm_ctxA F fb).
#[local] Abbreviation regs := (arm_regsSAU F fb).
#[local] Abbreviation saved11 := (wz (V_A F)).
Definition action := @GzCfgArmsS.op_gz_dopen PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa.
Definition goal ms := I.implMDA R (action d) s (fun r st rng out=>ZN.fpk (ac_L F) R rng /\
  arm_postSAU LR.librepFullA HP.hpA AI F fb 36%N d m sv (wz (ac_gp F)) (wz RATP_A) r st rng out) ms.
Record context := {
  ok:actx_okA F; stack:ac_sp F=ac_s1 F+SAU_DS_FRAME; fake:ABase.ablk fb (fb+1024); aligned:fb mod 64=0;
  fp:fpA F R; inv:Inv.MemInvAo LR.librepFullA HP.hpA AI G R d s m c la lbl err;
  saves:length sv=13%nat; frame:dframeA F fb lo mid sv m; fk:dfkA fb m; model:dinv d;
  room:arm_roomA d; bits:d_nbits d=0; reserve:AMalloc_iface.aresv_ok (ac_L F) resv;
  size:SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX; absent:sys_absent_ok (zt_sys (d_t d)); gzip:gz_roomSAU d;
  kit:DriverRuntimeKitA.kit m; caller:DriverCallerFrameA.at_arm F sv m
}.
Definition live mx q :=
  d_pc d<=q<=d_fe d /\ Mem.tracked F fb m c mx q /\ rw_cells segs mx (shadow_of fb+100) zeros.
Context (ctx:context).
Lemma capture mx q : live mx q ->
  exists buf,Inv.MemInvAo LR.librepFullA HP.hpA AI G R (sd_pc d q) s mx (set_pc c q) la lbl err /\
    K.arm_slotA LR.librepFullA HP.hpA AI F fb R (sd_pc d q) s mx (set_pc c q) sv 800 100 [CB 16 buf] [Z_to_bv 8 0;Z_to_bv 8 0] /\
    presFA AI G (winArmSAU F fb) m mx /\ dinv (sd_pc d q) /\ mfSA 0 d (sd_pc d q).
Proof.
  intros [limit [moved shade]]. destruct ctx.
  eapply Mem.capture; eassumption.
Qed.
Lemma reader mx q : live mx q -> Input.facts HP.hpA F R (sd_pc d q) mx (set_pc c q).
Proof.
  intros state. destruct (capture mx q state) as (buf & current & _).
  apply (Input.available LR.librepFullA HP.hpA AI F fb R (sd_pc d q) s mx (set_pc c q)
     (ok ctx) (stack ctx) (fake ctx) (fp ctx));[exists la,lbl,err;exact current|exact (proj2 (room ctx))].
Qed.
Definition mode_exit (Q:machine_state -> Prop) : Prop := forall src fd mx q ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc,
  live mx q -> (src<4)%N -> -2^31<=fd<2^31 -> frm0 fc ->
  action d=DescriptorModel.after_fd resv src (Some fd) (sd_pc d q) ->
  evtF segs R Q (MS (regs (wz (Z.of_N src)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    (wz fd) s7 s8 s9 s10 saved11 t3 t4 t5 t6) fr (wz (addr! (AddrAUS.f_dsl_step+0x3190))) fc None mx (seg_rom segs)).

Lemma join (success:DescriptorModeEntryAU.selected resv d) : mode_exit goal.
Proof.
  intros src fd mx q ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc [limit [moved shade]] src_ok signed frm decoded. unfold arm_regsSAU.
  eapply BuildModeDescriptorAU.call;[exact (proj1 (proj2 (proj2 (fp ctx))))|].
  apply evtF_done. unfold goal. rewrite decoded.
  pose proof (DescriptorSelection.reaches_mode resv d (sd_pc d q) s src fd decoded) as selected.
  destruct ctx. eapply (success selected);eassumption.
Qed.
Definition skip_exit (Q:machine_state -> Prop) : Prop := forall mx q ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc,
  live mx q -> frm0 fc -> action d=DescriptorModel.after_fd resv 0 None (sd_pc d q) ->
  evtF segs R Q (MS (regs (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 saved11 t3 t4 t5 t6) fr (wz (addr! (AddrAUS.f_dsl_step+0x3a3c))) fc None mx (seg_rom segs)).

Lemma skip : skip_exit goal.
Proof.
  intros mx q ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc state frm decoded. destruct (capture mx q state) as (buf & named & slot & kept & di & motion).
  unfold goal. rewrite decoded. apply evtF_done. apply ImplAKit.implMDA_ret.
  eapply (GzipOpenReleaseAU.exit_arm true F fb R R d m (sd_pc d q) s mx (set_pc c q) sv [CB 16 buf] 0 2);
    first [exact (ok ctx)|exact (stack ctx)|exact (fake ctx)|exact (aligned ctx)|exact (saves ctx)|exact eq_refl|
      exact slot|exact (ZN.fpk_refl (ac_L F) R)|exact kept|exact motion|exact frm|lia].
Qed.
Definition routes (Q:machine_state -> Prop) := mode_exit Q /\ skip_exit Q.
End Driver.
