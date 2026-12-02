(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Walk Step RunConst Arr Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require DescriptorModel DescriptorSelection.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverRuntimeKitA DriverCallerFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DescriptorMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Mem:=DescriptorMemoryAU.
Module LR:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.
Module HP:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Inv:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation zeros := [C1 (Z_to_bv 8 0);C1 (Z_to_bv 8 0)].
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Section Descriptor.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Definition supplied : Prop :=
  forall F fb R (d:DS) s m c lo mid sv la lbl err,
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> ABase.ablk fb (fb+1024) -> fb mod 64=0 ->
    fpA F R -> Inv.MemInvAo LR.librepFullA HP.hpA AI (arm_ctxA F fb) R d s m c la lbl err ->
    length sv=13%nat -> dframeA F fb lo mid sv m -> dfkA fb m -> dinv d -> arm_roomA d ->
    d_nbits d=0 -> AMalloc_iface.aresv_ok (ac_L F) resv ->
    SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX -> sys_absent_ok (zt_sys (d_t d)) -> gz_roomSAU d ->
    DriverRuntimeKitA.kit m -> DriverCallerFrameA.at_arm F sv m ->
    forall src fd q mx, (src<4)%N -> -2^31<=fd<2^31 -> d_pc d<=q<=d_fe d ->
    Mem.tracked F fb m c mx q -> rw_cells psegsAUS mx (shadow_of fb+100) zeros ->
    forall t0 t1 t2 a3 a4 a5 a6 a7 s7 s9 s10 t3 t4 t5 t6 fr fc, frm0 fc ->
    ImplA.implMDA R (DescriptorModel.after_fd resv src (Some fd) (sd_pc d q)) s
      (fun r st rng ms=>AFpZone.fpk (ac_L F) R rng /\ arm_postSAU LR.librepFullA HP.hpA AI F fb 36%N d m sv
        (wz (ac_gp F)) (wz RATP_A) r st rng ms)
      (MS (arm_regsSAU F fb (wz (Z.of_N src)) (wz (addr! (AddrAUS.f_dsl_step+0x31a4)))
       (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz (fb+800)) (wz (ac_s1 F+112))
       a3 a4 a5 a6 a7 (wz fd) s7 (wz (fb+800)) s9 s10
       (wz (V_A F))
       t3 t4 t5 t6) fr (wz AddrAUS.f_build_mode) fc None mx (seg_rom psegsAUS)).
Definition for_input (d:DS) : Prop :=
  ltac:(let T:=eval hnf in supplied in
    lazymatch T with forall F fb R dx,@?rest F fb R dx => exact (forall F fb R,rest F fb R d) end).

Definition selected (d:DS) : Prop := DescriptorSelection.missing d=false -> for_input d.
End Descriptor.
