(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Cells Frame FP MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CompressCallerAU CoreCallsAU UncompressArmAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
Module Caller := CompressCallerAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Section Scope.
Context {rc:runConstT}.
Lemma exit_arm resv F fb R0 R d0 d s m0 m c sv cl result ticks (kept:bool)
    ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s8 s10 s11 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> cells_size cl=8%nat ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 320 40 cl [Z_to_bv 8 0] ->
  fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Arm.room02 d0 ticks d -> 0<=ticks<=64 -> frm0 fc -> -2^31<=result<2^31 ->
  evtF segs R (fun ms' => fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F fb 1%N d0 m0 sv
    (wz (ac_gp F)) (wz RATP_A) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ result,d) s R ms')
    (MS (arm_regsSAU F fb (wz (fb+320)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 (wz result) s8 (wz Caller.output_base) s10 s11 t3 t4 t5 t6) fr (wz (if kept then Caller.returned_keep else Caller.result_test)) fc None m (seg_rom segs)).
Proof.
  intros (ctx & top & fake & saves & _) size slot grown preserved room bound rounding signed.
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv _ _ _ _ slot) as (fp & inv & mi & _ & _ & sh).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  pose proof (LK.arm_slot_numA fb fake) as (_ & _ & lower & upper).
  assert (span : LK.slot_okA 320 (Z.of_nat (cells_size cl)) 40 1) by (rewrite size;vm_compute;intuition congruence).
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 320 8 40 1 ltac:(now rewrite size in span) fp inv) as (_ & shadow_rng).
  unfold arm_regsSAU. eapply Caller.finish with (ret:=result) (shadow:=shadow_of fb) (old:=Z_to_bv 8 0);
    [exact signed|reflexivity|lia|lia|exact mi|exact sh|exact shadow_rng|].
  intros m' changes mono mi' red. apply evtF_done.
  destruct (LK.arm_slot_shA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
      ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell)
      F fb R d s m m' c sv 320 40 cl [Z_to_bv 8 0] [Z_to_bv 8 (-8)]
      ctx top fake aligned saves span slot
      ltac:(change (munch [(shadow_of fb+40,shadow_of fb+40+1)] m m');replace (shadow_of fb+40+1) with (shadow_of fb+41) by lia;exact changes)
      mono mi' red eq_refl) as (closed & keep).
  destruct (LK.arm_slot_closeA LR HP AI F fb R d s m' c sv 320 40 cl 1 span closed) as (_ & inv' & (lo & mid & frame) & redzones).
  split;[exact grown|]. unfold arm_postSAU.
  exists ra,t0,t1,t2,(wz (-8)),a1,a2,a3,a4,a5,a6,a7,s6,(wz result),s8,(wz Caller.output_base),s10,s11,t3,t4,t5,t6,fr,fc,m',lo,mid.
  split;[reflexivity|]. split;[exact rounding|]. split;[apply Arm.rc_range02|].
  split;[exists c;exact inv'|]. split;[exact frame|]. split;[exact redzones|]. split.
  - exact (Arm.presFA_trans02 AI _ _ _ _ _ preserved keep).
  - destruct room as (_ & _ & mf & _). exact (Arm.mf_arm_frame02 ticks d0 d mf bound).
Qed.
End Scope.
