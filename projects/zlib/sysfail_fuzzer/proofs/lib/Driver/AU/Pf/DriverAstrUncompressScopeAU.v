(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressStagingAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrUncompressStagingAU CoreCallsAU UncompressArmAU UncompressWalkAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Arm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressArmAU.
Module Stage := DriverAstrUncompressStagingAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation segs := psegsAUS.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.UncompressWalkAU.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Section Scope.
Context {rc : runConstT}.
Lemma close resv F fb R d s m m' c sv cl :
  Arm.ctx02 resv F fb sv -> cells_size cl=40%nat ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl (Stage.shadows (Z_to_bv 8 0)) ->
  munch (Stage.shadow_writes (shadow_of fb)) m m' -> wmono segs m m' -> mem_inv segs m' ->
  rw_cells segs m' (shadow_of fb+44) [C1 (Z_to_bv 8 (-8))] ->
  rw_cells segs m' (shadow_of fb+48) [C1 (Z_to_bv 8 (-8))] ->
  Arm.st02 LR HP AI F fb R d s m' sv /\ presFA AI (arm_ctxA F fb) (winArmSAU F fb) m m'.
Proof.
  intros (ctx & top & fake & saves & _) size slot changed mono mi first last.
  pose proof slot as (_ & inv & _ & _ & _ & before).
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F fb R d s m c inv) as aligned.
  assert (span : LK.slot_okA 352 (Z.of_nat (cells_size cl)) 44 5)
    by (rewrite size;vm_compute;intuition congruence).
  destruct (LK.arm_slot_shA LR HP AI ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
    ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame) ltac:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame)
    ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
    ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
    F fb R d s m m' c sv 352 44 cl (Stage.shadows (Z_to_bv 8 0)) (Stage.shadows (Z_to_bv 8 (-8)))
    ctx top fake aligned saves span slot
    ltac:(eapply (munch_weaken (Stage.shadow_writes (shadow_of fb)));[unfold sub_fp,Stage.shadow_writes;cbn [outside Stage.shadows length];intuition lia|exact changed])
    mono mi (Stage.length_shadows _ _ _ _ _ before changed mono first last) eq_refl) as (closed & preserved).
  destruct (LK.arm_slot_closeA LR HP AI F fb R d s m' c sv 352 44 cl 5 span closed) as (fp & inv' & frame & redzones).
  split;[split;[exact fp|split;[exists c;exact inv'|exact (conj frame redzones)]]|exact preserved].
Qed.
Lemma exit_arm resv F fb R0 R d0 d s m0 m c sv cl result encoded ticks
    rcw ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 s11 t3 t4 t5 t6 fr fc :
  Arm.ctx02 resv F fb sv -> cells_size cl=40%nat ->
  LK.arm_slotA LR HP AI F fb R d s m c sv 352 44 cl (Stage.shadows (Z_to_bv 8 0)) ->
  fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m ->
  Arm.room02 d0 ticks d -> 0<=ticks<=64 -> frm0 fc -> 0<=encoded<2^64 ->
  Z.b2z (0 <? encoded)=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ result ->
  evtF segs R (fun ms' => fpk (ac_L F) R0 R /\ arm_postSAU LR HP AI F fb 2%N d0 m0 sv
    (wz (ac_gp F)) (wz RATP_A) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ result,d) s R ms')
    (MS (arm_regsSAU F fb rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s6 s7 (wz encoded) s9 s10 s11 t3 t4 t5 t6) fr (wz Walk.SA2_TAIL) fc None m (seg_rom segs)).
Proof.
  intros context size slot grown preserved room bound rounding erange rc_ok.
  pose proof context as (_ & _ & fake & _).
  destruct (LK.arm_slot_cellsA LR HP AI F fb R d s m c sv _ _ _ _ slot) as (fp & inv & mi & _ & _ & sh).
  pose proof (LK.arm_slot_numA fb fake) as (_ & _ & lower & upper).
  destruct (LK.arm_slot_rngA LR HP AI F fb R d s m c 352 40 44 5 ltac:(vm_compute; intuition congruence) fp inv) as (_ & sr).
  set (sb := shadow_of fb) in *.
  change (rw_cells segs m (sb+44) ([C1 (Z_to_bv 8 0)] ++
    [C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14))] ++ [C1 (Z_to_bv 8 0)])) in sh.
  apply (proj1 (rw_cells_app _ _ _ [_] _)) in sh as [first sh].
  apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in sh as [_ last].
  replace (sb+44+Z.of_nat (cells_size [C1 (Z_to_bv 8 0)])+
    Z.of_nat (cells_size [C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14));C1 (Z_to_bv 8 (-14))])) with (sb+48)
    in last by (cbn [csize cells_size];lia).
  unfold arm_regsSAU.
  eapply (Walk.sa2_s12 _ R encoded m fr fc);[exact erange|].
  eapply (Walk.sa2_s13 _ R sb (Z_to_bv 8 0) (Z_to_bv 8 0) m fr fc);
    [lia|lia|exact mi|exact first|exact last|eapply rng_sub;[exact sr|lia|lia]|eapply rng_sub;[exact sr|lia|lia]|].
  intros m' changes mono mi' red1 red2 y10. apply evtF_done.
  destruct (close resv F fb R d s m m' c sv cl context size slot changes mono mi' red1 red2)
    as ((_ & inv' & (lo & mid & frame) & shadows) & kept).
  cbv beta. rewrite rc_ok. split;[exact grown|]. unfold arm_postSAU.
  exists ra,t0,t1,t2,y10,a1,a2,a3,a4,a5,a6,a7,s6,s7,(wz encoded),s9,s10,s11,t3,t4,t5,t6,fr,fc,m',lo,mid.
  split;[reflexivity|]. split;[exact rounding|]. split;[apply Arm.rc_range02|].
  split;[exact inv'|]. split;[exact frame|]. split;[exact shadows|]. split.
  - exact (Arm.presFA_trans02 AI _ _ _ _ _ preserved kept).
  - destruct room as (_ & _ & mf & _). exact (Arm.mf_arm_frame02 ticks d0 d mf bound).
Qed.
End Scope.
