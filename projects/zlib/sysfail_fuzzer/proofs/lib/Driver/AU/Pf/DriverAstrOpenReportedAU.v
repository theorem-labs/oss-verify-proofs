(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOpenFrameAU DriverAstrOpenOutcomeAU DriverAstrRepAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP Step RunConst Arr Cells Mem AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA DriverCloseSiteA ArmFrameKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenCarryAU GzipOpenPrintAU GzipOpenOutcomeAU GzipOpenReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Definition vm_register (F:actxA) (s11:word) : Prop := s11=wz (V_A F).
Section Printed.
Context {rc:runConstT} (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
Lemma finish fd F fb R0 R d0 d m0 m sv cl ticks r rw n p nb line
    src s6 s7 s8 s9 s10 s11 v sx Rx ms :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) -> fb mod 64=0 -> length sv=13%nat -> cells_size cl=16%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R -> presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m -> mfSA ticks d0 d -> arm_roomA d0 -> 0<=ticks<=48 ->
  GzipOpenCarryAU.pointer r p -> n=(if rw=?0 then GZ_R else rw) -> 0<=rw<=2 -> (match r with None=>True|Some g=>gzopen_siteOSU_proof.opened_shapeG g end) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> vm_register F s11 ->
  rw_cells psegsAUS m (ac_s1 F+GzipOpenOutcomeAU.rw_off fd) [C4 (wz rw)] ->
  GzipOpenPrintAU.printed F fb R (DriverAstrOpenFrameAU.view r n p nb) d m sv (GzipOpenReleaseAU.index fd) cl (wz (GzipOpenOutcomeAU.note_ret fd))
    (if fd then src else wz p) s6 (if fd then wz p else s7) s8 s9 s10 s11 line v sx Rx ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA Rx (GzipOpenOutcomeAU.action resv r rw (snd v)) sx (fun result st rng my=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 rng /\
    arm_postSAU DriverAstrRepAU.rep HP AI F fb (if fd then 36%N else 35%N) d0 m0 sv (wz (ac_gp F)) (wz RATP_A) result st rng my) ms.
Proof.
  intros ok stack fake align saves size grown before model room bound pointer file rw_ok shape kit reserved vm word.
  intros (mx & cx & fr & fc & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & -> & frm & note & slot & grow & pres & high & frame & di).
  assert (lands:ret_pc (wz (GzipOpenOutcomeAU.note_ret fd))=wz (GzipOpenOutcomeAU.note_ret fd)) by (destruct fd;apply bv_eq;vm_compute;reflexivity).
  rewrite lands. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ grown grow) as all_rng.
  assert (full:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 mx).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact before|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres];intros x loc;now right. }
  pose proof (mf_transA ticks 1 d0 d _ model frame ltac:(lia) ltac:(lia)) as budget.
  assert (off:0<=GzipOpenOutcomeAU.rw_off fd<=112) by (destruct fd;cbn [GzipOpenOutcomeAU.rw_off];lia).
  pose proof (GzipOpenCarryAU.rw_word F m mx (GzipOpenOutcomeAU.rw_off fd) rw ok stack off word high) as word'.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_cellsA (DriverAstrOpenFrameAU.view r n p nb) HP AI _ _ _ _ _ _ _ _ _ _ _ _ slot) as (fp & _).
  pose proof (GzipOpenCarryAU.runtime F fb sv (GzipOpenReleaseAU.index fd) cl _ Rx _ sx m mx cx _ kit pres slot) as kit'.
  pose proof fp as (available & _). pose proof ok as (_ & _ & depth & _ & _ & _ & _ & top & _).
  assert (range:rng Rx (ac_s1 F+GzipOpenOutcomeAU.rw_off fd) 4).
  { eapply rng_sub;[exact available|unfold SAU_DS_FRAME,ARM_STACK_A in *;lia|unfold SAU_DS_FRAME in *;lia]. }
  pose proof room as ((_ & alloc & out) & prog). pose proof (mf_alloc_nA _ _ _ budget) as an.
  assert (cap:d_alloc_n (snd v)+GzCloseM.GZCLOSE_TICKS_S<2^31) by (unfold ARM_TICKS_MAX,GzCloseM.GZCLOSE_TICKS_S in *;lia).
  rewrite <-(mf_progA _ _ _ budget) in prog. destruct r as [g|].
  - eapply (DriverAstrOpenOutcomeAU.grant resv fd F fb R0 Rx d0 (snd v) m0 mx sx cx sv cl (ticks+1) ok stack fake align saves size all_rng full budget
      (wz (GzipOpenOutcomeAU.note_ret fd)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 src s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc native g rw n p nb).
    all: first [eassumption|lia].
  - cbn [GzipOpenCarryAU.pointer] in pointer;subst p. eapply (DriverAstrOpenOutcomeAU.null resv fd F fb R0 Rx d0 (snd v) m0 mx sx cx sv cl (ticks+1)
      ok stack fake align saves size all_rng full budget (wz (GzipOpenOutcomeAU.note_ret fd)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      src s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc rw);first [eassumption|lia].
Qed.
End Printed.
