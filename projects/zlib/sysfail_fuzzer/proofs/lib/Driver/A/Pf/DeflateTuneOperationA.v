(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Operation5 SA_A05_proof_0 SA_A05_proof_4 SA_A05_walk_0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require WantDefRunA WantResultA DriverCloseSiteA DriverOperationsA DriverRuntimeKitA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Theorem want_def {rc:runConstT} resv (native:DriverCloseSiteA.close_spec resv) :
  SA_A05_proof_4.want_def_with resv LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AInstanceFSA.AI_SA
   (fun m=>kill_stmtSA.LOCALE_OK_SA m /\ DriverRuntimeKitA.kit m).
Proof.
  intros F FB R d s m c sv t0 t1 t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc
    (ctx & top & fake & len & reserved) (fp & inv & (lo & mid & frame) & fk) (room & gz & _ & di) bits (_ & kit) f0.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX, ARM_NOTES_MAX in space.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (WantDefRunA.call F FB R d s m c (wz SA_A05_walk_0.SA5_RET_WD) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz (V_A F)) (wz 2)
       (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6 fr fc lo mid sv resv native a2 a3 a4 a5 a6 a7);
       first [exact ctx|exact top|exact fake|exact len|exact fp|exact reserved|exact inv|exact frame|exact fk|exact kit|exact di|exact prog|exact f0|lia].
  - intros [w d'] s' R' ms' (grown & pv & cc & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
       f0' & fp' & inv' & frame' & fk' & pres & di' & mf & h).
    unfold SA_A05_proof_0.wd_post05. split;[exact grown|]. exists pv,fc',m',cc. split.
    { unfold SA_A05_proof_0.ret05, WantResultA.returned. rewrite (MState.ret_pc_even SA_A05_walk_0.SA5_RET_WD) by (vm_compute;intuition congruence).
      exists (wz SA_A05_walk_0.SA5_RET_WD),y5,y6,y7,y11,y12,y13,y14,y15,y16,y17,y28,y29,y30,y31,fr'. reflexivity. }
    split;[exact f0'|]. split;[unfold SA_A05_proof_0.state05;split;[exact fp'|];split;[exact inv'|];split;[now exists lo,mid|exact fk']|].
    split;[exact pres|]. split;[unfold SA_A05_proof_0.room05;repeat first [assumption|split;[assumption|]]|exact h].
Qed.
Theorem operation_5 {rc:runConstT} resv : DriverCloseSiteA.close_spec resv -> DriverOperationsA.operation resv 5%N.
Proof. intro close;apply Operation5.operation_5_with_runtime;now apply want_def. Qed.
