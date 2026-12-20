(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFread Require Combined.
From Stdlib Require Import List ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrScopedOperationAU DriverAstrFreadOperationAU DriverAstrFreadDriverAU DriverAstrFreadRequestsAU GzipGetcInvokeAU.
Local Open Scope Z_scope.

Section Operation.
Context {rc:runConstT} (resv:list (Z*Z)).

Definition accepted g := gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g.

Theorem from_selected_file
    (calls:DriverAstrFreadOperationAU.live_when resv
      (fun F d m g=>SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\
        DriverAstrFreadOperationAU.read_runtime resv F d m g /\ accepted g)) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 40%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 t3 t4 t5 t6 fr fc m ok top block fp mem len (frame & _ & _) fake inv
    (room & eof & fresh) bits reserved gp0 tp0 form cap (gzip & absent) kit.
  eapply (DriverAstrFreadOperationAU.for_handles_file resv SysAbsentOk.sys_absent_ok accepted calls);
    first [eassumption|idtac].
  split;[exact gzip|]. split;[exact absent|]. intros i g _ found mode.
  exact (conj (eof i g found mode) (proj1 (fresh i g found mode))).
Qed.

Theorem from_selected
    (calls:DriverAstrFreadOperationAU.live_when resv
      (fun F d m g=>DriverAstrFreadOperationAU.read_runtime resv F d m g /\ accepted g)) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 40%N.
Proof.
  apply from_selected_file. unfold DriverAstrFreadOperationAU.live_when in *. intros until fc. intros.
  eapply calls;first [eassumption|tauto].
Qed.

Definition ready F d m g := SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\
  DriverAstrFreadOperationAU.read_runtime resv F d m g /\ accepted g.

Theorem from_active_file
    (calls:DriverAstrFreadDriverAU.callee_when resv (fun F d m g size items=>
      ready F d m g /\ DriverAstrFreadRequestsAU.active g size items)) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 40%N.
Proof.
  apply from_selected_file,DriverAstrFreadDriverAU.site_when.
  - intros F FB d m mx g writes shadow [file [run tag]]. split;[exact file|]. split;[|exact tag].
    eapply DriverAstrFreadOperationAU.read_runtime_kept;eassumption.
  - apply GzipFread.Combined.lift, DriverAstrFreadRequestsAU.active_when;exact calls.
Qed.

Theorem from_active
    (calls:DriverAstrFreadDriverAU.callee_when resv (fun F d m g size items=>
      (DriverAstrFreadOperationAU.read_runtime resv F d m g /\ accepted g) /\
      DriverAstrFreadRequestsAU.active g size items)) :
  DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots 40%N.
Proof.
  apply from_selected,DriverAstrFreadDriverAU.site_when.
  - intros F FB d m mx g writes shadow [run tag]. split;[|exact tag].
    eapply DriverAstrFreadOperationAU.read_runtime_kept;eassumption.
  - apply GzipFread.Combined.lift, DriverAstrFreadRequestsAU.active_when;exact calls.
Qed.
End Operation.
