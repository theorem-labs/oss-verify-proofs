(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
Open Scope Z_scope.

 
Definition frame_input {P} (d : dstate P zt zobj) :=
  SysState.sys_wf (zt_sys (d_t d)) /\
  Forall ArmSpec.hbytes_ok (d_h d) /\ Forall (fun b => 0 <= b < 256) (d_prog d).

Lemma frame_input_dinv d : SysState.sys_wf (zt_sys (d_t d)) -> ArmSpec.dinv d -> frame_input d.
Proof.
  intros W D. split; [exact W|]. split; [exact (ArmSpec.di_bytes _ D)|].
  exact (VmRep.vw_prog _ (ArmSpec.di_wf _ D)).
Qed.
