(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzBoundS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Spec.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Definition next (d : DS) := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d).

Definition room (d0 : DS) (k : Z) (d : DS) :=
  (ArmSpecSA.arm_room d0 /\ 0 < zlength (d_prog d0)) /\
  (1 <= d_steps d0 /\ (forall i g, (i < 16)%N ->
    h_p (nthN i (d_h d0) h_empty) = Some (ZO_gz g) ->
    GzBoundS.gz_runU (d_steps d0 - 1) g)) /\
  ArmKitPA.mfSA k d0 d /\ ArmSpecSA.dinv d.

Definition selected (d : DS) (c : vmc) (i : N) (e : handle zobj) (p : Z) :=
  0 < p < 2^64 /\ (i < 16)%N /\ nthN i (d_h d) h_empty = e /\
  (exists g, h_p e = Some (ZO_gz g)) /\ nthN i (ShadowGzipHandle.pointers c) 0 = p.

Definition filed (d : DS) (c : vmc) (i : N) (g : gzst) (p : Z) :=
  0 < p < 2^64 /\ (i < 16)%N /\
  h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) /\ nthN i (ShadowGzipHandle.pointers c) 0 = p.

Definition line segs io m (out : option (list Z)) := match out with
  | None => True
  | Some raw => In 0 raw /\ Forall (fun b => 0 <= b < 256) raw /\ zlength raw <= 32768 /\
      bytes_at segs m io (to_bytes raw)
  end.

Definition run {rc : runConstT} resv len g :=
  ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0
    (Spec.model (Spec.read g len) GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)).
