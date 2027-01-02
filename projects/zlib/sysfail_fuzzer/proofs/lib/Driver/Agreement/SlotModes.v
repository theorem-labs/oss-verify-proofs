(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzModeTieKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk SlotModeApi SlotModeReads SlotModeWrites.

Lemma modes {rc : runConstT} (resv : list (Z * Z)) sc k : (k < 59)%N ->
  BudKeepD.dT GzModeTieKeepS.TIE (DriverWalk.arm resv sc k) (fun _ => GzModeTieKeepS.TIE).
Proof.
  rewrite <- (N2Nat.id k). generalize (N.to_nat k) as n. intros n H.
  destruct n as [|n]; [apply SlotModeApi.mode_0|].
  destruct n as [|n]; [apply SlotModeApi.mode_1|].
  destruct n as [|n]; [apply SlotModeApi.mode_2|].
  destruct n as [|n]; [apply SlotModeApi.mode_3|].
  destruct n as [|n]; [apply SlotModeApi.mode_4|].
  destruct n as [|n]; [apply SlotModeApi.mode_5|].
  destruct n as [|n]; [apply SlotModeApi.mode_6|].
  destruct n as [|n]; [apply SlotModeApi.mode_7|].
  destruct n as [|n]; [apply SlotModeApi.mode_8|].
  destruct n as [|n]; [apply SlotModeApi.mode_9|].
  destruct n as [|n]; [apply SlotModeApi.mode_10|].
  destruct n as [|n]; [apply SlotModeApi.mode_11|].
  destruct n as [|n]; [apply SlotModeApi.mode_12|].
  destruct n as [|n]; [apply SlotModeApi.mode_13|].
  destruct n as [|n]; [apply SlotModeApi.mode_14|].
  destruct n as [|n]; [apply SlotModeApi.mode_15|].
  destruct n as [|n]; [apply SlotModeApi.mode_16|].
  destruct n as [|n]; [apply SlotModeApi.mode_17|].
  destruct n as [|n]; [apply SlotModeApi.mode_18|].
  destruct n as [|n]; [apply SlotModeApi.mode_19|].
  destruct n as [|n]; [apply SlotModeApi.mode_20|].
  destruct n as [|n]; [apply SlotModeApi.mode_21|].
  destruct n as [|n]; [apply SlotModeApi.mode_22|].
  destruct n as [|n]; [apply SlotModeApi.mode_23|].
  destruct n as [|n]; [apply SlotModeApi.mode_24|].
  destruct n as [|n]; [apply SlotModeApi.mode_25|].
  destruct n as [|n]; [apply SlotModeApi.mode_26|].
  destruct n as [|n]; [apply SlotModeApi.mode_27|].
  destruct n as [|n]; [apply SlotModeApi.mode_28|].
  destruct n as [|n]; [apply SlotModeApi.mode_29|].
  destruct n as [|n]; [apply SlotModeApi.mode_30|].
  destruct n as [|n]; [apply SlotModeApi.mode_31|].
  destruct n as [|n]; [apply SlotModeApi.mode_32|].
  destruct n as [|n]; [apply SlotModeApi.mode_33|].
  destruct n as [|n]; [apply SlotModeApi.mode_34|].
  destruct n as [|n]; [apply SlotModeReads.mode_35|].
  destruct n as [|n]; [apply SlotModeReads.mode_36|].
  destruct n as [|n]; [apply SlotModeReads.mode_37|].
  destruct n as [|n]; [apply SlotModeReads.mode_38|].
  destruct n as [|n]; [apply SlotModeReads.mode_39|].
  destruct n as [|n]; [apply SlotModeReads.mode_40|].
  destruct n as [|n]; [apply SlotModeReads.mode_41|].
  destruct n as [|n]; [apply SlotModeReads.mode_42|].
  destruct n as [|n]; [apply SlotModeReads.mode_43|].
  destruct n as [|n]; [apply SlotModeWrites.mode_44|].
  destruct n as [|n]; [apply SlotModeWrites.mode_45|].
  destruct n as [|n]; [apply SlotModeWrites.mode_46|].
  destruct n as [|n]; [apply SlotModeWrites.mode_47|].
  destruct n as [|n]; [apply SlotModeWrites.mode_48|].
  destruct n as [|n]; [apply SlotModeWrites.mode_49|].
  destruct n as [|n]; [apply SlotModeReads.mode_50|].
  destruct n as [|n]; [apply SlotModeReads.mode_51|].
  destruct n as [|n]; [apply SlotModeReads.mode_52|].
  destruct n as [|n]; [apply SlotModeReads.mode_53|].
  destruct n as [|n]; [apply SlotModeReads.mode_54|].
  destruct n as [|n]; [apply SlotModeWrites.mode_55|].
  destruct n as [|n]; [apply SlotModeWrites.mode_56|].
  destruct n as [|n]; [apply SlotModeWrites.mode_57|].
  destruct n as [|n]; [apply SlotModeApi.mode_58|].
  lia.
Qed.
