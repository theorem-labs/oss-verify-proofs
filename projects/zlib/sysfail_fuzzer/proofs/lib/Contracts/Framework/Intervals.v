(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.

Definition changed (W : list ivl) : region := fun x => ~ outside W (bv_unsigned x).
Definition preserved W := Footprint.preserves (changed W).

Lemma stable W x : ~ ~ outside W x -> outside W x.
Proof.
  induction W as [|[a b] tail IH]; cbn [outside]; [tauto|].
  intros H. split; [tauto|]. apply IH. tauto.
Qed.

Lemma lift {W m n} : munch W m n -> preserved W m n.
Proof. intros H. apply Footprint.lift. intros x N. exact (H x (stable _ _ N)). Qed.

Lemma read {W m n} : preserved W m n -> munch W m n.
Proof. intros H x O. exact (Footprint.outside _ _ _ H x (fun N => N O)). Qed.
