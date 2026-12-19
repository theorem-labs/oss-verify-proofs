(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.

Definition covered W : region := fun a => ~ outside W (bv_unsigned a).

Lemma preserve W m n : munch W m n -> modifies (covered W) m n.
Proof.
  intros H a Out. destruct (decide (n a = m a)) as [E|E]; [exact E|].
  exfalso. apply Out. intro O. exact (E (H a O)).
Qed.
