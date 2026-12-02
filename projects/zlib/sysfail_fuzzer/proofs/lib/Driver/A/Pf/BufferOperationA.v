(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require Import OperationBindA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferSlotsA BufferHandleA BufferReadA BufferNoteA.

Definition buffer_call {rc : runConstT} resv : Prop :=
  ltac:(let T := type of (BufferSlotsA.body resv) in BufferSlotsA.premise 5%nat T).

Lemma buffer_operation_of_call {rc : runConstT} resv : buffer_call resv -> operation resv 37%N.
Proof.
  intros GB. unfold operation. apply ArmStmtSA.arm_stmtSAx_of. apply (BufferSlotsA.body resv).
  - apply FrameAlignment.A.arm_frame_aligned.
  - reflexivity.
  - apply BufferHandleA.get_handle.
  - apply BufferReadA.choice_read.
  - apply BufferReadA.sizes_table.
  - exact GB.
  - apply BufferHandleA.error_call.
  - apply BufferNoteA.buffer_note.
  - apply BufferSlotsA.open_slot.
  - apply BufferSlotsA.slot_cells.
  - apply BufferSlotsA.store_shadow.
  - apply BufferSlotsA.store_local.
  - apply BufferSlotsA.close_slot.
Qed.
