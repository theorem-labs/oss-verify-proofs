(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_DEFLATE_PARAMS : Z := 0x1fef8.
Definition UP_CHECK : Z := 0x1ff1c.
Definition UP_BODY : Z := 0x1ff78.
Definition UP_EPI : Z := 0x1ff54.
Definition UP_SLIDE_RA : Z := 0x1f798.
Definition UP_DEFL_RA : Z := 0x20068.
Definition UP_MEMSET_RA : Z := 0x1f86c.
Definition UP_TRAP : Z := 0x2015c.

(** the saved registers at sp+8 .. sp+56, with the unwritten slot at sp+0 *)
Definition parU_frame (j0 : list byte) (s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j0; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
