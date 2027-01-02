(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UStackTable.
Local Open Scope Z_scope.

Definition ucs (c : gz_callee) : Z :=
  match c with
  | CDeflateInit2_ => 8448
  | CDeflate => 720
  | CDeflateReset => 192
  | CDeflateParams => 1024
  | CDeflateEnd => 8256
  | CInflateEnd => 8256        (* 64 + RFREE_STACK, plain's; U5 *)
  | COpen => 112               (* plain's; U7 *)
  | CClose => 32               (* plain's; U7 *)
  | CLseek => 16               (* plain's; U7 *)
  | CWrite => 16               (* plain's; U7 *)
  | CMalloc => 8192            (* MallocU's RMALLOC_STACK (UMem) *)
  | CFree => 8192              (* MallocU's RFREE_STACK (UMem) *)
  | CSnprintf => 8192          (* plain's (c3's SNP_DEPTH 5936); U6 *)
  | CStrlen => 64              (* plain's; U7 *)
  | CMemcpy => 64              (* UBridgesMem: any *)
  | CMemset => 64              (* UBridgesMem: any *)
  | CStrerror => 64            (* never called under forced_only *)
  | CErrno_location => 64      (* never called under forced_only *)
  end.

Definition uxs (x : gz_xcallee) : Z :=
  match x with
  | XRead => 16                (* the U read walks' Hrs; U7 *)
  | XInflateInit2_ => 8320     (* 128 + RMALLOC_STACK, plain's; U5 *)
  | XInflate => 9216           (* never called: gz_decomp never runs *)
  | XInflateReset => 8224      (* gz_look calls it; 32 + RFREE_STACK (UIReset's STK_RESET) *)
  | XVsnprintf => 8192         (* plain's (c3's VSN_DEPTH 5856); U6 *)
  | XMemmove => 64             (* plain's: any; U6 *)
  | XMemchr => 64
  | XFcntl => 256              (* plain's (GzInst/GzModelsRS gr_xs); gz_open calls fcntl *)
  end.



(** The U harness's gz stack bound at these budgets (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts's GZSB, 4 MiB). *)
Lemma ugzsb : gzio_gz_stack_u ucs uxs <= 4194304.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
