(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 78eb645ea5dcd67a7ec522f3995af9ce *)
                                                  
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SFModel
  ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Printf_lib.
(* gzio c3: the DBL arm widens the double with __extenddftf2 (submission 13's proof, bridged) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.F_extenddftf2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Common.SoftFloat.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition pop_arg_entry := 0x27d70%Z.
Definition T_PTR := 9%Z. Definition T_INT := 10%Z. Definition T_UINT := 11%Z. Definition T_SIZET := 20%Z.
Definition T_DBL := 25%Z.


Definition pop_arg_lo (ty : Z) (slot : word) : word :=
  if (ty =? T_INT)%Z then sx32 slot
  else if (ty =? T_UINT)%Z then zx32 slot
  else if (ty =? T_DBL)%Z then Z_to_bv 64 (SoftFloat.lo64 (SoftFloat.f128_of_d (bv_unsigned slot)))
  else slot.
Definition pop_arg_hi (ty : Z) (slot y : word) : word :=
  if (ty =? T_DBL)%Z then Z_to_bv 64 (SoftFloat.hi64 (SoftFloat.f128_of_d (bv_unsigned slot))) else y.


Lemma firstn4_le8 : forall w : word, firstn 4 (le8 w) = le4 w.
Proof. intros w. reflexivity. Qed.




Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.

