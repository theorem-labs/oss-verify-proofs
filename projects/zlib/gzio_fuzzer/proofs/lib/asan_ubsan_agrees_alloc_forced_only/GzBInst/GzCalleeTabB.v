(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface Zlib_iface Z_defl_iface Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_ParStmt.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition cstackA (c : gz_callee) : Z :=
  match c with
  | CDeflate => ZA_DEFL_STACK
  | CDeflateParams => ZA_DPARAMS_STACK
  | CDeflateInit2_ => ZA_STACK
  | CDeflateReset => ZA_DR_STACK
  | CDeflateEnd => ZA_STACK
  | CInflateEnd => 64 + RT_STACK
  | _ => RT_STACK
  end.

Definition cfkA (c : gz_callee) : nat :=
  match c with
  | CDeflate | CDeflateParams | CDeflateInit2_ | CDeflateReset | CDeflateEnd => ZA_FRAMES
  | _ => 0%nat
  end.

Lemma cstackA_nonneg : forall c, 0 <= cstackA c.
Proof.
  intros c. destruct c; cbn [cstackA]; unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, ZA_STACK, ZA_DR_STACK, RT_STACK; lia.
Qed.

Lemma cstackA_rt : forall c, RT_STACK <= cstackA c.
Proof.
  intros c. destruct c; cbn [cstackA]; unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, ZA_STACK, ZA_DR_STACK, RT_STACK; lia.
Qed.

(** GzBInst/GzDeflB's STK / STKP / FK / FKP at this table *)




(** deflateInit2_'s and deflateReset's budgets (WA_DInit2c's za_envG, WA_DReset) *)



(** snprintf's (GzC3A/ISnBr's [Hstk]: [ISN_DEPTH + 64 <= cstack_of CSnprintf], 8224 bytes) *)
