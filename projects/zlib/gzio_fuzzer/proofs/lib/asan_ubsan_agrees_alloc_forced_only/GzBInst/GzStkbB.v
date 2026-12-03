(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface Zlib_iface Z_defl_iface Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzStackB GzCalleeTabB.
Local Open Scope Z_scope.

(** Each callee outside [gz_callee]: the largest callee budget. *)
Definition xsA (_ : gz_xcA) : Z := ZA_STACK.

Lemma gA_stkb_table : forall fn, 0 <= gstkA cstackA xsA fn /\ gstkA cstackA xsA fn + 368 <= FUZZ_STACK_GZ.
Proof.
  intros fn. split; [apply gstkA_nonneg|].
  assert (U : gstkA cstackA xsA fn <= ZA_STACK + 1184).
  { eapply gstkA_ub;
      first [ (unfold ZA_STACK; lia)
            | (unfold RT_STACK, ZA_STACK; lia)
            | (intros c; destruct c; cbn [cstackA];
               unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, ZA_DR_STACK, ZA_STACK, RT_STACK; lia)
            | (intros x; unfold xsA; lia) ]. }
  unfold FUZZ_STACK_GZ, ZA_STACK in *. lia.
Qed.
