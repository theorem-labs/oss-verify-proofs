(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Spec.LBC.LB_Alloc2 — the count-based LB copy's interface, closed (pc-inflate,           ;           s1;
      unit-d        shapes 1-6). NEW. Live's LB_Alloc is untouched.

    raw_malloc_LQ2 is raw_malloc_L2 at live's malloc_core_fq_proof, so neither statement has a premise left beyond
    unit-d's shapes. The Checks below pin the exported forms. *)

From Stdlib Require Import ZArith List Permutation Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.MSafe ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.Spec.LB_Logic Core.Spec.LB_Inv
  Core.Spec.LB_StmtA Core.Spec.LB_Raw Core.Spec.LB_Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog
  ubsan_halts.Spec.KInv Core.Spec.LB_WMalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Export Core.Spec.LBC.Unforced2
  Core.Spec.LBC.LB_KCount2 Core.Spec.LBC.LB_Raw2 Core.Spec.LBC.LB_Init2.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section WithCeiling. Context {CE__ : Ceiling}.

Definition raw_malloc_LQ2 := raw_malloc_L2 malloc_core_fq_proof.
Definition raw_free_LQ2 := raw_free_L2.

Check (raw_malloc_LQ2 : forall X P n, 0 <= n ->
  mspecL LBUDGET2 (fun s mo => QI2 X P s mo /\ ROOMX X P n /\ PHI P + R63X X + bigb n <= LBUDGET2) (raw_malloc n)
         (fun r s mo => match r with
                        | Some p => QI2 ((p, n) :: X) P s mo /\ n < 2 ^ 63
                        | None => QI2 X P s mo
                        end)).
Check (raw_free_LQ2 : forall X P p n, mspecL LBUDGET2 (QI2 ((p, n) :: X) P) (raw_free p) (fun _ => QI2 X P)).
Check (QI2_perm : forall X Y P s mo, Permutation X Y -> QI2 X P s mo -> QI2 Y P s mo).
Check (QI2_fds : forall X P s mo mo', QI2 X P s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None ->
  m_kernel mo' = m_kernel mo -> QI2 X P s mo').
Check (QI2_other : forall X P s s' mo, QI2 X P s mo -> ps_m s' = ps_m s -> ps_brk s' = ps_brk s -> QI2 X P s' mo).
Check (QI2_minv : forall X P s mo, QI2 X P s mo -> minv mo /\ m_halted mo = None).

Lemma LBUDGET2_val : LBUDGET2 = 2 ^ 33. Proof. reflexivity. Qed.
Lemma LIM2_le_2p34 : LIM2 <= 2 ^ 34. Proof. unfold LIM2, KLIM2,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.Unforced.SMALLREQ. lia. Qed.

End WithCeiling.
