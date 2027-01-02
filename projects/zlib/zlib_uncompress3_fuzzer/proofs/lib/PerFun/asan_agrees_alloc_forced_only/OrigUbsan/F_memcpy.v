(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_memcpy.v (lines 1-466), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 12 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/Step.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: memcpy's contract comes from the walk that all builds share; the text after these
   lines is now that of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_memcpy.v, sha256
   f3c5033590f6f3a51a226e19e376b8c28775beb44be1b1ffa1d2b3dd4a47133e,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_memcpy.v, SHA-256
   498611c8effc8350e9fa2cc964b2886bc718e25dcdac80d30ce6794b201fd5a2; asan_agrees_alloc_forced_only/PlainUT/F_memcpy.v
   for the UBSan program without the zlib patch: its image, the names and addresses of its functions and data; names of
   files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigUbsan/F_memcpy.v, SHA-256
   b63db1a9cdf8ed51462e37ae319b0ae99bc2d66f20ec1bfef0d61704895a98f4; with the module paths of this target. *)
(* The text of asan_agrees_alloc_forced_only/PlainUT/F_memcpy.v
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac Arr
  MemAnd3More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac Arr
  MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SharedWalkLemmas.
Import SharedWalkLemmas.STRW_tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require Import
  PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More MemcpyShared
  SymPlainAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Definition memcpy_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at psegs m' (bv_unsigned a1) src.

Lemma memcpy_code_P : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.OrigUbsan.s_memcpy
  P9CodeAnd13More.MemcpySharedCode.memcpy_items.
Proof. apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Lemma memcpy_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
  t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at psegs m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells psegs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  mem_inv psegs m ->
  evt psegs (memcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.OrigUbsan.s_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST SEP MI.
  apply (StepFAndExecF.ExecF.evtF_evt psegs SymPlainAnd3More.SymPlain.allF).
  pose proof (bytes_at_bound _ _ _ _ SRC) as B1.
  pose proof (rw_cells_bound _ _ _ _ DST) as B2. cbn [cells_size csize Nat.add] in B2.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. cbn in R.
  assert (RS : StepFAndExecF.ExecF.rng SymPlainAnd3More.SymPlain.allF (bv_unsigned a1) (bv_unsigned a2)) by (apply
    SymPlainAnd3More.SymPlain.rng_allF; lia).
  assert (RD : StepFAndExecF.ExecF.rng SymPlainAnd3More.SymPlain.allF (bv_unsigned a0) (bv_unsigned a2)) by (apply
    SymPlainAnd3More.SymPlain.rng_allF; lia).
  exact (MemcpyShared.memcpy_spec psegs Symbols.OrigUbsan.s_memcpy (proj1 memcpy_code_P) (proj2 memcpy_code_P)
    SymPlainAnd3More.SymPlain.allF ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
      t4 t5 t6
    F fc m src junk SRC LEN DST SEP MI RS RD).
Qed.
