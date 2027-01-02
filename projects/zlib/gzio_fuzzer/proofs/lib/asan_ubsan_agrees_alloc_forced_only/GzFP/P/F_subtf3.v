(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_subtf3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 46 lines of code is new or changed and 2 lines of the source are left out. *)
(* reloc-zl14g5 ec574b1a30434331392155247ce4c8f4 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (inv3) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas SFW_add_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import F_fe_getround F_addtf3_A F_addtf3_E.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition subtf3_entry := 0x2a3cc%Z.

Lemma land_shl64_low : forall h l, (0 <= l < 2^64)%Z -> Z.land (Z.shiftl h 64) l = 0%Z.
Proof.
  intros h l Hl. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases i 64).
  - rewrite Z.shiftl_spec_low by lia. reflexivity.
  - replace (Z.testbit l i) with false; [apply Bool.andb_false_r|].
    symmetry. destruct (Z.eq_dec l 0) as [->|]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64%Z; [apply Z.log2_lt_pow2; lia|lia].
Qed.

Lemma f128_sub_split : forall aLo aHi bLo bHi,
  (0 <= bLo < 2^64)%Z -> (0 <= bHi < 2^64)%Z ->
  f128_sub (aLo + 2^64 * aHi) (bLo + 2^64 * bHi) = f128_add (aLo + 2^64 * aHi) (bLo + 2^64 * Z.lxor bHi 9223372036854775808).
Proof.
  intros aLo aHi bLo bHi Hl Hh. unfold f128_sub. rewrite lo64_words, hi64_words by lia.
  unfold mk128, SIGN64. rewrite Z.lor_comm, lor_disjoint_add.
  - rewrite Z.shiftl_mul_pow2 by lia. f_equal. lia.
  - rewrite Z.land_comm. apply land_shl64_low. lia.
Qed.

Lemma subtf3_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  stk psegs m (bv_unsigned sp - 48) (bv_unsigned sp) ->
  mem_inv psegs m ->
  frm0 fc ->
  evt psegs (addtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
               (f128_sub (bv_unsigned a0 + 2^64 * bv_unsigned a1) (bv_unsigned a2 + 2^64 * bv_unsigned a3)) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2a3cc) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ST MI FRM. pose_word_ranges.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  rewrite f128_sub_split by lia.
  do 4 zstep.
  eapply evt_mono; [ eapply addtf3_spec; eassumption | ].
  intros ms' PO. unfold addtf3_post in *.
  rewrite (inr64_unsigned_lit (Z.lxor (bv_unsigned a3) 9223372036854775808)) in PO by zrange.
  exact PO.
Qed.
