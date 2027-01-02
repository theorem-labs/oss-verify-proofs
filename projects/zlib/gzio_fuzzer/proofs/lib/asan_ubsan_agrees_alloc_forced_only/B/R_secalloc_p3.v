(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_secalloc_p3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 1 of its 54 lines of code is new or changed and 64 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_cache_defs. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_secalloc_math.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope bv_scope.
Notation mem := (word -> option byte).

Section CLZ.
Variables (ra sp gp tp t0 t1 t2 s0 a0 a3 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Variables (m : mem) (w : word) (k nres : Z) (Q : machine_state -> Prop).
Hypothesis NR : rw_cells bsegs m 845704 [C8 (Z_to_bv 64 nres)].
Hypothesis Hk : (0 <= k < 64)%Z.
Hypothesis Hx : (2 ^ k <= bv_unsigned w < 2 ^ (k + 1))%Z.
Hypothesis K : forall (a1 a2 a5 a6 : word),
  evt bsegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 845656) a0 a1 a2 a3 (Z_to_bv 64 nres) a5 a6 a7 w
             (Z_to_bv 64 (63 - k)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x3b684) fc None m (seg_rom bsegs)).

Lemma clz_block : forall a1 a2 a4 a5 a6 s3,
  evt bsegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 845656) a0 a1 a2 a3 a4 a5 a6 a7 w s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (Z_to_bv 64 0x3b5dc) fc None m (seg_rom bsegs)).
Proof using NR Hk Hx K.
  intros.
  do 5 zstep.
  remember (Z_to_bv 64 (Z.lor (bv_unsigned w) (bv_unsigned w ≫ 1))) as w1 eqn:E1.
  do 5 zstep.
  remember (Z_to_bv 64 (Z.lor (bv_unsigned w1) (bv_unsigned w1 ≫ 2))) as w2 eqn:E2.
  do 8 zstep.
  remember (Z_to_bv 64 (Z.lor (bv_unsigned w2) (bv_unsigned w2 ≫ 4))) as w3 eqn:E3.
  do 2 zstep.
  remember (Z_to_bv 64 (Z.lor (bv_unsigned w3) (bv_unsigned w3 ≫ 8))) as w4 eqn:E4.
  do 2 zstep.
  remember (Z_to_bv 64 (Z.lor (bv_unsigned w4) (bv_unsigned w4 ≫ 16))) as w5 eqn:E5.
  do 2 zstep.
  remember (Z_to_bv 64 (Z.lor (bv_unsigned w5) (bv_unsigned w5 ≫ 32))) as w6 eqn:E6.
  zstep.
  remember (Z_to_bv 64 (Z.lxor (bv_unsigned w6) 18446744073709551615)) as ny eqn:E7.
  do 17 zstep.
  pose proof (bv_unsigned_in_range 64 w) as RW. unfold bv_modulus in RW. cbn [Z.of_N] in RW.
  assert (W6 : bv_unsigned w6 = Z.ones (k + 1)).
  { assert (U : bv_unsigned w6 = smj64 (bv_unsigned w) 6).
    { subst w6 w5 w4 w3 w2 w1. rewrite !Z_to_bv_unsigned. reflexivity. }
    rewrite U, smj64_smj by lia. apply smear_ones; assumption. }
  assert (NY : bv_unsigned ny = (Z.lxor (Z.ones (k + 1)) 18446744073709551615) mod 18446744073709551616).
  { subst ny. rewrite Z_to_bv_unsigned, W6. reflexivity. }
  lazymatch goal with |- context [Z_to_bv 64 (Z.shiftr ?T 56)] =>
    change (Z.shiftr T 56) with (pc_chain (bv_unsigned ny)) end.
  rewrite NY, (pc_chain_clz k Hk).
  apply K.
Qed.
End CLZ.
