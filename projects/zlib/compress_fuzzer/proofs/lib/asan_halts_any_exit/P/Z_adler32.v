
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: the lemmas adler32_z_len1_spec and adler32_null_spec, which no proof uses, are
   taken out; the faster step tactics of Lib/WalkMem.v are loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_halts_any_exit.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition Z_ADLER32 : Z := 0x1a490.
Definition Z_ADLER32_Z : Z := 0x1a0cc.

Lemma csub_mask : forall x, 0 <= x < 2^62 ->
  wz (x + Z.land ((0 - Z.b2z (65520 <? x)) mod 18446744073709551616) 18446744073709486095) = wz (adler_csub x).
Proof.
  intros x Hx. apply Z_to_bv_eqm. unfold adler_csub.
  destruct (65520 <? x) eqn:E; cbn [Z.b2z].
  - change ((0 - 1) mod 18446744073709551616) with 18446744073709551615.
    change (Z.land 18446744073709551615 18446744073709486095) with 18446744073709486095.
    replace (x + 18446744073709486095) with ((x - 65521) + 1 * 2^64) by lia. apply Z.mod_add. lia.
  - change ((0 - 0) mod 18446744073709551616) with 0. cbn [Z.land]. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma csub_mask16 : forall x, 0 <= x < 2^40 ->
  (x ≪ 16 + Z.land ((0 - Z.b2z (65520 <? x)) mod 18446744073709551616) 18446744069415567360) mod 18446744073709551616
  = adler_csub x * 2 ^ 16.
Proof.
  intros x Hx. unfold adler_csub. rewrite Z.shiftl_mul_pow2 by lia.
  destruct (Z.ltb_spec 65520 x); cbn [Z.b2z].
  - change ((0 - 1) mod 18446744073709551616) with 18446744073709551615.
    change (Z.land 18446744073709551615 18446744069415567360) with 18446744069415567360.
    replace (x * 2 ^ 16 + 18446744069415567360) with ((x - 65521) * 2^16 + 1 * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
  - change ((0 - 0) mod 18446744073709551616) with 0. cbn [Z.land]. rewrite Z.add_0_r. apply Z.mod_small. lia.
Qed.

Lemma srliw16 : forall adler, 0 <= adler < 2^64 -> bv_swrap 32 (bv_wrap 32 adler ≫ 16) = adler mod 2 ^ 32 / 2 ^ 16.
Proof.
  intros adler HA. unfold bv_wrap. change (bv_modulus 32) with (2^32). rewrite Z.shiftr_div_pow2 by lia.
  assert (0 <= adler mod 2^32 / 2^16 < 2^16).
  { split; [apply Z.div_pos; [apply Z.mod_pos_bound|]; lia|]. apply Z.div_lt_upper_bound; [lia|]. pose proof (Z.mod_pos_bound adler (2^32)); lia. }
  unfold bv_swrap, bv_wrap, bv_half_modulus. change (bv_modulus 32) with (2^32). rewrite Z.mod_small by lia. lia.
Qed.

Definition adler32_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.
