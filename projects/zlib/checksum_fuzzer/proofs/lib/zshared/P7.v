(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: package 7's walks over the code hypothesis (each function's code words at a
   section variable, with its callees' contracts as hypotheses), one walk for both ASan builds where their masked code
   is the same, made from the walks at fixed addresses in
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CrcA_cop.v (lines 17-22, 24-32, 34-35,
   43-45, 48-57, 60-129, 132-144, 148-158: bstepA14, bstepA14_range, landM32A14, ST, cop14_exit, cop14_loop, cop14_run
   and the proof of crc32_combine_op_proofA);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlA_wrap.v (lines 20-28, 30-37: the
   proofs of adler32_proofA and adler32_null_proofA);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlA_comb.v (lines 17-97: the proof of
   adler32_combine_proofA); and copies of the arithmetic facts that these walks use, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CrcAGlue.v (lines 61-68, 70-74, 84-91,
   93-94, 97-103, 105-108, 110-116, 118-124, 189-198, 206-215, 217-226: land_pow2_l, land_ones_l, mod_pow2_succ,
   pow2_le_31, mm_loop_unfold, mm_loop_skip, mm_loop_exit, mm_loop_go, sra63_odd, lxor_range64, lxor_range32);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlAGlue.v (lines 16-22, 25-32, 34-43,
   45-54, 59-60, 63-64, 66-67, 69-70, 72-73, 75-79, 81-84, 86-87: hi16_mach, land_negflag, csub_mach, csub16_mach,
   csub_le, amag_t, amag_q, amag_t_mach, amag_q_div, amag_t_range, amag_v_range, amag_q_range, amag_mod);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlACGlue.v (lines 16-30, 32-35, 40-41,
   43-44, 46-47, 49-50, 52-53, 55-56, 61-64, 66-67, 69-70, 72-86, 90-95, 97-101, 103-109: c_lo1, c_lo2, c_hi1, c_hi2,
   c_rem, c_pr, c_q2, c_s2m, c_S1, c_S2, c_c1, c_f1, c_c2, c_f2, adlc_val, c_lo1_range, c_lo2_range, c_hi1_range,
   c_hi2_range, c_rem_val, c_rem_range, c_pr_range, c_q2_val, c_s2m_val, c_s2m_range, c_q2_range, csub_if, csub2_if,
   adlc_val_model, zext_swrap32_small, add_neg_mach, csel_mach; with the Proof using lines of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlACGlue.v, sha256
   aed029bb2a7474031905f5ed17003afa69c06bf8839a9d7e3d9d41c8d4a73e55, which are not in the release), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; in the arithmetic facts, the crc32_combine_op lemmas and walk and the
   adler32_combine_ walk, a goal of numerals alone (no variable, no evar) is closed by a boolean computation over its
   numerals (Local Ltac zg5), not by lia. *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Arr Bytes
  MachineStepsAndNumberGoals.
Import Arr Bytes MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.cks Require Import CkTables CkMathAdler
  CkWalk.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymStep1 SymData SymRet SymZb.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymStep1 SymData SymRet SymZb.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require crc32_combine_op__c adler32_c adler32_z_c
  adler32_combine__c crc32_c crc32_z_c.
Import ListNotations.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb),
   not by lia; any other goal goes to lia. *)
Local Ltac zg5_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg5_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  end.
Local Ltac zg5 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg5_go else lia
  end.

(** ** Arithmetic facts that the walks below use, copied (see the licence lines) *)
Lemma land_pow2_l : forall a i, 0 <= i -> Z.land (2 ^ i) a = if Z.testbit a i then 2 ^ i else 0.
Proof.
  intros a i Hi. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec i n) as [<-|Hne].
  - destruct (Z.testbit a i) eqn:E; [rewrite Z.pow2_bits_true by lia; reflexivity | rewrite Z.bits_0; reflexivity].
  - cbn [andb]. destruct (Z.testbit a i); [rewrite Z.pow2_bits_false by lia | rewrite Z.bits_0]; reflexivity.
Qed.

Lemma land_ones_l : forall a i, 0 <= i -> Z.land (2 ^ i - 1) a = a mod 2 ^ i.
Proof.
  intros a i Hi. rewrite Z.land_comm. replace (2 ^ i - 1) with (Z.ones i) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  apply Z.land_ones. lia.
Qed.

Lemma mod_pow2_succ : forall a j, 0 <= j ->
  a mod 2 ^ (j + 1) = (if Z.testbit a j then 2 ^ j else 0) + a mod 2 ^ j.
Proof.
  intros a j Hj. pose proof (Z.pow_pos_nonneg 2 j ltac:(zg5) Hj).
  replace (j + 1) with (Z.succ j) by lia. rewrite Z.pow_succ_r by lia.
  rewrite Z.mul_comm, Z.rem_mul_r by zg5. rewrite <- Z.testbit_spec' by lia.
  destruct (Z.testbit a j); cbn [Z.b2z]; lia.
Qed.

Lemma pow2_le_31 : forall i, 0 <= i <= 31 -> 0 < 2 ^ i <= 2^31.
Proof. intros i Hi. split; [apply Z.pow_pos_nonneg; zg5| apply Z.pow_le_mono_r; zg5]. Qed.


Lemma mm_loop_unfold : forall i a b p,
  mm_loop i a b p =
  (let hit := Z.testbit a (Z.of_nat i) in
   let p' := if hit then Z.lxor p b else p in
   if hit && (a mod 2 ^ (Z.of_nat i) =? 0) then p'
   else match i with O => p' | S i' => mm_loop i' a (bstep b) p' end).
Proof. intros [|i] a b p; reflexivity. Qed.

Lemma mm_loop_skip : forall i a b p,
  Z.testbit a (Z.of_nat (S i)) = false ->
  mm_loop (S i) a b p = mm_loop i a (bstep b) p.
Proof. intros i a b p Ht. rewrite mm_loop_unfold. rewrite Ht. reflexivity. Qed.

Lemma mm_loop_exit : forall i a b p,
  Z.testbit a (Z.of_nat i) = true -> a mod 2 ^ (Z.of_nat i) = 0 ->
  mm_loop i a b p = Z.lxor p b.
Proof.
  intros i a b p Ht Hm. rewrite mm_loop_unfold. rewrite Ht. cbn [andb].
  rewrite (proj2 (Z.eqb_eq _ _) Hm). reflexivity.
Qed.

Lemma mm_loop_go : forall i a b p,
  Z.testbit a (Z.of_nat (S i)) = true -> a mod 2 ^ (Z.of_nat (S i)) <> 0 ->
  mm_loop (S i) a b p = mm_loop i a (bstep b) (Z.lxor p b).
Proof.
  intros i a b p Ht Hm. rewrite mm_loop_unfold. rewrite Ht. cbn [andb].
  rewrite (proj2 (Z.eqb_neq _ _) Hm). reflexivity.
Qed.

Lemma sra63_odd : forall b, bv_signed (Z_to_bv 64 (b ≪ 63)) ≫ 63 mod 2^64 = if Z.odd b then 2^64 - 1 else 0.
Proof.
  intros b. rewrite Z_to_bv_signed, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by zg5.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64 / 2) with (2^63). change (2 ^ Z.of_N 64) with (2^64).
  pose proof (Z.div_mod b 2 ltac:(zg5)) as D. rewrite (Zmod_odd b) in D.
  destruct (Z.odd b) eqn:O.
  - replace (b * 2 ^ 63 + 2 ^ 63) with ((b / 2 + 1) * 2^64) by lia. rewrite Z.mod_mul by zg5. reflexivity.
  - replace (b * 2 ^ 63 + 2 ^ 63) with (2^63 + (b / 2) * 2^64) by lia. rewrite Z.mod_add by zg5. reflexivity.
Qed.

Lemma lxor_range64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lxor a b < 2^64.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [->|NZ]; [zg5|].
  apply Z.log2_lt_pow2; [pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)); lia|].
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
  apply Z.max_lub_lt; (destruct (Z.eq_dec a 0) as [->|]; [cbn; zg5|]) || idtac.
  - apply Z.log2_lt_pow2; lia.
  - destruct (Z.eq_dec b 0) as [->|]; [cbn; zg5|]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma lxor_range32 : forall a b, 0 <= a < 2^32 -> 0 <= b < 2^32 -> 0 <= Z.lxor a b < 2^32.
Proof.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [->|NZ]; [zg5|].
  apply Z.log2_lt_pow2; [pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)); lia|].
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
  apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [->|]; [cbn; zg5|]. apply Z.log2_lt_pow2; lia.
  - destruct (Z.eq_dec b 0) as [->|]; [cbn; zg5|]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma hi16_mach : forall a, 0 <= a -> bv_swrap 32 (bv_wrap 32 a ≫ 16) = hi16 a.
Proof.
  intros a Ha. rewrite hi16_div_mod. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  rewrite Z.shiftr_div_pow2 by zg5. change (2 ^ 16) with 65536.
  Z.div_mod_to_equations. lia.
Qed.


Lemma land_negflag : forall (c : bool) K, 0 <= K < 2^64 ->
  Z.land ((0 - Z.b2z c) mod 18446744073709551616) K = (if c then K else 0).
Proof.
  intros [|] K HK; cbn [Z.b2z].
  - change ((0 - 1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by zg5.
    apply Z.mod_small. lia.
  - reflexivity.
Qed.

Lemma csub_mach : forall x, 0 <= x < 2^63 ->
  Z_to_bv 64 (x + Z.land ((0 - Z.b2z (65520 <? x)) mod 18446744073709551616) 18446744073709486095) = Z_to_bv 64 (csub
    x).
Proof.
  intros x Hx. rewrite land_negflag by zg5. rewrite csub_sltu.
  destruct (65520 <? x).
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with
    18446744073709551616.
    replace (x + 18446744073709486095) with (x - 65521 + 1 * 18446744073709551616) by lia.
    rewrite Z.mod_add by zg5. reflexivity.
  - rewrite Z.add_0_r, Z.sub_0_r. reflexivity.
Qed.

Lemma csub16_mach : forall s, 0 <= s < 2^40 ->
  Z_to_bv 64 (s ≪ 16 + Z.land ((0 - Z.b2z (65520 <? s)) mod 18446744073709551616) 18446744069415567360) = Z_to_bv 64
    (csub s * 2^16).
Proof.
  intros s Hs. rewrite land_negflag by zg5. rewrite Z.shiftl_mul_pow2 by zg5. rewrite csub_sltu_shift16.
  destruct (65520 <? s).
  - apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with
    18446744073709551616.
    replace (s * 2^16 + 18446744069415567360) with (s * 2^16 - 65521 * 2^16 + 1 * 18446744073709551616) by lia.
    rewrite Z.mod_add by zg5. reflexivity.
  - rewrite Z.add_0_r, Z.sub_0_r. reflexivity.
Qed.

Lemma csub_le : forall x, 0 <= x -> 0 <= csub x <= x.
Proof. intros x Hx. unfold csub, BASE. destruct (Z.leb_spec 65521 x); lia. Qed.


Definition amag_t (x : Z) : Z := x * AMAGIC / 2^64.
Definition amag_q (x : Z) : Z := Z.shiftr (Z.shiftr (x - amag_t x) 1 + amag_t x) 15.

Lemma amag_t_mach : forall x, 0 <= x -> (x * 4223091239536077) ≫ 64 = amag_t x.
Proof. intros x Hx. unfold amag_t, AMAGIC. rewrite Z.shiftr_div_pow2 by zg5. reflexivity. Qed.

Lemma amag_q_div : forall x, 0 <= x < 2^64 -> amag_q x = x / BASE.
Proof. intros x Hx. unfold amag_q, amag_t. apply adler_magic_div. lia. Qed.

Lemma amag_t_range : forall x, 0 <= x < 2^64 -> 0 <= amag_t x <= x.
Proof. intros x Hx. unfold amag_t. apply adler_magic_t_le. lia. Qed.

Lemma amag_v_range : forall x, 0 <= x < 2^64 -> 0 <= Z.shiftr (x - amag_t x) 1 + amag_t x <= x.
Proof.
  intros x Hx. pose proof (amag_t_range x Hx). rewrite Z.shiftr_div_pow2 by zg5. change (2 ^ 1) with 2.
  Z.div_mod_to_equations. lia.
Qed.

Lemma amag_q_range : forall x, 0 <= x < 2^64 -> 0 <= amag_q x <= x /\ 0 <= amag_q x * 65521 <= x.
Proof.
  intros x Hx. rewrite amag_q_div by exact Hx. unfold BASE. Z.div_mod_to_equations. lia.
Qed.

Lemma amag_mod : forall x, 0 <= x < 2^64 -> x - amag_q x * 65521 = x mod BASE.
Proof. intros x Hx. rewrite amag_q_div by exact Hx. apply mod_BASE_sub. Qed.

Section PURE.
  Variables (adler1 adler2 len2 : Z).

  Definition c_lo1 : Z := lo16 adler1.
  Definition c_lo2 : Z := lo16 adler2.
  Definition c_hi1 : Z := hi16 adler1.
  Definition c_hi2 : Z := hi16 adler2.
  Definition c_rem : Z := len2 - amag_q len2 * 65521.
  Definition c_pr : Z := c_rem * c_lo1.
  Definition c_q2 : Z := Z.shiftr (c_pr * 2147975281) 47.
  Definition c_s2m : Z := c_pr - c_q2 * 65521.
  Definition c_S1 : Z := c_lo1 + c_lo2 + 65520.
  Definition c_S2 : Z := c_hi1 + c_hi2 + 65535 - c_rem + c_s2m - 14.
  Definition c_c1 : Z := if 65520 <? c_S1 then c_S1 - 65521 else c_S1.
  Definition c_f1 : Z := if 65520 <? c_c1 then c_c1 - 65521 else c_c1.
  Definition c_c2 : Z := if 131041 <? c_S2 then c_S2 - 131042 else c_S2.
  Definition c_f2 : Z := if 65520 <? c_c2 then c_c2 - 65521 else c_c2.
  Definition adlc_val : Z := Z.lor (c_f2 * 65536) c_f1.

  Lemma c_lo1_range : 0 <= c_lo1 < 65536.  Proof using adler1. ltac2:(PinC.pin_clear [@adler1]). apply lo16_range. Qed.
  Lemma c_lo2_range : 0 <= c_lo2 < 65536.  Proof using adler2. ltac2:(PinC.pin_clear [@adler2]). apply lo16_range. Qed.
  Lemma c_hi1_range : 0 <= c_hi1 < 65536.  Proof using adler1. ltac2:(PinC.pin_clear [@adler1]). apply hi16_range. Qed.
  Lemma c_hi2_range : 0 <= c_hi2 < 65536.  Proof using adler2. ltac2:(PinC.pin_clear [@adler2]). apply hi16_range. Qed.

  Section HYPS.
  Hypothesis Hn : 0 <= len2 < 2^63.

  Lemma c_rem_val : c_rem = len2 mod BASE.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn]). unfold c_rem. apply amag_mod. lia. Qed.

  Lemma c_rem_range : 0 <= c_rem < 65521.
  Proof using len2 Hn. ltac2:(PinC.pin_clear [@len2; @Hn]). rewrite c_rem_val. apply Z.mod_pos_bound. unfold BASE. zg5.
    Qed.

  Lemma c_pr_range : 0 <= c_pr < 65521 * 65536.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]). unfold c_pr. pose proof c_rem_range. pose
    proof c_lo1_range. nia. Qed.

  Lemma c_q2_val : c_q2 = c_pr / BASE.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]). unfold c_q2. change 2147975281 with AMAGIC2.
    apply adler_magic2_div. pose proof c_pr_range. lia. Qed.

  Lemma c_s2m_val : c_s2m = c_pr mod BASE.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]). unfold c_s2m. rewrite c_q2_val. change 65521
    with BASE. apply mod_BASE_sub. Qed.

  Lemma c_s2m_range : 0 <= c_s2m < 65521.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]). rewrite c_s2m_val. apply Z.mod_pos_bound.
    unfold BASE. zg5. Qed.

  Lemma c_q2_range : 0 <= c_q2 * 65521 <= c_pr.
  Proof using adler1 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @len2; @Hn]).
    rewrite c_q2_val. pose proof c_pr_range. unfold BASE. Z.div_mod_to_equations. lia.
  Qed.

  Lemma csub_if : forall x, csub x = (if 65520 <? x then x - 65521 else x).
  Proof using . ltac2:(PinC.pin_clear []). intros x. unfold csub, BASE. destruct (Z.leb_spec 65521 x), (Z.ltb_spec 65520
    x); lia. Qed.

  Lemma csub2_if : forall x, (if 2 * BASE <=? x then x - 2 * BASE else x) = (if 131041 <? x then x - 131042 else x).
  Proof using . ltac2:(PinC.pin_clear []). intros x. unfold BASE. destruct (Z.leb_spec (2 * 65521) x), (Z.ltb_spec
    131041 x); lia. Qed.

  Theorem adlc_val_model : adlc_val = adler32_combine_model adler1 adler2 len2.
  Proof using adler1 adler2 len2 Hn. ltac2:(PinC.pin_clear [@adler1; @adler2; @len2; @Hn]).
    unfold adler32_combine_model.
    destruct (Z.ltb_spec len2 0); [lia|].
    cbv zeta. rewrite <- c_rem_val.
    change (Z.land adler1 65535) with c_lo1. change (Z.land adler2 65535) with c_lo2.
    change (Z.land (Z.shiftr adler1 16) 65535) with c_hi1. change (Z.land (Z.shiftr adler2 16) 65535) with c_hi2.
    change (c_rem * c_lo1) with c_pr. rewrite <- c_s2m_val.
    rewrite !csub_if, csub2_if.
    unfold adlc_val, adler_comb, c_f1, c_c1, c_f2, c_c2, c_S1, c_S2.
    rewrite Z.shiftl_mul_pow2 by zg5. rewrite Z.lor_comm. unfold BASE. change (2 ^ 16) with 65536.
    replace (c_lo1 + (c_lo2 + 65521 - 1)) with (c_lo1 + c_lo2 + 65520) by lia.
    replace (c_s2m + (c_hi1 + c_hi2 + 65521 - c_rem)) with (c_hi1 + c_hi2 + 65535 - c_rem + c_s2m - 14) by lia.
    reflexivity.
  Qed.
  End HYPS.
End PURE.

Lemma zext_swrap32_small : forall x, 0 <= x < 2^31 -> (bv_swrap 32 x mod 18446744073709551616) mod 4294967296 = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma add_neg_mach : forall x K k, K + k = 18446744073709551616 -> Z_to_bv 64 (x + K) = Z_to_bv 64 (x - k).
Proof.
  intros x K k HK. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with
    18446744073709551616.
  replace (x + K) with (x - k + 1 * 18446744073709551616) by lia. apply Z.mod_add. zg5.
Qed.

Lemma csel_mach : forall x T K k, 0 <= K < 2^64 -> K + k = 18446744073709551616 ->
  Z_to_bv 64 (x + Z.land ((0 - Z.b2z (T <? x)) mod 18446744073709551616) K) = Z_to_bv 64 (if T <? x then x - k else x).
Proof.
  intros x T K k HK HS. rewrite land_negflag by lia. destruct (T <? x).
  - apply add_neg_mach. exact HS.
  - rewrite Z.add_0_r. reflexivity.
Qed.

(** ** crc32_combine_op (crc32.c's static multmodp loop and its xor), one walk for both ASan builds (the same masked
    code, 116 bytes) *)
Definition crc32_combine_op_items : list item :=
  [IW 0x06060663; IW 0x00000693; IW 0xfff00713; IW 0x02051793; IW 0x00100813; IW 0x1db718b7; IW 0x02075513;
   IW 0x0207d793; IW 0x01f81713; IW 0x00389893; IW 0x32088813; IW 0x01c0006f; IW 0x00175713; IW 0x03f79893;
   IW 0x43f8d893; IW 0x0017d793; IW 0x0108f8b3; IW 0x0117c7b3; IW 0x00c778b3; IW 0xfe0882e3; IW 0xfff70893;
   IW 0x00c8f8b3; IW 0x00f6c6b3; IW 0xfc089ae3; IW 0x00a5f533; IW 0x00a6c533; IW 0x00008067; IW 0x00000513;
   IW 0x00008067].

Lemma bstepA14 : forall b,
  Z.lxor (b ≫ 1) (Z.land (bv_signed (Z_to_bv 64 (b ≪ 63)) ≫ 63 mod 18446744073709551616) 3988292384) = bstep b.
Proof.
  intros b. change 18446744073709551616 with (2^64). rewrite sra63_odd. unfold bstep, POLY.
  destruct (Z.odd b); [reflexivity | rewrite Z.land_0_l, Z.lxor_0_r; reflexivity].
Qed.

Lemma bstepA14_range : forall b, 0 <= b < 2^32 -> 0 <= bstep b < 2^32.
Proof.
  intros b Hb. unfold bstep.
  assert (Hs : 0 <= b ≫ 1 < 2^32).
  { rewrite Z.shiftr_div_pow2 by zg5. change (2 ^ 1) with 2. split; [apply Z.div_pos; zg5|].
    apply (Z.le_lt_trans _ b); [apply Z.div_le_upper_bound; zg5| lia]. }
  destruct (Z.odd b); [| exact Hs].
  apply lxor_range32; [exact Hs | unfold POLY; zg5].
Qed.

Lemma landM32A14 : forall c, Z.land c 4294967295 = c mod 2^32.
Proof. intros c. change 4294967295 with (Z.ones 32). apply Z.land_ones. zg5. Qed.

Section ZP_cop.
Variable segs : list Segment.
Variable za : Z.
Hypothesis ZCA : code_at segs za (fill za crc32_combine_op_items).
Hypothesis ZOK : items_okb za 0 crc32_combine_op_items = true.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments crc32_combine_op_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

Section P.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte).
  (* the continuation: [Kr res] holds at each state that returns [res] in a0 to [ra] *)
  Variable Kr : Z -> machine_state -> Prop.
  Hypothesis HK : forall (res : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    Kr res (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 (Z_to_bv 64 res) x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10
                    s11 x28 x29 x30 x31) F (ret_pc ra) fc None m (seg_rom segs)).

  Notation POST res := (Kr res).
  Notation ST pc x10 x11 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None m (seg_rom segs)).

  (* the exit: a0 := p ^ (c2 & 0xffffffff); ret *)
  Lemma cop_exit_w : forall (c2 p res : Z) (x12 x14 x15 x16 x17 : word),
    0 <= c2 < 2^64 -> 0 <= p < 2^64 -> res = Z.lxor p (c2 mod 2^32) ->
    evtF segs RNG (POST res)
         (ST (za + 0x60) (Z_to_bv 64 4294967295) (Z_to_bv 64 c2) x12 (Z_to_bv 64 p) x14 x15 x16 x17).
  Proof using segs za ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Kr HK.
    ltac2:(PinC.pin_clear
    [@segs; @za; @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
     @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @Kr; @HK]).
    intros c2 p res x12 x14 x15 x16 x17 Hc Hp HR.
    zstep. zstep. zstep.
    setreg 10 (Z_to_bv 64 res) ltac:(f_equal; rewrite HR, landM32A14; reflexivity).
    apply evtF_done. apply HK.
  Qed.

  (* the multmodp loop from its test (za + 0x48): a2 = op, a3 = p, a4 = m, a5 = b, a6 = POLY, a7 scratch *)
  Lemma cop_loop_w : forall (i : nat) (a b p c2 mreg res : Z) (x17 : word),
    (i <= 31)%nat -> 0 <= a < 2^64 -> a mod 2 ^ (Z.of_nat i + 1) <> 0 ->
    0 <= b < 2^32 -> 0 <= p < 2^32 -> 0 <= c2 < 2^64 -> mreg = 2 ^ Z.of_nat i ->
    res = Z.lxor (mm_loop i a b p) (c2 mod 2^32) ->
    evtF segs RNG (POST res)
         (ST (za + 0x48) (Z_to_bv 64 4294967295) (Z_to_bv 64 c2) (Z_to_bv 64 a) (Z_to_bv 64 p) (Z_to_bv 64 mreg)
             (Z_to_bv 64 b) (Z_to_bv 64 3988292384) x17).
  Proof using segs za ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Kr HK.
    ltac2:(PinC.pin_clear
    [@segs; @za; @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
     @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @Kr; @HK]).
    induction i as [|i IH]; intros a b p c2 mreg res x17 Hi Ha Hanz Hb Hp Hc2 Hmi HR.
    - (* bit 0: the last one *)
      change (Z.of_nat 0 + 1) with 1 in Hanz. change (2 ^ 1) with 2 in Hanz. change (Z.of_nat 0) with 0 in Hmi.
      assert (Ht : Z.testbit a 0 = true).
      { rewrite Z.bit0_odd. rewrite Zmod_odd in Hanz. destruct (Z.odd a); [reflexivity | exfalso; apply Hanz;
        reflexivity]. }
      assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, Ht by zg5; reflexivity).
      assert (E2 : Z.land (mreg + -1) a = 0) by (rewrite Hmi; reflexivity).
      assert (Hmr : 0 <= mreg < 2^64) by (rewrite Hmi; cbn; zg5). assert (Hmr1 : 0 <= mreg + -1 < 2^64) by (rewrite Hmi;
        cbn; zg5).
      zstep. zstep. if_cases K; zify_cond K.
      { exfalso. rewrite E1, Hmi in K. cbn in K. lia. }
      zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
      { exfalso. rewrite E2 in K2. lia. }
      apply cop_exit_w; [lia | apply lxor_range64; lia |].
      rewrite HR, (mm_loop_exit 0 a) by (first [exact Ht | apply Z.mod_1_r]). reflexivity.
    - (* bit j = i + 1 *)
      set (j := S i) in *.
      assert (Hj : Z.of_nat j = Z.of_nat i + 1) by (subst j; lia).
      pose proof (pow2_le_31 (Z.of_nat j) ltac:(lia)) as Pj.
      pose proof (pow2_le_31 (Z.of_nat i) ltac:(lia)) as Pi.
      assert (Hp2' : 2 ^ Z.of_nat j = 2 * 2 ^ Z.of_nat i) by (rewrite Hj, Z.pow_add_r by zg5; lia).
      pose proof (mod_pow2_succ a (Z.of_nat j) ltac:(lia)) as Hsplit.
      pose proof (Z.mod_pos_bound a (2 ^ Z.of_nat j) ltac:(lia)) as Hr3.
      assert (Hm' : mreg ≫ 1 = 2 ^ Z.of_nat i).
      { rewrite Hmi, Hp2', Z.shiftr_div_pow2 by zg5. change (2 ^ 1) with 2.
        rewrite Z.mul_comm, Z.div_mul by zg5. reflexivity. }
      assert (E2 : Z.land (mreg + -1) a = a mod 2 ^ Z.of_nat j).
      { replace (mreg + -1) with (2 ^ Z.of_nat j - 1) by lia. apply land_ones_l. lia. }
      pose proof (bstepA14_range b Hb) as Hb'.
      assert (Hmr : 0 <= mreg < 2^64) by lia. assert (Hmr1 : 0 <= mreg + -1 < 2^64) by lia.
      (* the shift block, then the loop at bit i *)
      assert (NEXT : forall p' (x17' : word), 0 <= p' < 2^32 -> a mod 2 ^ Z.of_nat j <> 0 ->
                res = Z.lxor (mm_loop i a (bstep b) p') (c2 mod 2^32) ->
                evtF segs RNG (POST res)
                     (ST (za + 0x30) (Z_to_bv 64 4294967295) (Z_to_bv 64 c2) (Z_to_bv 64 a) (Z_to_bv 64 p')
                         (Z_to_bv 64 mreg) (Z_to_bv 64 b) (Z_to_bv 64 3988292384) x17')).
      { intros p' x17' Hp' Hnz HR'.
        zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite Hm', bstepA14.
        apply IH; try lia; try (rewrite <- Hj; exact Hnz); try exact HR'. }
      zstep. zstep. if_cases K; zify_cond K.
      + (* bit j clear *)
        assert (Ht : Z.testbit a (Z.of_nat j) = false).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [|reflexivity]. exfalso.
          assert (E1 : Z.land mreg a = mreg) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        rewrite Ht in Hsplit.
        apply NEXT; [lia| lia|].
        rewrite HR, (mm_loop_skip i a) by exact Ht. reflexivity.
      + assert (Ht : Z.testbit a (Z.of_nat j) = true).
        { destruct (Z.testbit a (Z.of_nat j)) eqn:E; [reflexivity|]. exfalso.
          assert (E1 : Z.land mreg a = 0) by (rewrite Hmi, land_pow2_l, E by lia; reflexivity).
          rewrite E1 in K. lia. }
        zstep. zstep. zstep. zstep. if_cases K2; zify_cond K2.
        * (* a lower bit left: shift, go on *)
          assert (Hnz : a mod 2 ^ Z.of_nat j <> 0) by (rewrite E2 in K2; exact K2).
          apply NEXT; [apply lxor_range32; lia| exact Hnz|].
          rewrite HR, (mm_loop_go i a) by assumption. reflexivity.
        * (* no lower bit left: exit *)
          assert (Hz : a mod 2 ^ Z.of_nat j = 0) by (rewrite E2 in K2; exact K2).
          apply cop_exit_w; [lia | apply lxor_range64; lia |].
          rewrite HR, (mm_loop_exit j a) by assumption. reflexivity.
  Qed.

  (* crc32_combine_op from its entry (za), at op mod 2^32 <> 0 *)
  Lemma cop_run_w : forall (crc1 crc2 op : Z) (x13 x14 x15 x16 x17 : word),
    0 <= crc1 < 2^32 -> 0 <= crc2 < 2^64 -> 0 <= op < 2^64 -> op mod 2^32 <> 0 ->
    evtF segs RNG (POST (Z.lxor (mm_loop 31 op crc1 0) (crc2 mod 2^32)))
         (ST za (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) x13 x14 x15 x16 x17).
  Proof using segs za ZCA ZOK RNG ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m Kr HK.
    ltac2:(PinC.pin_clear
    [@segs; @za; @ZCA; @ZOK; @RNG; @ra; @sp; @gp; @tp; @t0; @t1; @t2; @s0; @s1; @s2; @s3; @s4; @s5; @s6; @s7; @s8;
     @s9; @s10; @s11; @t3; @t4; @t5; @t6; @F; @fc; @m; @Kr; @HK]).
    intros crc1 crc2 op x13 x14 x15 x16 x17 Hc1 Hc2 Hop Hnz.
    replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
    zstep. if_cases K; zify_cond K.
    { exfalso. apply Hnz. rewrite K. reflexivity. }
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (Z.mod_small crc1 4294967296) by lia.
    apply (cop_loop_w 31 op crc1 0 crc2 2147483648); try lia; try reflexivity.
    all: change (2 ^ (Z.of_nat 31 + 1)) with (2^32); exact Hnz.
  Qed.
End P.

End ZP_cop.

(** The contract of crc32_combine_op (it names no record field; [k1] is the function's address), from the walk, with
    the contract's post as its continuation. *)
Theorem crc32_combine_op_w (segs : list Segment) (k1 : Z) (CODE : code_ok segs k1 crc32_combine_op_items) :
  crc32_combine_op__c.crc32_combine_op.crc32_combine_op_c segs k1.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m crc1 crc2 op E0 E1 E2 Hc1 Hc2 Hop Hnz.
  subst a0 a1 a2. unfold crc32_combine_op__c.crc32_combine_op.ACK_OP.
  assert (Hop0 : op <> 0) by (intro E; subst op; apply Hnz; reflexivity).
  replace (crc32_combine_op crc1 crc2 op) with (Z.lxor (mm_loop 31 op crc1 0) (crc2 mod 2^32)).
  - apply (cop_run_w segs k1 (proj1 CODE) (proj2 CODE) RNG ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc m
             (fun res => crc32_combine_op__c.crc32_combine_op.ck_leaf_postA segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 FR fc res m)); [| assumption ..].
    intros res x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31. hnf. repeat eexists.
  - unfold crc32_combine_op, multmodp, M32. rewrite (proj2 (Z.eqb_neq op 0) Hop0), !landM32A14.
    rewrite (Z.mod_small crc1) by lia. reflexivity.
Qed.

(** ** adler32 and crc32 (zlib's wrappers: each zero-extends len, then jumps to adler32_z or crc32_z): one walk for
    both functions in both ASan builds (the same masked code, 12 bytes); [s_tgt] is the jump's target *)
Definition zext_jump_items (s_tgt : Z) : list item :=
  [IW 0x02061613; IW 0x02065613; IJ 0 s_tgt].

Section ZP_zj.
Variable segs : list Segment.
Variables (za s_tgt : Z).
Hypothesis ZCA : code_at segs za (fill za (zext_jump_items s_tgt)).
Hypothesis ZOK : items_okb za 0 (zext_jump_items s_tgt) = true.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments zext_jump_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

(* the wrapper's 3 instructions, up to the target's entry, where the walk ends in the continuation K *)
Lemma zext_jump_w : forall (RNG : footprint) (P : machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (v : Z),
  0 <= v < 2^64 ->
  evtF segs RNG P
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 (v mod 2^32)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) FR (Z_to_bv 64 s_tgt) fc None m (seg_rom segs)) ->
  evtF segs RNG P
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za s_tgt ZCA ZOK.
  ltac2:(PinC.pin_clear [@segs; @za; @s_tgt; @ZCA; @ZOK]).
  intros RNG P ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m v Hv K.
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  zstep. zstep. zstep.
  exact K.
Qed.
End ZP_zj.

(** The contracts of adler32 (fields [s_adler32] and [s_adler32_z]; [fr] is adler32_z's frame) and crc32 (fields
    [s_crc32] and [s_crc32_z]), from the walk and the target's contracts. *)
Theorem adler32_w (segs : list Segment) (SY : AsanS.t) (fr : Z)
    (CODE : code_ok segs (AsanS.s_adler32 SY) (zext_jump_items (AsanS.s_adler32_z SY)))
    (ADLZ : adler32_z_c.adler32_z.adler32_z_c segs SY fr) :
  adler32_c.adler32.adler32_c segs SY fr.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo adler A v bs MI ST LOS KLO GOT SHB A0 AR A1 A1R ALO A2 VR VL BUF RI RSTK.
  subst a2. unfold adler32_c.adler32.ACK_ADLER32.
  apply (zext_jump_w segs _ _ (proj1 CODE) (proj2 CODE)); [exact VR |].
  rewrite VL.
  exact (ADLZ RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              FR fc m lo adler A bs MI ST LOS KLO GOT SHB A0 AR A1 A1R ALO eq_refl BUF RI RSTK).
Qed.

Theorem adler32_null_w (segs : list Segment) (SY : AsanS.t) (fr : Z)
    (CODE : code_ok segs (AsanS.s_adler32 SY) (zext_jump_items (AsanS.s_adler32_z SY)))
    (ADLZ0 : adler32_z_c.adler32_z_null.adler32_z_null_c segs SY fr) :
  adler32_c.adler32_null.adler32_null_c segs SY fr.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo MI ST LOS KLO GOT SHB A1 A2 RI RSTK.
  subst a2. unfold adler32_c.adler32_null.ACK_ADLER32.
  apply (zext_jump_w segs _ _ (proj1 CODE) (proj2 CODE)); [exact (conj (Z.le_refl 0) eq_refl) |].
  exact (ADLZ0 RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               FR fc m lo MI ST LOS KLO GOT SHB A1 eq_refl RI RSTK).
Qed.

Theorem crc32_w (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s_crc32 SY) (zext_jump_items (AsanS.s_crc32_z SY)))
    (CRCZ : crc32_z_c.crc32_z.crc32_z_c segs SY) :
  crc32_c.crc32.crc32_c segs SY.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo c A v bs MI ST LOS KLO GOT SHB CKSH A0 CR A1 A1R ALO A2 VR VL BUF RI RISH RSTK.
  subst a2. unfold crc32_c.crc32.ACK_CRC32.
  apply (zext_jump_w segs _ _ (proj1 CODE) (proj2 CODE)); [exact VR |].
  rewrite VL.
  exact (CRCZ RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              FR fc m lo c A bs MI ST LOS KLO GOT SHB CKSH A0 CR A1 A1R ALO eq_refl BUF RI RISH RSTK).
Qed.

Theorem crc32_null_w (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s_crc32 SY) (zext_jump_items (AsanS.s_crc32_z SY)))
    (CRCZ0 : crc32_z_c.crc32_z_null.crc32_z_null_c segs SY) :
  crc32_c.crc32_null.crc32_null_c segs SY.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m lo MI ST LOS KLO A1 RSTK.
  unfold crc32_c.crc32_null.ACK_CRC32. rewrite <- (Z_to_bv_bv_unsigned a2).
  apply (zext_jump_w segs _ _ (proj1 CODE) (proj2 CODE)); [exact (bv_unsigned_in_range 64 a2) |].
  exact (CRCZ0 RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 _ a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               FR fc m lo MI ST LOS KLO A1 RSTK).
Qed.

(** ** adler32_combine_ (adler32.c), one walk for both ASan builds: the masked words differ only in the auipc pair to
    the read-only constant at [d_4] (BASE's reciprocal, the same 8 bytes in both builds) *)
Definition adler32_combine__items (d_4 : Z) : list item :=
  [IW 0x0a064263; IA 13 d_4; IW 0x00010737; IW 0x1000f7b7; IW 0x0105581b; IW 0x0105d89b; IW 0xffff02b7;
   IL (load_word 3 13 13) d_4 24; IW 0x01180833; IW 0xfff7089b; IW 0x01157333; IW 0x0115f533; IW 0x01180833;
   IW 0x00a30533; IW 0x011508b3; IW 0x02d63533; IW 0x40a605b3; IW 0x0015d593; IW 0x00a585b3; IW 0xff17039b;
   IW 0x00379793; IW 0xff07051b; IW 0x07178713; IW 0xff188693; IW 0x00f5d593; IW 0x027585b3; IW 0x40b60633;
   IW 0x026605b3; IW 0x40c80633; IW 0x02e58733; IW 0x02f75713; IW 0x02770733; IW 0x40e585bb; IW 0x02059593;
   IW 0x0205d593; IW 0x00b605b3; IW 0xff258593; IW 0x00f2861b; IW 0x00d56c63; IW 0x00050693; IW 0x0140006f;
   IW 0xfff00513; IW 0x02055513; IW 0x00008067; IW 0x00c686b3; IW 0x00d53733; IW 0x40e00733; IW 0x00c77633;
   IW 0x00020737; IW 0x00c68633; IW 0xfffe06b7; IW 0xfe17071b; IW 0x01e6869b; IW 0x00b73733; IW 0x40e00733;
   IW 0x00d776b3; IW 0xf000f737; IW 0x00d585b3; IW 0x00b53533; IW 0x01059593; IW 0x40a00533; IW 0x00471713;
   IW 0x00e57533; IW 0x00a58533; IW 0x00c56533; IW 0x00008067].

Section ZP_adlc.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_4 : Z.
Hypothesis ZCA : code_at segs za (fill za (adler32_combine__items d_4)).
Hypothesis ZOK : items_okb za 0 (adler32_combine__items d_4) = true.
Hypothesis ZRO_d_4 : ro_bytes_b segs d_4 (cbytes (C8 (Z_to_bv 64 0xf00e10d2fc5cd%Z))) = true.
Hypothesis ZRG_d_4 : (img_lo <= d_4 /\ d_4 + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zstep ::= pcnorm; sym_ro d_4 0xf00e10d2fc5cd%Z ZRO_d_4; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments adler32_combine__items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.

(* the walk from the entry, ending in the continuation [Kr] at the return *)
Lemma adlc_main_w : forall (RNG : footprint) (Kr : Z -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (ad1 ad2 len2 : Z),
  mem_inv segs m ->
  a0 = Z_to_bv 64 ad1 -> a1 = Z_to_bv 64 ad2 -> a2 = Z_to_bv 64 len2 ->
  0 <= ad1 < 2^64 -> 0 <= ad2 < 2^64 -> 0 <= len2 < 2^63 ->
  rng RNG img_lo (img_hi - img_lo) ->
  (forall (res : Z) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
     Kr res (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 (Z_to_bv 64 res) x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9
                     s10 s11 x28 x29 x30 x31) FR (ret_pc ra) fc None m (seg_rom segs))) ->
  evtF segs RNG (Kr (adler32_combine_model ad1 ad2 len2))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_4 ZCA ZOK ZRO_d_4 ZRG_d_4 ZIMG.
  ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_4; @ZCA; @ZOK; @ZRO_d_4; @ZRG_d_4; @ZIMG]).
  intros RNG Kr ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m ad1 ad2 len2 MI A0 A1 A2 R1 R2 RL RI HK.
  subst a0 a1 a2.
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity).
  pose proof (c_lo1_range ad1) as L1. pose proof (c_lo2_range ad2) as L2.
  pose proof (c_hi1_range ad1) as H1. pose proof (c_hi2_range ad2) as H2.
  unfold c_lo1, c_lo2, c_hi1, c_hi2 in *.
  zstep. if_cases KN; zify_cond KN. { exfalso. lia. }
  do 7 zstep.
  rewrite !hi16_mach by lia.
  do 7 zstep.
  change (Z.land ad1 65535) with (lo16 ad1). change (Z.land ad2 65535) with (lo16 ad2).
  zstep.
  setreg 10 (Z_to_bv 64 (amag_t len2)) ltac:(f_equal; symmetry; apply amag_t_mach; lia).
  pose proof (amag_t_range len2 ltac:(lia)) as TR. pose proof (amag_v_range len2 ltac:(lia)) as VR.
  pose proof (amag_q_range len2 ltac:(lia)) as QR. unfold amag_q in QR.
  do 8 zstep.
  do 3 zstep.
  setreg 12 (Z_to_bv 64 (c_rem len2)) ltac:(unfold c_rem, amag_q; reflexivity).
  pose proof (c_rem_range len2 RL) as RR. pose proof (c_pr_range ad1 len2 RL) as PR.
  zstep.
  setreg 11 (Z_to_bv 64 (c_pr ad1 len2))
    ltac:(f_equal; unfold c_pr, c_lo1; symmetry; apply Z.mod_small; unfold c_pr, c_lo1 in PR; lia).
  do 3 zstep.
  setreg 14 (Z_to_bv 64 (c_q2 ad1 len2)) ltac:(unfold c_q2; reflexivity).
  pose proof (c_q2_range ad1 len2 RL) as Q2R. pose proof (c_s2m_range ad1 len2 RL) as SMR.
  do 4 zstep.
  setreg 11 (Z_to_bv 64 (c_s2m ad1 len2))
    ltac:(f_equal; unfold c_s2m; symmetry; apply zext_swrap32_small; unfold c_s2m in SMR; lia).
  do 3 zstep.
  set (S1 := lo16 ad1 + lo16 ad2 + 65520) in *.
  set (S2 := hi16 ad1 + hi16 ad2 + 65535 - c_rem len2 + c_s2m ad1 len2 + -14) in *.
  assert (S1R : 65520 <= S1 < 2^18) by (subst S1; lia).
  assert (S2R : 0 <= S2 < 2^18) by (subst S2; lia).
  assert (MODEL : forall c1, c1 = (if 65520 <? S1 then S1 - 65521 else S1) ->
            Z.lor (csub (if 131041 <? S2 then S2 - 131042 else S2) * 65536) (csub c1)
            = adler32_combine_model ad1 ad2 len2).
  { intros c1 ->. rewrite <- (adlc_val_model ad1 ad2 len2 RL). unfold adlc_val, c_f2, c_f1, c_c2, c_c1.
    rewrite !csub_if. unfold c_S1, c_S2, c_lo1, c_lo2, c_hi1, c_hi2. subst S1 S2.
    replace (hi16 ad1 + hi16 ad2 + 65535 - c_rem len2 + c_s2m ad1 len2 + -14)
       with (hi16 ad1 + hi16 ad2 + 65535 - c_rem len2 + c_s2m ad1 len2 - 14) by lia. reflexivity. }
  zstep.
  if_cases KS; zify_cond KS.
  - zstep.
    setreg 13 (Z_to_bv 64 (S1 - 65521)) ltac:(f_equal; lia).
    set (C1 := S1 - 65521) in *.
    assert (C1R : 0 <= C1 < 2^18) by (subst C1; lia).
    do 5 zstep.
    setreg 12 (Z_to_bv 64 (csub C1)) ltac:(symmetry; apply csub_mach; lia).
    pose proof (csub_le C1 ltac:(lia)) as CL1.
    do 8 zstep.
    setreg 11 (Z_to_bv 64 (if 131041 <? S2 then S2 - 131042 else S2))
      ltac:(symmetry; apply (csel_mach S2 131041 18446744073709420574 131042); lia).
    set (C2 := if 131041 <? S2 then S2 - 131042 else S2) in *.
    assert (C2R : 0 <= C2 < 2^18) by (subst C2; destruct (131041 <? S2) eqn:E; [apply Z.ltb_lt in E|]; lia).
    do 6 zstep.
    setreg 10 (Z_to_bv 64 (csub C2 * 2^16)) ltac:(symmetry; apply csub16_mach; lia).
    pose proof (csub_le C2 ltac:(lia)) as CL2.
    zstep.
    setreg 10 (Z_to_bv 64 (adler32_combine_model ad1 ad2 len2))
      ltac:(f_equal; symmetry; apply MODEL; subst C1; destruct (Z.ltb_spec 65520 S1); [reflexivity| lia]).
    zstep.
    apply evtF_done. apply HK.
  - do 2 zstep.
    set (C1 := 65520) in *.
    assert (C1R : 0 <= C1 < 2^18) by (subst C1; zg5).
    do 5 zstep.
    setreg 12 (Z_to_bv 64 (csub C1)) ltac:(symmetry; apply csub_mach; lia).
    pose proof (csub_le C1 ltac:(lia)) as CL1.
    do 8 zstep.
    setreg 11 (Z_to_bv 64 (if 131041 <? S2 then S2 - 131042 else S2))
      ltac:(symmetry; apply (csel_mach S2 131041 18446744073709420574 131042); lia).
    set (C2 := if 131041 <? S2 then S2 - 131042 else S2) in *.
    assert (C2R : 0 <= C2 < 2^18) by (subst C2; destruct (131041 <? S2) eqn:E; [apply Z.ltb_lt in E|]; lia).
    do 6 zstep.
    setreg 10 (Z_to_bv 64 (csub C2 * 2^16)) ltac:(symmetry; apply csub16_mach; lia).
    pose proof (csub_le C2 ltac:(lia)) as CL2.
    zstep.
    setreg 10 (Z_to_bv 64 (adler32_combine_model ad1 ad2 len2))
      ltac:(f_equal; symmetry; apply MODEL; subst C1; destruct (Z.ltb_spec 65520 S1); lia).
    zstep.
    apply evtF_done. apply HK.
Qed.
End ZP_adlc.

(** The contract of adler32_combine_ ([k1] is the function's address, [d_4] the constant's), from the walk: the
    image's extent [IMG] and the constant's facts come from each build's link, by computation. *)
Theorem adler32_combine__w (segs : list Segment) (k1 d_4 : Z)
    (CODE : code_ok segs k1 (adler32_combine__items d_4))
    (RO4 : ro_bytes_b segs d_4 (cbytes (C8 (Z_to_bv 64 0xf00e10d2fc5cd%Z))) = true)
    (RG4 : ((0x10000 <=? d_4) && (d_4 + 0x1000 <=? 0x5f7000))%bool = true)
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000) = true) :
  adler32_combine__c.adler32_combine.adler32_combine_c segs k1.
Proof.
  apply Z.eqb_eq in IMG. apply andb_prop in RG4. destruct RG4 as [G1 G2].
  apply Z.leb_le in G1. apply Z.leb_le in G2.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         FR fc m ad1 ad2 len2 MI A0 A1 A2 R1 R2 RL RI.
  unfold adler32_combine__c.adler32_combine.ACK_ADLCOMB. rewrite IMG in RI.
  refine (adlc_main_w segs 0x10000 0x5f7000 k1 d_4 (proj1 CODE) (proj2 CODE) RO4 (conj G1 G2)
            (conj (proj1 (Z.leb_le 0 0x10000) eq_refl)
                  (proj1 (Z.leb_le (0x10000 + (0x5f7000 - 0x10000)) 0x7fff8000) eq_refl))
            RNG (fun res => adler32_combine__c.adler32_combine.ck_leaf_postA segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7
                              s8 s9 s10 s11 FR fc res m)
            ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            FR fc m ad1 ad2 len2 MI A0 A1 A2 R1 R2 RL RI _).
  intros res x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31. hnf. repeat eexists.
Qed.
