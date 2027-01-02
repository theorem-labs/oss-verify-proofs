(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2027-01: the licence lines above are added from the deleted file
   projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Rnd.v,
   SHA-256 63d1c50e00ea14d116fc591fd73112b7b8be0f142ed2f6a0007760d4dc2bbb68, with the same code but for folder names. *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope bv_scope.

(* sem727 (a worker Startup probe): the entry block at is also a function of the auxv's launch fields, the
   exec name and the gid (StackLayout.build_stack_bytes la ph entry sp top argv envp execfn uid gid hw draw), so the
   run's constants carry them too; the block's top is [ed_top run_draw].  The two old fields keep their names, so
   every consumer's [Context {RN__ : RunRnd}] is unchanged. *)
Class RunRnd : Type := mkRunRnd {
  run_draw : EntryDraw ; run_hw : word ;
  run_la : LaunchAuxv ; run_execfn : list byte ; run_gid : word }.

(* The run's constants as the launch fixes them (the donor's [run_launch_of], plus the draw and the hwcap). *)
Definition run_rnd_of (inp : ProcInput) (sp mbase : word) (draw : EntryDraw) : RunRnd :=
  {| run_draw := draw; run_hw := in_hwcap inp; run_la := launch_auxv inp sp mbase;
     run_execfn := in_execfn inp; run_gid := in_gid inp |}.

Definition run_rnd {RN__ : RunRnd} : bv 128 := ed_random run_draw.

Definition rnd_lo (r : bv 128) : word := bv_extract 0 64 r.
Definition rnd_hi (r : bv 128) : word := bv_extract 64 64 r.

Lemma Z_to_le_bytes_of_bytes : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. change (2 ^ Z.of_N 8)%Z with 256%Z in Rb.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with (2 ^ 8)%Z.
    rewrite <- Z.land_ones by lia. apply Z.bits_inj'. intros i Hi.
    rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.lt_ge_cases i 8).
    + rewrite Z.ones_spec_low by lia. rewrite (Z.testbit_neg_r _ (i - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
    + rewrite Z.ones_spec_high by lia. rewrite andb_false_r.
      symmetry. apply (Z.bits_above_log2 (bv_unsigned b) i); [lia|].
      destruct (Z.eq_dec (bv_unsigned b) 0) as [E|E]; [rewrite E; cbn; lia|].
      assert (Z.log2 (bv_unsigned b) < 8)%Z by (apply Z.log2_lt_pow2; lia). lia.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    apply Z.bits_inj'. intros i Hi.
    rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
    replace (i + 8 - 8)%Z with i by lia.
    rewrite (Z.bits_above_log2 (bv_unsigned b) (i + 8)); [reflexivity|lia|].
    destruct (Z.eq_dec (bv_unsigned b) 0) as [E|E]; [rewrite E; cbn; lia|].
    assert (Z.log2 (bv_unsigned b) < 8)%Z by (apply Z.log2_lt_pow2; lia). lia.
Qed.

Lemma le8_le_bytes_to_word : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le8, word_to_le_bytes, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 (bytes_le_to_Z bs)) with ((bytes_le_to_Z bs) mod 2^64)%Z.
  rewrite (Z_to_le_bytes_mod 8 _ 64) by lia. rewrite <- L. apply Z_to_le_bytes_of_bytes.
Qed.

Definition guard_bytes (g : word) : list byte := firstn 1 (le8 g) ++ [Z_to_bv 8 0] ++ skipn 2 (le8 g).
Definition guard_of (g : word) : word := le_bytes_to_word (guard_bytes g).

Lemma guard_bytes_length : forall g, length (guard_bytes g) = 8%nat.
Proof. intros g. unfold guard_bytes. rewrite !app_length, firstn_length, skipn_length, length_le8. reflexivity. Qed.

Lemma le8_guard_of : forall g, le8 (guard_of g) = guard_bytes g.
Proof. intros g. apply le8_le_bytes_to_word, guard_bytes_length. Qed.

Section WithRnd.
  Context {RN__ : RunRnd}.

  Definition rr_guard : word := guard_of (rnd_lo run_rnd).
  Definition rr_secret : word := rnd_hi run_rnd.
End WithRnd.
