(* reloc-zl14c d5bf8fab656b3214b7da9694642d5f05 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import InitMem Z_kit Z_dview Zp_drep Zp_dkit Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zp_slow_kit Zp_fw_model Zp_fw_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FW_SLIDE : Z := 0x16b54.
Definition Z_SH1 : Z := 0x16bcc.
Definition Z_SH1X : Z := 0x16bec.
Definition Z_SH2 : Z := 0x16c14.
Definition Z_SH2X : Z := 0x16c34.

Lemma av8_blit_down : forall a N sofs n, 0 <= n -> n <= sofs -> sofs + n <= N -> N <= arr_len a ->
  av8 (arr_blit a 0 a sofs n) N = firstn (Z.to_nat n) (skipn (Z.to_nat sofs) (av8 a N)) ++ skipn (Z.to_nat n) (av8 a N).
Proof.
  intros a N sofs n Hn Hs HN HL. apply list_ext_nth.
  - rewrite length_app, length_firstn, !length_skipn, !av8_length. lia.
  - intros j Hj. rewrite av8_length in Hj.
    replace j with (Z.to_nat (Z.of_nat j)) at 1 by lia. rewrite av8_nth by lia. rewrite arr_get_blit. unfold arr_inb.
    destruct (Z_lt_le_dec (Z.of_nat j) n) as [C|C].
    + replace ((0 <=? Z.of_nat j) && (Z.of_nat j <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat j) && (Z.of_nat j <? arr_len a))) with true
        by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      rewrite nth_error_app1 by (rewrite length_firstn, length_skipn, av8_length; lia).
      rewrite nth_error_firstn. destruct (Nat.ltb_spec j (Z.to_nat n)); [|lia].
      rewrite nth_error_skipn. replace (Z.to_nat sofs + j)%nat with (Z.to_nat (sofs + (Z.of_nat j - 0))) by lia.
      rewrite av8_nth by lia. reflexivity.
    + replace ((0 <=? Z.of_nat j) && (Z.of_nat j <? 0 + Z.max 0 n) && ((0 <=? Z.of_nat j) && (Z.of_nat j <? arr_len a))) with false
        by (symmetry; rewrite !andb_false_iff, !Z.ltb_ge; lia).
      rewrite nth_error_app2 by (rewrite length_firstn, length_skipn, av8_length; lia).
      rewrite length_firstn, length_skipn, av8_length, nth_error_skipn.
      replace (Z.to_nat n + (j - Nat.min (Z.to_nat n) (Z.to_nat N - Z.to_nat sofs)))%nat with (Z.to_nat (Z.of_nat j)) by lia.
      rewrite av8_nth by lia. reflexivity.
Qed.

Lemma u8arr_join2z : forall m A (b1 b2 : list byte) n, Z.of_nat (length b1) = n ->
  rw_cells psegs m A [CB (Z.to_nat n) b1] -> u8arr psegs m (A + n) b2 -> u8arr psegs m A (b1 ++ b2).
Proof.
  intros m A b1 b2 n L H1 H2. apply u8arr_app. split; [eapply u8arr_of_rw_cells; exact H1| rewrite L; exact H2].
Qed.

Definition fw_slide4 (ws : Z) (s : deflate_state) (more : Z) : deflate_state :=
  set_block_start (set_strstart (set_match_start
    (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws (ws - more)))
    (wrap32 (ds_match_start s - ws))) (ds_strstart s - ws)) (ds_block_start s - ws).

Definition shpost (ws N : Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (pcx A : Z) (a' : arr) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x14 x15 m',
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz ws) x11 (wz (A - 2)) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch [(A, A + 2 * N)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ u8arr psegs m' A (u16s (av16 a' N)).

Lemma shm_mach : forall ws v, 0 <= ws <= 32768 -> 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? (v - ws) mod 18446744073709551616) + -1) mod 18446744073709551616) ((v - ws) mod 18446744073709551616)
  = shm ws v.
Proof.
  intros ws v Hws Hv. rewrite shm_small by lia. destruct (Z.leb_spec ws v) as [C|C].
  - rewrite (Z.mod_small (v - ws)) by lia. replace (v <? v - ws) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
  - replace ((v - ws) mod 18446744073709551616) with (v - ws + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? v - ws + 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

Lemma ms_mach : forall ws v, le4 (wz (bv_swrap 32 (bv_unsigned (sx32 (wz v)) - ws))) = le4 (wz (wrap32 (v - ws))).
Proof.
  intros ws v. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned, wrap32_mod.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul N.sub N.of_nat Pos.of_succ_nat].
  Z.div_mod_to_equations. lia.
Qed.

Section LOOPS.

Lemma shloop_h : forall (n : nat) (ws N k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= N -> 0 <= ws <= 32768 ->
  u8arr psegs m A (u16s (av16 a N)) -> arr_len a = N -> (forall i, 0 <= i < N -> 0 <= arr_get a i < 65536) ->
  mem_inv psegs m -> 2 <= A -> A + 2 * N < 2^62 ->
  evt psegs (shpost ws N x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc Z_SH1X A
                    (slide_hash_loop (Z.to_nat k) a k ws) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz ws) x11 (wz (A + 2 * (k - 1))) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz Z_SH1) fc None m (seg_rom psegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle Hws ARR LEN RNG MI A2 AH. unfold Z_SH1.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a N ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 2 * N)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  ld16 ARR a N A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach ws (arr_get a (k - 1)) Hws Rv).
  pose proof (shm_range ws (arr_get a (k - 1))) as Rs.
  st16 ARR a N A (k - 1) (shm ws (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a ws) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A + 2 * (k - 1 - 1))) by (f_equal; lia).
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) ws N (k - 1) _ A); [lia| lia| exact Hws| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  -
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A - 2)) by (f_equal; lia).
    apply evt_done. unfold shpost, Z_SH1X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.

Lemma shloop_p : forall (n : nat) (ws N k : Z) (a : arr) (A : Z)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= N -> 0 <= ws <= 32768 ->
  u8arr psegs m A (u16s (av16 a N)) -> arr_len a = N -> (forall i, 0 <= i < N -> 0 <= arr_get a i < 65536) ->
  mem_inv psegs m -> 2 <= A -> A + 2 * N < 2^62 ->
  evt psegs (shpost ws N x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc Z_SH2X A
                    (slide_hash_loop (Z.to_nat k) a k ws) m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz ws) x11 (wz (A + 2 * (k - 1))) (wz (A - 2)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz Z_SH2) fc None m (seg_rom psegs)).
Proof.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle Hws ARR LEN RNG MI A2 AH. unfold Z_SH2.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a N ltac:(lia)) as L16.
  pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(A, A + 2 * N)] m) as MU0. pose proof (wmono_refl psegs m) as WM0.
  ld16 ARR a N A (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. rewrite (shm_mach ws (arr_get a (k - 1)) Hws Rv).
  pose proof (shm_range ws (arr_get a (k - 1))) as Rs.
  st16 ARR a N A (k - 1) (shm ws (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a ws) by exact K1. cbv zeta.
  name_mem m1.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A + 2 * (k - 1 - 1))) by (f_equal; lia).
    eapply evt_mono.
    + eapply (IH (n - 1)%nat ltac:(lia) ws N (k - 1) _ A); [lia| lia| exact Hws| exact ARR| rewrite arr_len_set; exact LEN| | assumption| lia| lia].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rs| apply RNG; exact Hi].
    + intros ms' (x14' & x15' & m2 & -> & MU2 & WM2 & MI2 & ARR2). exists x14', x15', m2.
      split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]|].
      split; [exact MI2| exact ARR2].
  -
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (A + 2 * (k - 1) + -2)) with (wz (A - 2)) by (f_equal; lia).
    apply evt_done. unfold shpost, Z_SH2X. eexists _, _, m1.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption| exact ARR].
Qed.
End LOOPS.

