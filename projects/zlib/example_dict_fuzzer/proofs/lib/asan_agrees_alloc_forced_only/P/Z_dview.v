(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/P/Z_dview.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_dview () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01K47Corelib4Init5Logic3and01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z2ltC47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00C4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Image5psegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem2waK47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega7EnvRing5PExpr03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega3Op201C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z;lt_ge_casesI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic3iffC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_at".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition zseq (n : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat n)).

Lemma zseq_length : forall n, length (zseq n) = Z.to_nat n.
Proof. intros. unfold zseq. rewrite length_map, length_seq. reflexivity. Qed.

Lemma zseq_nth : forall n i, 0 <= i < n -> nth_error (zseq n) (Z.to_nat i) = Some i.
Proof.
  intros n i H. unfold zseq. rewrite nth_error_map.
  rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq; lia).
  rewrite seq_nth by lia. cbn. f_equal. lia.
Qed.

Lemma map_zseq_nth : forall {X} (f : Z -> X) n i, 0 <= i < n -> nth_error (map f (zseq n)) (Z.to_nat i) = Some (f i).
Proof. intros X f n i H. rewrite nth_error_map, zseq_nth by exact H. reflexivity. Qed.

Lemma list_ext_nth : forall {X} (l1 l2 : list X), length l1 = length l2 ->
  (forall k, (k < length l1)%nat -> nth_error l1 k = nth_error l2 k) -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] HL H; cbn in HL; try lia; [reflexivity|].
  f_equal.
  - specialize (H 0%nat ltac:(cbn; lia)). cbn in H. congruence.
  - apply IH; [lia|]. intros k Hk. apply (H (S k)). cbn. lia.
Qed.

Lemma upd_map_zseq : forall {X} (f g : Z -> X) n i x, 0 <= i < n ->
  g i = x -> (forall j, 0 <= j < n -> j <> i -> g j = f j) ->
  upd (map f (zseq n)) (Z.to_nat i) x = map g (zseq n).
Proof.
  intros X f g n i x Hi Gi Gj. apply list_ext_nth.
  - rewrite upd_length, !length_map. reflexivity.
  - intros k Hk. rewrite upd_length, length_map, zseq_length in Hk.
    replace k with (Z.to_nat (Z.of_nat k)) by lia.
    rewrite (map_zseq_nth g n (Z.of_nat k)) by lia.
    destruct (Nat.eq_dec (Z.to_nat (Z.of_nat k)) (Z.to_nat i)) as [E|NE].
    + rewrite E, nth_error_upd_same by (rewrite length_map, zseq_length; lia).
      replace (Z.of_nat k) with i by lia. congruence.
    + rewrite nth_error_upd_other by (intros E; apply NE; symmetry; exact E).
      rewrite (map_zseq_nth f n (Z.of_nat k)) by lia. f_equal. symmetry. apply Gj; lia.
Qed.

Lemma le1_wz_mod : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = le1 (wz v).
Proof.
  intros w v H. unfold le1. rewrite <- (Z_to_le_bytes_mod 1 (bv_unsigned w) 8), <- (Z_to_le_bytes_mod 1 (bv_unsigned (wz v)) 8) by (cbn; lia).
  f_equal. rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^8 * 2^56). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma le2_wz_mod : forall (w : word) v, bv_unsigned w mod 2^16 = v mod 2^16 -> le2 w = le2 (wz v).
Proof.
  intros w v H. unfold le2. rewrite <- (Z_to_le_bytes_mod 2 (bv_unsigned w) 16), <- (Z_to_le_bytes_mod 2 (bv_unsigned (wz v)) 16) by (cbn; lia).
  f_equal. rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^16 * 2^48). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma le4_wz_mod : forall (w : word) v, bv_unsigned w mod 2^32 = v mod 2^32 -> le4 w = le4 (wz v).
Proof.
  intros w v H. unfold le4. rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned w) 32), <- (Z_to_le_bytes_mod 4 (bv_unsigned (wz v)) 32) by (cbn; lia).
  f_equal. rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^32 * 2^32). rewrite Z.rem_mul_r by lia. rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma u16s_upd_le2 : forall ws i (w w' : word), le2 w = le2 w' -> u16s (upd ws i w) = u16s (upd ws i w').
Proof.
  induction ws as [|x ws IH]; intros [|i] w w' E; cbn [upd u16s]; try reflexivity.
  - rewrite E. reflexivity.
  - rewrite (IH i w w' E). reflexivity.
Qed.

Lemma u32s_upd_le4 : forall ws i (w w' : word), le4 w = le4 w' -> u32s (upd ws i w) = u32s (upd ws i w').
Proof.
  induction ws as [|x ws IH]; intros [|i] w w' E; cbn [upd u32s]; try reflexivity.
  - rewrite E. reflexivity.
  - rewrite (IH i w w' E). reflexivity.
Qed.

Definition av8 (a : arr) (n : Z) : list byte := map (fun i => Z_to_bv 8 (arr_get a i)) (zseq n).
Definition av16 (a : arr) (n : Z) : list word := map (fun i => wz (arr_get a i)) (zseq n).
Definition av32 (a : arr) (n : Z) : list word := map (fun i => wz (arr_get a i)) (zseq n).

Definition ctw (fc dl : arr) (k : Z) : word := wz (if Z.even k then arr_get fc (k / 2) else arr_get dl (k / 2)).
Definition avct (fc dl : arr) (n : Z) : list word := map (ctw fc dl) (zseq (2 * n)).

Lemma av8_length : forall a n, length (av8 a n) = Z.to_nat n.
Proof. intros. unfold av8. rewrite length_map. apply zseq_length. Qed.
Lemma av16_length : forall a n, length (av16 a n) = Z.to_nat n.
Proof. intros. unfold av16. rewrite length_map. apply zseq_length. Qed.
Lemma av32_length : forall a n, length (av32 a n) = Z.to_nat n.
Proof. intros. unfold av32. rewrite length_map. apply zseq_length. Qed.
Lemma avct_length : forall fc dl n, length (avct fc dl n) = Z.to_nat (2 * n).
Proof. intros. unfold avct. rewrite length_map. apply zseq_length. Qed.

Lemma av8_zlength : forall a n, 0 <= n -> Z.of_nat (length (av8 a n)) = n.
Proof. intros. rewrite av8_length. lia. Qed.
Lemma av16_zlength : forall a n, 0 <= n -> Z.of_nat (length (u16s (av16 a n))) = 2 * n.
Proof. intros. rewrite u16s_length, av16_length. lia. Qed.
Lemma av32_zlength : forall a n, 0 <= n -> Z.of_nat (length (av32 a n)) = n.
Proof. intros. rewrite av32_length. lia. Qed.
Lemma avct_zlength : forall fc dl n, 0 <= n -> Z.of_nat (length (u16s (avct fc dl n))) = 4 * n.
Proof. intros. rewrite u16s_length, avct_length. lia. Qed.

Lemma av8_nth : forall a n i, 0 <= i < n -> nth_error (av8 a n) (Z.to_nat i) = Some (Z_to_bv 8 (arr_get a i)).
Proof. intros. unfold av8. apply (map_zseq_nth (fun i => Z_to_bv 8 (arr_get a i))). assumption. Qed.
Lemma av16_nth : forall a n i, 0 <= i < n -> nth_error (av16 a n) (Z.to_nat i) = Some (wz (arr_get a i)).
Proof. intros. unfold av16. apply (map_zseq_nth (fun i => wz (arr_get a i))). assumption. Qed.
Lemma av32_nth : forall a n i, 0 <= i < n -> nth_error (av32 a n) (Z.to_nat i) = Some (wz (arr_get a i)).
Proof. intros. unfold av32. apply (map_zseq_nth (fun i => wz (arr_get a i))). assumption. Qed.

Lemma ctw_fc : forall fc dl i, ctw fc dl (2 * i) = wz (arr_get fc i).
Proof.
  intros. unfold ctw. rewrite Z.even_mul. cbn [Z.even orb].
  replace (2 * i / 2) with i by (rewrite Z.mul_comm, Z.div_mul; lia). reflexivity.
Qed.
Lemma ctw_dl : forall fc dl i, ctw fc dl (2 * i + 1) = wz (arr_get dl i).
Proof.
  intros. unfold ctw. rewrite Z.even_add, Z.even_mul. cbn [Z.even orb Bool.eqb].
  replace ((2 * i + 1) / 2) with i by (rewrite Z.mul_comm, Z.div_add_l by lia; change (1 / 2) with 0; lia). reflexivity.
Qed.

Lemma avct_nth_fc : forall fc dl n i, 0 <= i < n ->
  nth_error (avct fc dl n) (Z.to_nat (2 * i)) = Some (wz (arr_get fc i)).
Proof. intros. unfold avct. rewrite (map_zseq_nth (ctw fc dl)) by lia. rewrite ctw_fc. reflexivity. Qed.
Lemma avct_nth_dl : forall fc dl n i, 0 <= i < n ->
  nth_error (avct fc dl n) (Z.to_nat (2 * i + 1)) = Some (wz (arr_get dl i)).
Proof. intros. unfold avct. rewrite (map_zseq_nth (ctw fc dl)) by lia. rewrite ctw_dl. reflexivity. Qed.

Lemma av8_upd : forall a n i v, 0 <= i < n -> n <= arr_len a ->
  upd (av8 a n) (Z.to_nat i) (Z_to_bv 8 v) = av8 (arr_set a i v) n.
Proof.
  intros a n i v Hi Hn. unfold av8. apply upd_map_zseq; [exact Hi| |].
  - rewrite arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. rewrite arr_get_set_other by lia. reflexivity.
Qed.
Lemma av16_upd : forall a n i v, 0 <= i < n -> n <= arr_len a ->
  upd (av16 a n) (Z.to_nat i) (wz v) = av16 (arr_set a i v) n.
Proof.
  intros a n i v Hi Hn. unfold av16. apply upd_map_zseq; [exact Hi| |].
  - rewrite arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. rewrite arr_get_set_other by lia. reflexivity.
Qed.
Lemma av32_upd : forall a n i v, 0 <= i < n -> n <= arr_len a ->
  upd (av32 a n) (Z.to_nat i) (wz v) = av32 (arr_set a i v) n.
Proof. exact av16_upd. Qed.

Lemma even_div2_cases : forall j, 0 <= j -> (Z.even j = true /\ j = 2 * (j / 2)) \/ (Z.even j = false /\ j = 2 * (j / 2) + 1).
Proof.
  intros j Hj. pose proof (Z.div_mod j 2 ltac:(lia)) as D. pose proof (Z.mod_pos_bound j 2 ltac:(lia)) as R.
  rewrite Zeven_mod. destruct (Z.eqb_spec (j mod 2) 0); [left| right]; split; try reflexivity; lia.
Qed.

Lemma avct_upd_fc : forall fc dl n i v, 0 <= i < n -> n <= arr_len fc ->
  upd (avct fc dl n) (Z.to_nat (2 * i)) (wz v) = avct (arr_set fc i v) dl n.
Proof.
  intros fc dl n i v Hi Hn. unfold avct. apply upd_map_zseq; [lia| |].
  - rewrite ctw_fc, arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. unfold ctw. destruct (even_div2_cases j ltac:(lia)) as [[E D]|[E D]]; rewrite E; [|reflexivity].
    rewrite arr_get_set_other by lia. reflexivity.
Qed.
Lemma avct_upd_dl : forall fc dl n i v, 0 <= i < n -> n <= arr_len dl ->
  upd (avct fc dl n) (Z.to_nat (2 * i + 1)) (wz v) = avct fc (arr_set dl i v) n.
Proof.
  intros fc dl n i v Hi Hn. unfold avct. apply upd_map_zseq; [lia| |].
  - rewrite ctw_dl, arr_get_set_same by lia. reflexivity.
  - intros j Hj Hne. unfold ctw. destruct (even_div2_cases j ltac:(lia)) as [[E D]|[E D]]; rewrite E; [reflexivity|].
    rewrite arr_get_set_other by lia. reflexivity.
Qed.

Lemma arr_slice_nat_nth_error : forall {X} n (a : parr X) ofs k, (k < n)%nat ->
  nth_error (arr_slice_nat a ofs n) k = Some (arr_get a (ofs + Z.of_nat k)).
Proof.
  induction n as [|n IH]; intros a ofs k Hk; [lia|]. cbn [arr_slice_nat]. destruct k as [|k]; cbn [nth_error].
  - f_equal. f_equal. lia.
  - rewrite IH by lia. f_equal. f_equal. lia.
Qed.

Lemma av8_slice : forall a N k n, 0 <= k -> 0 <= n -> k + n <= N ->
  firstn (Z.to_nat n) (skipn (Z.to_nat k) (av8 a N)) = map (Z_to_bv 8) (arr_slice a k n).
Proof.
  intros a N k n Hk Hn HN. apply list_ext_nth.
  - rewrite length_firstn, length_skipn, av8_length, length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia.
  - intros j Hj. rewrite length_firstn, length_skipn, av8_length in Hj.
    rewrite nth_error_firstn. destruct (Nat.ltb_spec j (Z.to_nat n)) as [Hjn|]; [|lia].
    rewrite nth_error_skipn. replace (Z.to_nat k + j)%nat with (Z.to_nat (k + Z.of_nat j)) by lia.
    rewrite av8_nth by lia. rewrite nth_error_map. unfold arr_slice. rewrite arr_slice_nat_nth_error by lia. reflexivity.
Qed.

Lemma av8_write : forall m A a n i (b : byte) v,
  u8arr psegs m A (av8 a n) -> 0 <= i < n -> n <= arr_len a -> b = Z_to_bv 8 v ->
  u8arr psegs (write_to_mem m (wa (A + i)) [b]) A (av8 (arr_set a i v) n).
Proof.
  intros m A a n i b v ARR Hi Hn ->. rewrite <- av8_upd by assumption.
  apply u8arr_write; [exact ARR|]. rewrite av8_length. lia.
Qed.

Lemma av16_write : forall m A a n i (w : word) v,
  u16arr psegs m A (av16 a n) -> 0 <= i < n -> n <= arr_len a -> le2 w = le2 (wz v) ->
  u16arr psegs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (av16 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite <- av16_upd by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write psegs); [exact ARR|]. rewrite av16_length. lia.
Qed.

Lemma av32_write : forall m A a n i (w : word) v,
  u32arr psegs m A (av32 a n) -> 0 <= i < n -> n <= arr_len a -> le4 w = le4 (wz v) ->
  u32arr psegs (write_to_mem m (wa (A + 4 * i)) (le4 w)) A (av32 (arr_set a i v) n).
Proof.
  intros m A a n i w v ARR Hi Hn E. rewrite <- av32_upd by assumption.
  pose proof (u32arr_write psegs m A (av32 a n) i w ARR ltac:(rewrite av32_length; lia)) as W.
  unfold u32arr in *. rewrite <- (u32s_upd_le4 _ _ w (wz v) E). rewrite upd_length in *. exact W.
Qed.

Lemma avct_write_fc : forall m A fc dl n i (w : word) v,
  u16arr psegs m A (avct fc dl n) -> 0 <= i < n -> n <= arr_len fc -> le2 w = le2 (wz v) ->
  u16arr psegs (write_to_mem m (wa (A + 2 * (2 * i))) (le2 w)) A (avct (arr_set fc i v) dl n).
Proof.
  intros m A fc dl n i w v ARR Hi Hn E. rewrite <- avct_upd_fc by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write psegs); [exact ARR|]. rewrite avct_length. lia.
Qed.

Lemma avct_write_dl : forall m A fc dl n i (w : word) v,
  u16arr psegs m A (avct fc dl n) -> 0 <= i < n -> n <= arr_len dl -> le2 w = le2 (wz v) ->
  u16arr psegs (write_to_mem m (wa (A + 2 * (2 * i + 1))) (le2 w)) A (avct fc (arr_set dl i v) n).
Proof.
  intros m A fc dl n i w v ARR Hi Hn E. rewrite <- avct_upd_dl by assumption.
  unfold u16arr. rewrite <- (u16s_upd_le2 _ _ w (wz v) E).
  apply (u16arr_write psegs); [exact ARR|]. rewrite avct_length. lia.
Qed.

Definition agree_on (lo hi : Z) (m m' : mem) : Prop :=
  forall a, lo <= a < hi -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Lemma agree_on_sub : forall lo hi lo' hi' m m', agree_on lo hi m m' -> lo <= lo' -> hi' <= hi -> agree_on lo' hi' m m'.
Proof. intros lo hi lo' hi' m m' H H1 H2 a Ha. apply H. lia. Qed.

Lemma bytes_at_agree : forall m m' A bs, bytes_at psegs m A bs -> agree_on A (A + Z.of_nat (length bs)) m m' -> bytes_at psegs m' A bs.
Proof.
  intros m m' A bs (H1 & H2 & H) AG. split; [exact H1|]. split; [exact H2|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. destruct (AG (A + Z.of_nat i) ltac:(lia)) as [E _]. rewrite E. reflexivity.
Qed.

Lemma wr_at_agree : forall m m' A n, wr_at psegs m A n -> agree_on A (A + n) m m' -> wr_at psegs m' A n.
Proof.
  intros m m' A n (H1 & H2 & H) AG. split; [exact H1|]. split; [exact H2|].
  intros i Hi. destruct (AG (A + i) ltac:(lia)) as [_ W]. apply W, H, Hi.
Qed.

Lemma rw_cells_agree : forall m m' A cs, rw_cells psegs m A cs -> agree_on A (A + Z.of_nat (cells_size cs)) m m' -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - apply (bytes_at_agree m); [exact Hb|]. rewrite cells_bytes_length by exact Hwf. exact AG.
  - apply (wr_at_agree m); assumption.
Qed.

Lemma u8arr_agree : forall m m' A bs, u8arr psegs m A bs -> agree_on A (A + Z.of_nat (length bs)) m m' -> u8arr psegs m' A bs.
Proof. intros m m' A bs [Hb Hw] AG. split; [apply (bytes_at_agree m)| apply (wr_at_agree m)]; assumption. Qed.

Lemma u16arr_agree : forall m m' A ws, u16arr psegs m A ws -> agree_on A (A + 2 * Z.of_nat (length ws)) m m' -> u16arr psegs m' A ws.
Proof.
  intros m m' A ws H AG. unfold u16arr in *. apply (u8arr_agree m); [exact H|].
  rewrite u16s_length. replace (Z.of_nat (2 * length ws)) with (2 * Z.of_nat (length ws)) by lia. exact AG.
Qed.

Lemma u32arr_agree : forall m m' A ws, u32arr psegs m A ws -> agree_on A (A + 4 * Z.of_nat (length ws)) m m' -> u32arr psegs m' A ws.
Proof.
  intros m m' A ws [Hb Hw] AG. split.
  - apply (bytes_at_agree m); [exact Hb|]. rewrite u32s_length. replace (Z.of_nat (4 * length ws)) with (4 * Z.of_nat (length ws)) by lia. exact AG.
  - apply (wr_at_agree m); assumption.
Qed.

Lemma agree_on_munch : forall W m m' lo hi, munch W m m' -> wmono psegs m m' -> 0 <= lo -> hi <= 2^64 ->
  disjoint_from W lo (hi - lo) -> agree_on lo hi m m'.
Proof.
  intros W m m' lo hi MU WM Hlo Hhi D a Ha. split; [|apply WM].
  apply MU. rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D| lia].
Qed.

Lemma u16arr_transport : forall W m m' A ws,
  u16arr psegs m A ws -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W A (2 * Z.of_nat (length ws)) -> u16arr psegs m' A ws.
Proof.
  intros W m m' A ws H MU WM D. unfold u16arr in *. eapply u8arr_transport; eauto.
  rewrite u16s_length. replace (Z.of_nat (2 * length ws)) with (2 * Z.of_nat (length ws)) by lia. exact D.
Qed.

Lemma wr_at_app : forall m a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at psegs m a (n1 + n2) <-> wr_at psegs m a n1 /\ wr_at psegs m (a + n1) n2.
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_dview ()) [] "p%1p%2p%3p'2g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1O1S14O1O1O1S15O1S16O1g002;Q10Q11Q14O1O1S17O1S18pB1000g002]S19Q19Q19g003;S1:g003WS1;f1O2S1<Q1<g0045S1=g004PS1>Q1:Q1;f4O2S1?Q1>Q1:g004kS1@f4Q1@f3f2O2S1AO2g005Hg005eS1BQ12Q13O1O1S1CQ1BQ15O1S1DO2S1EO2Q19Q1>Q1:Q1;f0O2S1Fg006CS1Gf0Q1@f4f3O2S1HO2O2g006_S1Ig0078S1JQ18g007RS1Kg008OS1Lf7g009mS1MQ1@f6f1O2O1O3g00;FS1NQ17O1S1OO3O1S1PpB1000i201ipB1120O2O2S1QQ1>Q1>Q1:Q1;f5O2S1RQ1>Q1:Q1@f5f4O2S1SQ1EO2Q19Q1>Q1FQ1Gf0f5O2O2S1TQ1IQ1JQ18Q1KQ1Lf8Q1MQ1@f7f1O2O1O3Q1OO3O1S1UpB1000pB1120O2O2S1VQ1>Q1:Q1;Q1SO2Q1>Q1:Q1@Q1Sf3O2Q1EO2Q19Q1>Q1FQ1Gf0f4O2O2S1WQ1IQ1JQ18Q1KQ1Lf8Q1MQ1@Q1@f7f6O2S1Xf1O2O1O3Q1OO3O1pB1000pB1120O2O2S1YO2pB1000Q1>Q1>Q1?Q1>Q1:Q1HQ1EO2Q19Q1WQ1PpB1000pB1120O2O2Q1>Q1:Q1;Q1HO2Q1>Q1:Q1@Q1Hf2O2Q1EO2Q19Q1>Q1FQ1Gf0f3O2O2Q1IQ1JQ18Q1KQ1Lf7Q1MQ1@Q1@f6f5O2S1Zf1O2O1O3Q1OO3O1pB1000pB1120O2O2O2S1[Q1>Q1RQ1>Q1:Q1@f5Q1HO2Q1EO2Q19Q1>Q1FQ1Gf0Q1SO2O2Q1UpB1000pB1120O2S1\O2pB1000Q1QQ1>Q1RQ1\Q1>Q1>Q1:Q1;f6O2S1]Q1>Q1:Q1ZQ1EO2Q19Q1>Q1FQ1Gf0f6O2O2Q1IQ1JQ18Q1KQ1Lf9Q1MQ1@f8f1O2O1O3Q1OO3O1S1^pB1000pB1120O2O2Q1>Q1:Q1;Q1ZO2Q1>Q1:Q1@Q1Zf4O2Q1EO2Q19Q1TQ1IQ1JQ18Q1KQ1Lf9Q1MQ1@Q1@f8f7O2S1_f1O2O1O3Q1OO3O1pB1000pB1120O2O2O2f0Q1:Q1;f7O2S1`Q1>Q1:Q1@f8Q1XO2Q1EO2Q19Q1>Q1FQ1Gf0Q1_O2O2Q1IQ1JQ18Q1KQ1Lf;Q1MQ1@f:f1O2O1O3Q1OO3O1S1apB1000pB1120O2Q1>Q1:Q1@f9Q1_O2Q1EO2Q19Q1>Q1FQ1Gf0Q1@f9f8O2S1bO2O2Q1IQ1JQ18Q1KQ1Lf<Q1MQ1@f;f1O2O1O3Q1OO3O1pB1000pB1120Q1>Q1>Q1:Q1;f:O2S1cQ1>Q1:Q1@f:f9O2S1dQ1EO2Q19Q1>Q1FQ1Gf0f:O2O2Q1IQ1JQ18Q1KQ1Lf=Q1MQ1@f<f1O2O1O3Q1OO3O1S1epB1000pB1120O2O2Q1>Q1:Q1;Q1dO2Q1>Q1:Q1@Q1df8O2Q1EO2Q19Q1>Q1FQ1Gf0f9O2O2Q1IQ1JQ18Q1KQ1Lf=Q1MQ1@Q1@f<f;O2S1ff1O2O1O3Q1OO3O1pB1000pB1120O2O2O2f0Q1:Q1@f;Q1dO2Q1EO2Q19Q1>Q1FQ1Gf0Q1fO2O2Q1IQ1JQ18Q1KQ1Lf?Q1MQ1@f>f1O2S1gO1O3Q1OO3O1S1hpB1000pB1120Q1=Q1>Q1:Q1;f=O2S1iQ1>Q1:Q1@f=f<O2S1jQ1EO2S1kQ19Q1>Q1FQ1Gf0f=O2O2S1lQ1IQ1JQ18Q1KQ1Lf@Q1MQ1@f?f1O2O1O3Q1OO3O1pB1000pB1120S1mO2S1nO2Q1>Q1:Q1;Q1jO2S1oQ1>Q1:Q1@Q1jf;O2Q1EO2S1pQ19Q1>Q1FQ1Gf0f<O2O2S1qQ1IQ1JQ18Q1KQ1Lf@Q1MQ1@Q1@f?f>O2f1O2S1rO1O3Q1OO3O1pB1000pB1120S1sO2S1tO2S1uQ1=Q1iQ1ng00;hQ1CQ1DO2S1vQ1GQ1;Q1CO2S1wQ1:Q1;Q1DO2Q1GQ1;Q1EO2pB1000S1xpB1000S1yQ1:Q1;Q1CO2S1zg00<PS1{g00<lQ1CQ1Df1O3pB0000i212HapB0121S1|Q1zQ1{Q1:Q1;Q1EO2pB1000pB1121S1}f1g00=PS1~g00=jg00>PQ1;Q1CO2O2Q1weO1S20Q1xQ19g00?1S21g00?QS22O1g00@=S23Q22O1g00@]S24Q19f1O2g00A;S25Q19O1g00AYS26g00B=S27Q19O1g00BhS28g00CGS29Q29g00CgS2:g00DGS2;Q27Q19O1Q28Q29Q29Q2:g00DkS2<Q19g00EVS2=Q19Q1;O2S2>g00F9S2?g00F`S2@Q19Q13O2S2AO4g00GCS2BO7S2CQ1NQ29O1Q2CO8g00GcQ27Q19O1Q2:O2S2Dg00HEf0f2Q1~g00I7S2Eg00IWS2FO2Q1JQ2Eg00J7f0f2O2Q2FO3dg00JcQ19Q1;f1O3O4S2Gi224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125S2HQ19Q1FQ1<pB1000pB1125S2If0fAf9O2i267__arithpB2126i276__sat4pB2127i286__sat3pB2128pB2127Q1=Q1kQ1mQ1vQ1yQ1|Q1}Q20Q1xQ19Q19Q19g00KBS2JQ22g00KbS2Kg00LNS2LQ19g00M7S2MQ19g00M`S2NQ2Ng00N?S2OO1O1S2PO2Q2LQ19Q2MQ19Q2NQ2OO1O2Q2MQ19Q2OO2O3S2QO3g00N^S2RO2Q21Q22O1O3S2SQ23Q22O1g00OJS2TQ19Q24Q19f2O2S2Uf1Q24Q19f3O2O4S2VQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19g00OhS2WQ19Q2AQ2WQ19Q2@Q19Q12Q13O1O2S2XQ2@Q19g00PKQ13O1O2S2YO3S2ZO3S2[Q2?g00Q0Q19Q2=Q19Q1CO2Q16O3S2\O4Q2BO7S2]Q1NQ29O1Q26Q27Q19O1Q28Q29Q29Q2:Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2>Q2?Q2YO4Q2BO7S2^Q1NQ29O1Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2WQ19Q2AQ2XO3S2_Q2?Q2\O4Q2BO7O8O8Q2DQ2GpB2122pB2123pB2124pB0125i294__x2pB0129i2:4__x3pB012:Q19Q19Q19Q1:Q1@f0Q1@f1f2O2S2`O2S2aQ1EO2S2bQ1:Q1;f3O2S2cQ1:Q1@f2f3O2S2dQ1EO2pB1000pB1000pB1125pB1129pB112:f0f?f@fAf5f=O5pB2126pB2127pB2128pB2127Q19Q1lf2f1Q1vQ1yQ1|Q1}Q20Q1xQ19Q19Q19Q2SQ23Q22O1Q2VQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:g00QSS2eQ27Q19O1Q28Q29Q29Q2:Q2CQ2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2Ag00R7S2fQ2XO4Q2BO7S2gO7S2hQ1NQ29O1Q26Q27Q19O1Q28Q29Q29Q2:Q2^Q1NQ29O1Q2eQ27Q19O1Q28Q29Q29Q2:Q2CQ2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2AQ2fQ2ZO4Q2BO7S2iO7O8O8Q2DQ2GpB2122pB2123pB2124pB0125pB0129pB012:Q19Q19Q19Q1>Q1FQ1Gf0f1O2S2jO2Q2cQ1>Q1:Q1;f2O2S2kQ1Gf2Q1@f3f4O2O2O2pB1000pB1000pB1125pB1129pB112:f0fAfBf5f4f?O5pB2126pB2127pB2128pB2127O2i2;2HipB012;pB0120O4O4Q1=Q1oQ1tQ1vQ1yQ1|Q1}Q20Q1xQ19Q19Q2SQ23Q22O1Q2TQ19Q2Uf1g00R^Q19O1O4S2lQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:Q2CQ1NQ29O1Q26Q27Q19O1Q28Q29Q29Q2:Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2>Q2?Q2XO4Q2BO7S2mQ1NQ29O1Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2>Q2?Q2_O4Q2BO7S2nO8O8Q2DQ2GpB2122pB2123pB2124pB0125pB0129Q19Q19Q1FQ2kQ1:Q1;Q2dO2S2opB1000pB1000pB1125pB1129f0f@fAf9f>O4pB2126pB2127pB2128pB2127Q1=Q1pQ1sQ1vQ1yQ1|Q1}Q20Q1xQ19Q19Q19Q21Q22O1Q23Q22O1Q2VQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:Q2]Q1NQ29O1Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2WQ19Q2_Q2YO3S2pQ2?Q2\O4Q2BO7S2qO8Q2DQ2GpB2122pB2123pB2124pB0125pB0129pB012:Q19Q19Q19Q2bQ1:Q1@Q2`f3O2Q1EO2pB1000pB1125pB1129pB112:f0f?f@fAf5O4pB2126pB2127pB2128pB2127Q19Q1qQ1vQ1yQ1|Q1}Q20Q1xQ19Q19Q19Q21Q22O1Q23Q22O1Q2VQ25Q19O1Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2[g00S<S2rQ2pO4Q2BO7Q2DQ2GpB2122pB2123pB2124pB0125pB0129pB012:Q19Q19Q19Q1JQ19Q2aQ1@Q1@f0f1O2S2sf2O2S2tO3pB1125pB1129pB112:f0f5fBfCO3pB2126pB2127pB2128pB2127Q1JQ19Q1@f?Q1gO2Q1rO3g00ScS2uQ19Q1@f@Q1@f?f2O2S2vO2Q19Q1IQ1JQ18Q1KQ1LfBQ1Mf0O1O3Q1OO3O1i2<1zpB012<f3Q2vQ1vQ1yQ1|Q1}Q20Q1xQ19Q19Q19Q2JQ22Q2KQ2LQ19Q2MQ19Q2NQ2PO1O2Q2QO3Q2RO2Q21Q22O1O3Q23Q22O1Q2VQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:Q2eQ27Q19O1Q28Q29Q29Q2:Q2mQ2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2XQ2fQ2YO4Q2BO7O7Q1NQ29O1Q26Q27Q19O1Q28Q29Q29Q2:Q2CQ1NQ29O1Q2eQ27Q19O1Q28Q29Q29Q2:Q2nQ2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2_Q2fQ2WQ19Q2AQ2YO3S2wO4Q2BO7O7O8O8Q2DQ2GpB2122pB2123pB2124pB0125pB0129pB012:Q19Q19Q19Q1>Q1<Q1Gf1f2O2O2Q1<Q1>Q2oQ1GQ2dQ1@f2f4O2O2O2pB1000pB1000pB1125pB1129pB112:f0fBf6fCf5fAO5pB2126pB2127pB2128pB2127O2Q1@Q1@f@f?O2S2xf2O2f0O6i2=2H0pB212=pB012;pB0120O4O4O4i2>1HpB012>i2?2HbpB012?f1f0O2n2001000010121000000pB012=pB0121f1f0O2n2011000010121000000pB012=Q1[Q1>Q1VQ1YQ1>Q1]Q1>Q1:Q1@f6Q1SO2Q1EO2Q19Q1>Q1FQ1Gf0Q1ZO2O2Q1^pB1000pB1120O2O2f0Q1>Q1`Q1>Q1:Q1XQ1EO2Q19Q1>Q1FQ1Gf0f7O2O2Q1IQ1JQ18Q1KQ1Lf:Q1MQ1@f9f1O2O1O3Q1OO3O1pB1000pB1120O2O2Q1>Q1:Q1;f8O2Q1>Q1:Q1_Q1EO2Q19Q1>Q1FQ1Gf0f8O2O2S2yQ1apB1000pB1120O2Q1>Q1:Q1;Q1bO2Q1>Q1:Q1@Q1bf7O2Q1EO2Q19Q2yQ1IQ1JQ18Q1KQ1Lf<Q1MQ1@Q1@f;f:O2S2zf1O2O1O3Q1OO3O1pB1000pB1120O2O2Q1>Q1cQ1>Q1:Q1@f:Q1bO2Q1EO2Q19Q1>Q1FQ1Gf0Q1dO2O2Q1epB1000pB1120O2O2pB1000f0Q1cQ1>Q1:Q2zQ1EO2Q19Q1>Q1FQ1Gf0f;O2O2Q1IQ1JQ18Q1KQ1Lf>Q1MQ1@f=f1O2O1O3Q1OO3O1pB1000pB1120O2Q1>Q1:Q1fQ1EO2Q19Q1qQ1hpB1000pB1120Q1uQ1>Q1:Q1;f>O2Q1>Q1:Q1@f>Q1jO2Q1EO2Q19Q1>Q1FQ1Gf0Q1@f>f=O2S2{O2O2Q1IQ1JQ18Q1KQ1LfAQ1MQ1@f@f1O2O1O3Q1OO3O1pB1000pB1120O2O2pB1000f0Q1:Q2{Q1EO2Q19Q1>Q1FQ1Gf0f?O2O2S2|Q1IQ1JQ18Q1KQ1LfBQ1MQ1@fAf1O2O1O3Q1OO3O1pB1000pB1120Q1>Q1:Q1;Q2xO2Q1>Q1:Q1@Q2xf>O2Q1EO2Q19Q2|Q1IQ1JQ18Q1KQ1LfCQ1MQ1@Q1@fBfAO2S2}f1O2O1O3Q1OO3O1pB1000pB1120O2O2Q1>Q1:Q1;Q1@fAf@O2S2~O2Q1>Q1:Q1@Q2~f?O2Q1EO2Q19Q1>Q1FQ1Gf0f@O2O2Q1IQ1JQ18Q1KQ1LfDQ1MQ1@Q1@fCfBO2S30f1O2O1O3Q1OO3O1pB1000pB1120O2Q1>Q1:Q1;fBO2Q1>Q1:Q1@fBQ2~O2Q1EO2Q19Q1>Q1FQ1Gf0Q2}O2O2Q1IQ1JQ18Q1KQ1LfEQ1MQ1@fDf1O2O1O3Q1OO3O1pB1000pB1120O2O2f0Q1:Q1;Q30O2Q1>Q1:Q1@Q1@fDfCO2fBO2Q1EO2Q19Q1>Q1FQ1Gf0fCO2O2Q1IQ1JQ18Q1KQ1LfGQ1MQ1@Q1@fFfEO2S31f1O2O1O3Q1OO3O1pB1000pB1120O2Q1>Q1:Q1@Q1@fEfDO2S32fCO2Q1EO2Q19Q1>Q1FQ1Gf0fDO2O2Q1IQ1JQ18Q1KQ1LfHQ1MQ1@Q1@fGfFO2S33f1O2O1O3Q1OO3O1pB1000pB1120Q1>Q1:Q1;fFO2Q1>Q1:Q1@fFQ32O2Q1EO2Q19Q1>Q1FQ1Gf0Q31O2O2Q1IQ1JQ18Q1KQ1LfIQ1MQ1@fHf1O2O1O3Q1OO3O1pB1000pB1120O2O2f0Q1:Q1@Q33fEO2Q1EO2Q19Q1>Q1FQ1Gf0fGO2O2Q1IQ1JQ18Q1KQ1LfKQ1MQ1@Q1@fJfIO2f1O2O1O3Q1OO3O1pB1000pB1120Q1=Q1:Q1;fIO2Q1>Q1:Q1@fIQ1@fHfGO2O2Q1EO2S34Q19Q1>Q1FQ1Gf0Q1@fIfHO2O2O2S35Q1IQ1JQ18Q1KQ1LfLQ1MQ1@fKf1O2O1O3Q1OO3O1pB1000pB1120S36O2Q1vQ1yQ1|Q1}Q20Q1xQ2HQ2If0fMfBO2pB2126pB2127pB2128pB2127Q1=Q34Q36Q1vQ1yQ1|Q1}Q20Q1xQ19Q19Q19Q21Q22O1Q23Q22O1Q2VQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:Q2qQ1NQ29O1Q2]O8Q2DQ2GpB2122pB2123pB2124pB0125pB0129pB012:Q19Q19Q19Q1:Q2tQ1EO2Q1:Q1@f1Q2dO2Q1EO2pB1000pB1125pB1129pB112:f0fKfLfMf5O4pB2126pB2127pB2128pB2127Q19Q35g00T?f1fJO2g00TdS37Q1Gf1fJO2Q1:fJf1O2O2Q37Q1Gf2fKO2Q1:fKf2O2Q1IQ1JQ18Q1KQ1LfNQ1MQ1@fMf3O2O1O3Q1OO3O1f0Q1Gf3fLO2f>f4Q1vQ1yQ1|Q1}Q20Q1xp-0Q19Q19Q21Q22O1Q23Q22O1Q2lQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:Q2gQ1NQ29O1Q26Q27Q19O1Q28Q29Q29Q2:Q2eQ27Q19O1Q28Q29Q29Q2:Q2Cg00U>S38Q27Q19O1Q28Q29Q29Q2:f4O6O7Q1NQ29O1Q2hO8O8Q2DQ2GpB2122pB2123pB2124pB0125pB0129i2@4__p1pB012@p-0Q19Q19Q2jQ1>Q1<f3O2Q1>Q2kQ1Gf2f3O2O2pB1000pB1000pB1125pB1129pB112@f0Q1Gf8Q1@fQfPO2O2fQf8f4f7O5pB2126pB2127pB2128pB2127O2pB012>f0O1Q1:fLf3O2Q1vQ1yQ1|Q1}Q20Q1xQ19Q19Q19Q21Q22O1Q23Q22O1Q2VQ25Q19O1Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2WQ19Q2_g00UbS39Q19Q2YQ2XO3O3Q2rQ2wO4Q2BO7Q2DQ2GpB2122pB2123pB2124pB0125pB0129pB012:Q19Q19Q19Q1JQ19Q1@Q2sg00VES3:f2f1O2O2Q1@f0f2O2O3pB1125pB1129pB112:f0f8fQfRO3pB2126pB2127pB2128pB2127Q1JQ19Q1@Q1@fNfMO2Q3:f4fMO2O2Q1@fNf4O2O3Q2uQ19Q1@Q1@fOfNO2Q3:f5fNO2S3;O2Q19Q1IQ1JQ18Q1KQ1LfQQ1Mf0O1O3Q1OO3O1pB012<f6Q3;Q1vQ1yQ1|Q1}Q20Q1xp-0Q19Q19Q19Q21Q22O1Q23Q22O1Q2VQ25Q19O1Q26Q27Q19O1Q28Q29Q29Q2:Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2XQ2?Q2AO4Q2BO7Q1NQ29O1Q26Q27Q19O1Q28Q29Q29Q2:Q2eQ27Q19O1Q28Q29Q29Q2:Q38Q27Q19O1Q28Q29Q29Q2:f5O6Q2iO7Q1NQ29O1Q2eQ27Q19O1Q28Q29Q29Q2:Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q2>Q2?Q39Q19Q2AQ2XO3S3<O4Q2BO7Q2;Q27Q19O1Q28Q29Q29Q2:Q2<Q19Q3<Q2fQ2YO4Q2BO7O7O8O8Q2DQ2GpB2122pB2123pB2124pB0125pB0129pB012:pB012@p-0Q19Q19Q19Q1:f1f0O2Q1>f4Q1Gf1Q2dO2O2Q1>Q1:Q1;Q3:f2f3O2S3=O2Q1GQ3=f4O2O2pB1000pB1000pB1125pB1129pB112:pB112@f0Q1:Q1;f9O2fQfRf9f5f8O6pB2126pB2127pB2128pB2127O2Q1@fOf5O2f0O6pB212=pB012>f0O1n200100000021100011000i2A1opB212ApB012;pB0120O4O4i2B2HBpB012Bi2C3Hb'pB012Cf1f0O2n2001000010121000000pB012>i2D3Ha'pB012Df1f0O2n2011000010121000000pB012>i2E2HApB012EpB012?f1f0O2n2001000010121000000pB012>pB0121f1f0O2n2011000010121000000pB012>f1f0O2n2111000010121000000pB012>O4g00Vbg00W;S3>Q1Lf5f4Q1AO4Q1>Q3>Q1Lf5f4f3O4Q3>Q1Lf5Q1Hf2O4O2O2ei2F2H2pB012Fi2G2H1pB012Gi2H2n2pB012Hi2I2n1pB012Ii2J1apB012Ji2K1mpB012Ko").
Qed.

Lemma u8arr_app : forall m A b1 b2,
  u8arr psegs m A (b1 ++ b2) <-> u8arr psegs m A b1 /\ u8arr psegs m (A + Z.of_nat (length b1)) b2.
Proof.
  intros m A b1 b2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add, wr_at_app by lia. tauto.
Qed.

Lemma u8arr_sub_bytes : forall m A bs (k n : nat), u8arr psegs m A bs -> (k + n <= length bs)%nat ->
  bytes_at psegs m (A + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros m A bs k n [Hb _] Hk.
  rewrite <- (firstn_skipn k bs) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb].
  rewrite length_firstn, Nat.min_l in Hb by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in Hb. apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Lemma u8arr_split3 : forall m A bs (k n : nat), u8arr psegs m A bs -> (k + n <= length bs)%nat ->
  u8arr psegs m A (firstn k bs)
  /\ rw_cells psegs m (A + Z.of_nat k) [CB n (firstn n (skipn k bs))]
  /\ u8arr psegs m (A + Z.of_nat k + Z.of_nat n) (skipn (k + n) bs).
Proof.
  intros m A bs k n H Hk.
  rewrite <- (firstn_skipn k bs) in H. apply u8arr_app in H. destruct H as [H1 H2].
  rewrite length_firstn, Nat.min_l in H2 by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in H2. apply u8arr_app in H2. destruct H2 as [H2 H3].
  rewrite length_firstn, Nat.min_l in H3 by (rewrite length_skipn; lia). rewrite skipn_skipn in H3.
  replace (n + k)%nat with (k + n)%nat in H3 by lia.
  split; [exact H1|]. split; [|exact H3].
  apply rw_cells_of_u8arr in H2. rewrite length_firstn, Nat.min_l in H2 by (rewrite length_skipn; lia). exact H2.
Qed.

Lemma u8arr_join3 : forall m A (b1 b2 b3 : list byte) (n : nat),
  u8arr psegs m A b1 -> rw_cells psegs m (A + Z.of_nat (length b1)) [CB n b2] ->
  u8arr psegs m (A + Z.of_nat (length b1) + Z.of_nat n) b3 -> u8arr psegs m A (b1 ++ b2 ++ b3).
Proof.
  intros m A b1 b2 b3 n H1 H2 H3. apply u8arr_app. split; [exact H1|].
  assert (E : length b2 = n) by (destruct H2 as [[[E _] _] _]; exact E).
  apply u8arr_app. split; [apply (u8arr_of_rw_cells psegs _ _ n); exact H2|]. rewrite E. exact H3.
Qed.

Lemma u8arr_join3k : forall m A (b1 b2 b3 : list byte) (k n : nat), length b1 = k ->
  u8arr psegs m A b1 -> rw_cells psegs m (A + Z.of_nat k) [CB n b2] ->
  u8arr psegs m (A + Z.of_nat k + Z.of_nat n) b3 -> u8arr psegs m A (b1 ++ b2 ++ b3).
Proof. intros m A b1 b2 b3 k n <-. apply u8arr_join3. Qed.

Global Opaque zseq.
