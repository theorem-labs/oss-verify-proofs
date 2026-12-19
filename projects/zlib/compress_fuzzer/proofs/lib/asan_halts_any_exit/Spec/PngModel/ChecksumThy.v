(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.ChecksumThy — the braid identity for [crc32_z].

    TRUST BOUNDARY: pure Gallina.  Depends on [Spec.PngModel.Base],
    [Spec.PngModel.Checksum] and Stdlib.

    [Spec/PngModel/Checksum.v] transcribes the braided word-at-a-time
    [crc32_z] the delivered riscv64 binary contains ([crc32.c:693-1029],
    N = 5, W = 4, little endian).  This file proves it computes the ordinary
    byte-at-a-time CRC, at EVERY buffer alignment:

      [crc32_braid_eq : crc32_z_at crc align bs = crc32_ref crc bs]

    which is what the round-trip DAG needs: libpng feeds the same chunk
    bytes to [crc32] on the write and the read side, but at different
    addresses and in different call splits (decode-side checks pass by function equality).  Alignment-independence
    ([crc32_z_at_align]) and split-independence ([crc32_ref_app]) are
    corollaries.

    The argument is the standard GF(2) one, done concretely:

    - the shift register [xtime] is linear over [Z.lxor] (case analysis on
      two parity bits), hence so are [crc_e], [crc_word_step] and [advz];
    - [advz_split] decomposes [advz n x] into the surviving high bits plus
      one [crc_e] contribution per consumed byte;
    - [crc_braid_advK] identifies the binary's braid-table entry
      [crc_braid k i] with [advz (19 - k) (crc_e i)] — a finite check over
      all 4*256 entries, so the proof is tied to the SAME table the
      [.rodata] comparison validated;
    - hence [br_one_advz]: one braid trip advances its lane by exactly the
      [N*W = 20] bytes the other four lanes consume meanwhile;
    - [braid_correct] folds the five lanes and the last-block combine
      ([crc32.c:826-844]) into [crc_words], and [crc_words_bytes] turns
      that back into [crc_bytes]. *)

From Stdlib Require Import ZArith List Lia Btauto.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base Checksum.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ChecksumThy () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy4accfK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum4le32I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum9crc_bytesK47Corelib4Init9Datatypes4list02K47Corelib4Init9Datatypes4list01C56Stdlib6ZArith6BinInt1Z4lxorC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum4advzC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum5crc_eC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z6shiftrK47Corelib7Numbers7BinNums8positive01C47Corelib4Init9Datatypes6lengthC47Corelib4Init9Datatypes3appC56Stdlib6ZArith6BinInt1Z9bits_inj'C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum=crc_word_stepI47Corelib4Init9Datatypes4bool00C47Corelib4Init9Datatypes4xorbC56Stdlib6ZArith6BinInt1Z7testbitK47Corelib4Init9Datatypes4bool02C46Stdlib6btauto7ReflectPreduce_poly_of_formula_sound_altK46Stdlib6btauto7Reflect7formula07K46Stdlib6btauto7Reflect7formula01K46Stdlib6btauto7Reflect7formula02K47Corelib4Init5Logic2eq01I46Stdlib6btauto7Algebra4poly00K46Stdlib6btauto7Algebra4poly01C46Stdlib6btauto7Algebra6reduceC46Stdlib6btauto7Algebra8poly_addC46Stdlib6btauto7Reflect?poly_of_formulaC56Stdlib6ZArith6BinInt1Z6bits_0C56Stdlib6ZArith6BinInt1Z9lxor_specC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy=crc_bytes_oneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy=crc_bytes_appC46Stdlib5Lists4List2InC47Corelib4Init5Logic7and_indC47Corelib4Init5Logic6or_indI47Corelib4Init5Logic2or00I47Corelib4Init5Logic5False00K47Corelib4Init5Logic3and01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega=RingMicromega3Op205C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy5bytesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy8byte_at0K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega6VarMap1t01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy:le32_shiftK46Stdlib9micromega5Tauto8GFormula03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy:advz4_accfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;ChecksumThy8w32_le32".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** An associativity/commutativity/nilpotency solver for [Z.lxor] equalities:
    compare the two sides bit by bit and hand the boolean identity to
    [btauto]. *)
Ltac xac :=
  apply Z.bits_inj'; intros ?bi ?bH; rewrite ?Z.lxor_spec, ?Z.bits_0; btauto.

(** ** Bitwise plumbing *)

Lemma shiftr_lxor : forall a b n, 0 <= n ->
  Z.shiftr (Z.lxor a b) n = Z.lxor (Z.shiftr a n) (Z.shiftr b n).
Proof.
  intros a b n Hn. apply Z.bits_inj'; intros m Hm.
  rewrite Z.lxor_spec, !Z.shiftr_spec, Z.lxor_spec by assumption. reflexivity.
Qed.

Lemma land_lxor : forall a b m,
  Z.land (Z.lxor a b) m = Z.lxor (Z.land a m) (Z.land b m).
Proof.
  intros a b m. apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, !Z.lxor_spec, !Z.land_spec. btauto.
Qed.

Lemma odd_lxor : forall a b, Z.odd (Z.lxor a b) = xorb (Z.odd a) (Z.odd b).
Proof. intros a b. rewrite <- !Z.bit0_odd, Z.lxor_spec. reflexivity. Qed.

(** ** Linearity of the shift register *)

Lemma xtime_lxor : forall a b, xtime (Z.lxor a b) = Z.lxor (xtime a) (xtime b).
Proof.
  intros a b. unfold xtime.
  rewrite odd_lxor, (shiftr_lxor a b 1) by lia.
  destruct (Z.odd a), (Z.odd b); cbn [xorb]; xac.
Qed.

Lemma xtimes_lxor : forall n a b,
  xtimes n (Z.lxor a b) = Z.lxor (xtimes n a) (xtimes n b).
Proof.
  induction n as [|n IH]; intros a b; [reflexivity|].
  cbn [xtimes]. rewrite xtime_lxor. apply IH.
Qed.

Lemma crc_e_lxor : forall a b, crc_e (Z.lxor a b) = Z.lxor (crc_e a) (crc_e b).
Proof. intros; unfold crc_e; apply xtimes_lxor. Qed.

Lemma crc_e_0 : crc_e 0 = 0.
Proof. reflexivity. Qed.

Lemma step_lxor : forall a b,
  crc_word_step (Z.lxor a b) = Z.lxor (crc_word_step a) (crc_word_step b).
Proof.
  intros a b. unfold crc_word_step, crc_table.
  rewrite (shiftr_lxor a b 8) by lia. rewrite land_lxor, crc_e_lxor. xac.
Qed.

Lemma advz_lxor : forall n a b, advz n (Z.lxor a b) = Z.lxor (advz n a) (advz n b).
Proof.
  induction n as [|n IH]; intros a b; [reflexivity|].
  cbn [advz]. rewrite step_lxor. apply IH.
Qed.

Lemma advz_0 : forall n, advz n 0 = 0.
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn [advz]. change (crc_word_step 0) with 0. exact IH.
Qed.

Lemma advz_add : forall n m x, advz (m + n) x = advz m (advz n x).
Proof.
  induction n as [|n IH]; intros m x.
  - now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r. cbn [advz]. apply IH.
Qed.

(** ** 32-bit-ness, tracked as "no bit at index 32 or above" *)

Definition w32 (x : Z) : Prop := Z.shiftr x 32 = 0.

Lemma w32_lxor : forall a b, w32 a -> w32 b -> w32 (Z.lxor a b).
Proof. intros a b Ha Hb; unfold w32; rewrite shiftr_lxor by lia; now rewrite Ha, Hb. Qed.

Lemma w32_0 : w32 0.
Proof. reflexivity. Qed.

Lemma w32_small : forall x, 0 <= x < 4294967296 -> w32 x.
Proof.
  intros x H. unfold w32. rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_small. change (2 ^ 32) with 4294967296. lia.
Qed.

Lemma w32_shiftr : forall x n, 0 <= n -> w32 x -> w32 (Z.shiftr x n).
Proof.
  intros x n Hn Hx; unfold w32 in *.
  rewrite Z.shiftr_shiftr by lia.
  replace (n + 32) with (32 + n) by lia.
  rewrite <- Z.shiftr_shiftr by lia. now rewrite Hx, Z.shiftr_0_l.
Qed.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof.
  intro x. assert (H := Z.land_ones x 8 ltac:(lia)).
  change (Z.ones 8) with 255 in H. rewrite H.
  pose proof (Z.mod_pos_bound x (2 ^ 8) ltac:(lia)).
  change (2 ^ 8) with 256 in *. lia.
Qed.

Lemma land255_id : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof.
  intros x Hx. assert (H := Z.land_ones x 8 ltac:(lia)).
  change (Z.ones 8) with 255 in H. rewrite H.
  change (2 ^ 8) with 256. apply Z.mod_small; lia.
Qed.

Lemma w32_xtime : forall x, w32 x -> w32 (xtime x).
Proof.
  intros x Hx; unfold xtime. destruct (Z.odd x).
  - apply w32_lxor; [now apply w32_shiftr | apply w32_small; unfold POLY; lia].
  - now apply w32_shiftr.
Qed.

Lemma w32_xtimes : forall n x, w32 x -> w32 (xtimes n x).
Proof.
  induction n as [|n IH]; intros x Hx; [exact Hx|].
  cbn [xtimes]. apply IH, w32_xtime, Hx.
Qed.

Lemma w32_crc_e : forall x, w32 (crc_e (Z.land x 255)).
Proof.
  intro x; unfold crc_e; apply w32_xtimes, w32_small.
  pose proof (land255_range x); lia.
Qed.

Lemma w32_step : forall x, w32 x -> w32 (crc_word_step x).
Proof.
  intros x Hx; unfold crc_word_step, crc_table.
  apply w32_lxor; [now apply w32_shiftr | apply w32_crc_e].
Qed.

Lemma w32_advz : forall n x, w32 x -> w32 (advz n x).
Proof.
  induction n as [|n IH]; intros x Hx; [exact Hx|].
  cbn [advz]. apply IH, w32_step, Hx.
Qed.

(** ** Decomposing [advz] into per-byte contributions

    [accf n x] is [xor_{k < n} advz (n-1-k) (crc_e (byte k of x))]. *)
Fixpoint accf (n : nat) (x : Z) {struct n} : Z :=
  match n with
  | O => 0
  | S m => Z.lxor (advz m (crc_e (Z.land x 255))) (accf m (Z.shiftr x 8))
  end.

Lemma advz_split : forall n x,
  advz n x = Z.lxor (Z.shiftr x (8 * Z.of_nat n)) (accf n x).
Proof.
  induction n as [|n IH]; intros x.
  - cbn [advz accf]. now rewrite Z.shiftr_0_r, Z.lxor_0_r.
  - cbn [advz accf]. unfold crc_word_step at 1. unfold crc_table.
    rewrite advz_lxor, IH.
    rewrite Z.shiftr_shiftr by lia.
    replace (8 + 8 * Z.of_nat n) with (8 * Z.of_nat (S n)) by lia.
    xac.
Qed.

Lemma advz4_accf : forall x, w32 x -> advz 4 x = accf 4 x.
Proof.
  intros x Hx. rewrite advz_split.
  replace (8 * Z.of_nat 4) with 32 by lia. rewrite Hx. now rewrite Z.lxor_0_l.
Qed.

(** ** The braid table

    A finite check: the value the binary's [crc_braid_table[k][i]] holds is
    "the CRC of the single byte [i], advanced by [19 - k] zero bytes". *)

Fixpoint chk256 (n : nat) (f g : Z -> Z) {struct n} : bool :=
  match n with
  | O => true
  | S m => andb (Z.eqb (f (Z.of_nat m)) (g (Z.of_nat m))) (chk256 m f g)
  end.

(** Stated with [Base]'s canonical range-agreement relation rather than a
    bespoke [forall i, ... -> f i = g i]: this IS an [arr_eq_on] fact, and
    saying so is what lets it compose with the window and table lemmas
    instead of sitting in its own idiom. *)
Lemma chk256_correct : forall n f g,
  chk256 n f g = true -> arr_eq_on f g 0 (Z.of_nat n).
Proof.
  induction n as [|n IH]; intros f g H i Hi; [cbn in Hi; lia|].
  cbn [chk256] in H. apply andb_prop in H as [He Hr].
  destruct (Z.eq_dec i (Z.of_nat n)) as [->|Hne].
  - now apply Z.eqb_eq in He.
  - apply (IH f g Hr); [rewrite Nat2Z.inj_succ in Hi; lia].
Qed.

Lemma crc_braid_adv0 : forall i, 0 <= i < 256 -> crc_braid 0 i = advz 19 (crc_e i).
Proof. apply (chk256_correct 256); vm_compute; reflexivity. Qed.

Lemma crc_braid_adv1 : forall i, 0 <= i < 256 -> crc_braid 1 i = advz 18 (crc_e i).
Proof. apply (chk256_correct 256); vm_compute; reflexivity. Qed.

Lemma crc_braid_adv2 : forall i, 0 <= i < 256 -> crc_braid 2 i = advz 17 (crc_e i).
Proof. apply (chk256_correct 256); vm_compute; reflexivity. Qed.

Lemma crc_braid_adv3 : forall i, 0 <= i < 256 -> crc_braid 3 i = advz 16 (crc_e i).
Proof. apply (chk256_correct 256); vm_compute; reflexivity. Qed.

(** One braid trip advances its lane by exactly [N*W = 20] bytes. *)
Lemma br_one_advz : forall c w, w32 c -> w32 w -> br_one c w = advz 20 (Z.lxor c w).
Proof.
  intros c w Hc Hw.
  assert (Hx : w32 (Z.lxor c w)) by (apply w32_lxor; assumption).
  unfold br_one.
  rewrite crc_braid_adv0 by apply land255_range.
  rewrite crc_braid_adv1 by apply land255_range.
  rewrite crc_braid_adv2 by apply land255_range.
  rewrite crc_braid_adv3 by apply land255_range.
  replace 20%nat with (16 + 4)%nat by reflexivity.
  rewrite advz_add, advz4_accf by exact Hx.
  cbn [accf].
  rewrite !advz_lxor, advz_0, !Z.lxor_0_r.
  rewrite <- !advz_add. cbn [Nat.add].
  rewrite !Z.shiftr_shiftr by lia.
  replace (8 + 8) with 16 by reflexivity.
  replace (16 + 8) with 24 by reflexivity.
  xac.
Qed.

(** ** From bytes to words *)

Lemma crc_byte_step : forall c b, 0 <= b < 256 ->
  crc_byte c b = crc_word_step (Z.lxor c b).
Proof.
  intros c b Hb. unfold crc_byte, crc_word_step.
  rewrite (shiftr_lxor c b 8) by lia.
  replace (Z.shiftr b 8) with 0.
  - now rewrite Z.lxor_0_r.
  - symmetry. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small.
    change (2 ^ 8) with 256. lia.
Qed.

Lemma advz1_byte : forall b, 0 <= b < 256 -> advz 1 b = crc_e b.
Proof.
  intros b Hb. cbn [advz]. unfold crc_word_step, crc_table.
  rewrite land255_id by exact Hb.
  replace (Z.shiftr b 8) with 0.
  - now rewrite Z.lxor_0_l.
  - symmetry. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small.
    change (2 ^ 8) with 256. lia.
Qed.

Definition bytes (l : list Z) : Prop := forall b, In b l -> 0 <= b < 256.

Lemma crc_bytes_lin : forall l c d, bytes l ->
  crc_bytes (Z.lxor c d) l = Z.lxor (crc_bytes c l) (advz (length l) d).
Proof.
  unfold crc_bytes.
  induction l as [|b r IH]; intros c d Hl; [reflexivity|].
  cbn [fold_left length].
  assert (Hb : 0 <= b < 256) by (apply Hl; now left).
  rewrite !crc_byte_step by exact Hb.
  replace (Z.lxor (Z.lxor c d) b) with (Z.lxor (Z.lxor c b) d) by xac.
  rewrite step_lxor, IH by (intros x Hx; apply Hl; now right).
  (* [advz (S n) d] is [advz n (crc_word_step d)] by definition *)
  now f_equal.
Qed.

Lemma crc_bytes_from0 : forall l c, bytes l ->
  crc_bytes c l = Z.lxor (advz (length l) c) (crc_bytes 0 l).
Proof.
  intros l c Hl. pose proof (crc_bytes_lin l 0 c Hl) as H.
  rewrite Z.lxor_0_l in H. rewrite H. apply Z.lxor_comm.
Qed.

Lemma crc_bytes_app : forall l1 l2 c, bytes (l1 ++ l2) ->
  crc_bytes c (l1 ++ l2)
  = Z.lxor (advz (length l2) (crc_bytes c l1)) (crc_bytes 0 l2).
Proof.
  intros l1 l2 c Hl.
  assert (Hsplit : crc_bytes c (l1 ++ l2) = crc_bytes (crc_bytes c l1) l2)
    by (unfold crc_bytes; apply fold_left_app).
  rewrite Hsplit, crc_bytes_from0
    by (intros x Hx; apply Hl, in_or_app; now right).
  reflexivity.
Qed.

Lemma crc_bytes_one : forall b, 0 <= b < 256 -> crc_bytes 0 [b] = crc_e b.
Proof.
  intros b Hb. unfold crc_bytes; cbn [fold_left].
  rewrite crc_byte_step by exact Hb. rewrite Z.lxor_0_l.
  change (crc_word_step b) with (advz 1 b). now apply advz1_byte.
Qed.

(** ** The little-endian word *)

Lemma byte_at0 : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  Z.land (le32 b0 b1 b2 b3) 255 = b0.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3.
  assert (H := Z.land_ones (le32 b0 b1 b2 b3) 8 ltac:(lia)).
  change (Z.ones 8) with 255 in H. rewrite H. unfold le32.
  change (2 ^ 8) with 256.
  replace (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
     with (b0 + (b1 + 256 * b2 + 65536 * b3) * 256) by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma le32_shift : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 -> 0 <= b2 -> 0 <= b3 ->
  Z.shiftr (le32 b0 b1 b2 b3) 8 = le32 b1 b2 b3 0.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. rewrite Z.shiftr_div_pow2 by lia.
  unfold le32. change (2 ^ 8) with 256.
  replace (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
     with ((b1 + 256 * b2 + 65536 * b3) * 256 + b0) by lia.
  rewrite Z.div_add_l by lia. rewrite (Z.div_small b0 256) by lia. lia.
Qed.

Lemma w32_le32 : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  w32 (le32 b0 b1 b2 b3).
Proof. intros; apply w32_small; unfold le32; lia. Qed.

Lemma word_step : forall b0 b1 b2 b3,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  crc_bytes 0 [b0; b1; b2; b3] = advz 4 (le32 b0 b1 b2 b3).
Proof.
  ltac2:(KReplay.run1 (kr_t_ChecksumThy ()) [] "p%1p%2p%3p'2g0000S10Q10Q10Q10g000NS11g000iS12g001ES13f3O2g001cS14f3g002?S15g002]S16Q16Q16Q16Q16Q16Q16Q16g003BS17O1O1S18O1S19O1O1O1O1O1O1S1:O2O2S1;Q1;Q1;Q1;g003gS1<Q10g004Eg005dS1=Q1=Q1=Q1=g006CS1>O1O1S1?O1S1@O1S1Ag006bS1Bf7f6f5f4O4S1CO2S1DQ10g008>S1EQ10g008XS1FQ13g00:9S1GQ10f8Q1GQ10f7Q1GQ10f6Q1GQ10f5g00:YS1HQ10O1O3S1IO3S1JO3S1KO3O2S1Lf0O3i201zpB0120Q1<Q10f7Q10Q1EQ10Q1Lg00;9S1Mg00;WS1NQ1@g00=3S1Of0O1O2Q1MQ1NQ1?Q1Og00>PS1Pg00>nS1QQ1Bf8f7f6f5O4Q15Q19O1S1RO2S1SQ15g00?NS1TQ1TQ1TQ1TQ1TQ1TQ1TQ17O1O1O1O1O1O1O1O1S1UO2O1O2Q1MQ1NQ1=Q1>O1Q1OQ1PQ1QQ1SQ1RO2S1VQ1UO2O1O2Q1MQ1NQ1>Q1OQ1PQ1QQ1VQ1RO2Q1UO2O1O2Q13O2O2O2O2O3pB0120Q1<Q10Q1Bf6f5f4Q13O4S1WQ10Q1EQ10Q1LQ1MQ1NQ1@Q1Of8O1O2S1XQ1MQ1NQ1?Q1OQ1Pf0Q1UO2O1S1YO2Q1MQ1NQ1=Q1>O1Q1OQ1PQ1Qf0Q1RO2S1ZQ1UO2O1S1[O2Q1MQ1NQ1>Q1OQ1PQ1QQ1ZQ1RO2Q1UO2O1O2Q13O2O2O2O2O3pB0120Q1<Q10f6Q10Q1EQ10Q1LQ1MQ1XQ1MQ1NQ1?Q1Of0O1O2Q1MQ1NQ1=Q1>O1Q1OQ1PQ1QQ1Bf7f6f5Q13O4Q1RO2S1\Q1UO2O1O2Q1MQ1NQ1>Q1OQ1PQ1QQ1\Q1RO2Q1UO2O1O2Q13O2O2O2O2O3pB0120Q1<Q10Q1Bf5f4Q13Q13O4S1]Q10Q1EQ10Q1LQ1MQ1XQ1MQ1NQ1?Q1Of7O1O2S1^Q1MQ1NQ1=Q1>O1Q1YO2Q1MQ1NQ1>Q1[O2Q13O2O2O2O2O3pB0120Q1<Q10f5Q10Q1EQ10Q1LQ1MQ1XQ1MQ1^Q1MQ1NQ1=Q1>O1Q1Of0O1O2Q1MQ1NQ1>Q1OQ1PQ1QQ1Bf6f5Q13Q13O4Q1RO2Q1UO2O1O2Q13O2O2O2O2O3pB0120Q1<Q10Q1Bf4Q13Q13Q13O4S1_Q10Q1EQ10Q1LQ1MQ1XQ1MQ1^Q1MQ1NQ1=Q1>O1Q1Of6O1O2S1`Q1MQ1NQ1>Q1YO2Q13O2O2O2O2O3pB0120Q1<Q10f4Q10Q1EQ10Q1LQ1MQ1XQ1MQ1^Q1MQ1`Q1MQ1NQ1>Q1Of0O1O2Q13O2O2O2O2O3pB0120Q1<Q10Q1MQ1Ng00@3S1aQ10Q1GQ10f6Q1GQ10f5Q1GQ10f4Q1HQ10O1O3S1bO3S1cO3S1dO2Q1FQ13Q1GQ10f7Q1HQ10O1O3S1eO2S1fO2Q1FQ13Q1dO2O2Q10Q1EQ10f0Q1MQ1XQ1MQ1^Q1MQ1`Q1MQ1NQ1>Q1Of5O1O2Q13O2O2O2O2S1gO3pB0120Q1<Q10Q1MQ1NQ1aQ10Q1cO2Q1FQ13Q1GQ10f6Q1HQ10O1O3S1hO2S1iO2Q1FQ13Q1cO2O2Q10Q1EQ10Q1MQ1NQ1aQ10g00@SS1jQ10Q1eQ1JO3S1kO2Q1FQ13Q1GQ10f8Q1HQ10O1O3S1lO2S1mO2f0O2Q1gO3pB0120Q1<Q10Q1MQ1NQ1aQ10Q1bO2S1nQ1FQ13Q1IO2S1oO2Q1FQ13Q1bO2S1pO2Q10Q1EQ10Q1MQ1NQ1aQ10Q1jQ10Q1eQ1jQ10Q1hQ1IO3S1qO3O2S1rQ1mO2Q1MQ1NQ1aQ10Q1qO2S1sQ1fO2S1tf0O2O2Q1gO3pB0120Q1<Q10Q1Of7O1Q10Q1EQ10Q1MQ1NQ1rf0O2Q1MQ1tQ1MQ1NQ1aQ10Q1IO2S1uQ1iO2Q1oO2S1vO2O2Q1gO3pB0120Q1<Q10Q1Of6O1Q10Q1EQ10Q1MQ1NQ1rQ1Of8O1O2S1wQ1MQ1NQ1sf0O2Q1vO2O2Q1gO3pB0120Q1<Q10Q1Of5O1Q10Q1EQ10Q1MQ1wQ1MQ1NQ1sQ1Of7O1O2S1xQ1MQ1NQ1uf0O2Q1oO2O2O2Q1gO3pB0120Q1<Q10Q1Of4O1Q10Q1EQ10Q1MQ1wQ1MQ1xQ1MQ1NQ1uQ1Of6O1O2f0O2O2O2Q1gO3pB0120g00A0Q1Mg00ASS1yQ1yQ1yQ1Of7O1O1S1zO1O1S1{Q1MQ1yQ1yQ1Of6O1O1O1S1|Q1MQ1yQ1Of5O1O1S1}Q1Of4O1O2O2O2Q1MQ1{Q1MQ1|Q1MQ1}Q1MQ1Of4O1Q13O2O2O2O2Q10Q12Q13f0O2S1~Q1<g00C8S20g00CXS21g00D6S22Q1yQ1yQ1yQ1Of9O1O1O1S23O1S24f1O2S25Q22Q1MQ1yQ1yQ1Of8O1O1S26O1S27Q1MQ1zQ1Of6O1O2S28O2S29f1O2S2:O2Q20Q1EQ20f0Q22Q1MQ1yQ1yQ1yQ1Of:O1O1O1O1S2;Q1MQ23Q1MQ26Q1MQ1Of7O1Q13O2O2O2O2f2O2S2<O3i211bpB0121Q1<Q20Q21Q22Q27f1O2S2=Q22Q28f1O2S2>O2Q20Q1EQ20Q21Q22Q2;f2O2S2?f0O2S2@Q2<O3pB0121Q1<Q20Q21Q22Q1zf1O2S2AQ22Q1Of6O1f1O2S2BO2Q20Q1EQ20Q21Q2?Q21Q22Q23f2O2S2Cf0O2O2S2DQ2<O3pB0121Q1<Q20Q21Q25Q22Q1MQ27Q1MQ1zQ1MQ1Of6O1Q13O2S2EO2S2FO2S2Gf1O2S2HO2Q20Q1EQ20Q21Q2?Q21Q2CQ21Q22Q26f2O2S2IQ22Q1Of7O1f2O2S2JO2O2O2S2Kf0O3pB0121Q1<Q20Q21Q2=Q22Q2Ff1O2S2LO2Q20Q1EQ20Q2KQ2@O3pB0121Q1<Q20Q21Q2AQ22Q2Ef1O2S2MO2Q20Q1EQ20Q2KQ2DO3pB0121Q1<Q20Q21Q2BQ22Q13f1O2S2NO2Q20Q1EQ20Q2KQ21Q2?Q21Q2CQ21Q2If0O2O2O2O3pB0121Q1<Q20g00DWS2OQ20Q1EQ20Q2KQ21Q2?Q21Q2CQ21Q2IQ21Q2Jf0O2O2O2O2O3pB0121g00E7Q1GQ20Q2BQ1GQ20Q2AQ1GQ20Q2=Q1GQ20Q25Q1HQ20O1O3O3O3O3g00F0S2Pg00FRS2QQ18O1S2RQ2PQ2QQ1TQ17O1O1S2SQ2PQ2QQ16Q17O1O1S2TQ2QQ17O1O2O2O2S2UQ2PQ2RQ2PQ2SQ2PQ2TQ2PQ2QQ17O1g00G4O2O2O2O2S2Vg00GVS2Wg00H0S2Xg00HOS2YQ2OO1O2Q1EQ2Xg00Hng00IMg00InS2ZQ2UO1Q2ZQ2VO1O2O1Q2YQ2OO1O3dO4Q2Ng00JVf1O1O6Q2Mg00K6S2[Q1Of6O1Q13f1O3O6Q2LQ2[Q1zQ2Ef1O3O6Q2HQ2[Q27Q2Ff1O3O6Q22Q1MQ24Q2GO2f1O2Q2[Q24Q2Gf1O3O6Q2>Q2[Q1zQ1Of6O1f1O3O6Q2:Q2[Q27Q28f1O3O6Q22Q1MQ24Q29O2f1O2Q2[Q24Q29f1O3O6i222bHpB0122i232bipB0123O3Q1EQ10Q1MQ1NQ1aQ10Q1jQ10Q1hQ1jQ10Q1IQ1bO3S2\O3O2Q1Of7O1O2Q1MQ1NQ1aQ10Q2\O2Q1Of6O1O2Q1MQ1NQ1nQ1Of5O1O2Q1Of4O1O2O2O2Q1MQ1NQ1@Q1Of7O1O2Q1MQ1NQ1?Q1Of6O1O2Q1MQ1NQ1=Q1>O1Q1Of5O1O2Q1MQ1NQ1>Q1Of4O1O2Q13O2O2O2O2O3eQ1pg00KYS2]f4f0O2O6Q1oQ2]f5f1O2O6Q1iQ2]f6f2O2O6Q1fQ2]f7f3O2O6Q1FQ13Q2\O2g00MAS2^Q1IQ1bQ13Q10g00NiS2_Q10f0Q1qO3g00O@S2`Q12Q13f9O2S2aQ14f9Q1:O2S2bQ11Q12Q13f1O2S2cQ14f1Q1:O2S2dO2S2eQ2aQ14f:Q1:O2S2fQ2`Q12Q13f:O2S2gQ2fQ1;Q2gQ14f;Q1:O2S2hQ2`Q12Q13f;O2S2iQ2hQ11Q12Q13f5O2Q14f5Q1:O2S2jO2S2kQ2iQ14f<Q1:O2S2lQ2`Q12Q13f<O2S2mQ2lQ11Q12Q13f7O2Q14f7Q1:O2S2nO2S2oQ2mQ14f=Q1:O2S2pg00O]S2qQ1EQ10f?f9O3S2rg00P9S2sQ1EQ10f>f9O3g00PSS2tO2S2uQ11Q2aQ2bO2S2vQ2rg00Q0S2wQ2gQ2fQ1<Q10f:Q10Q1~Q2dQ12Q13f=O2S2xi242H6pB1124i252H1pB1125i262b2pB0126Q2gQ2hQ10Q1Hg00QKS2yO1g00R7S2zQ2yO1g00RWQ10f1O2S2{g00S5S2|Q10O1g00SSS2}g00T7S2~Q10O1g00TbS30g00UAS31Q31g00UaS32g00VAS33Q2~Q10O1Q30Q31Q31Q32g00VeS34Q10g00WPS35Q10Q13O2S36g00X3S37g00XZQ10Q17O2S38O4g00Y=S39O7S3:g00Y]S3;Q31O1Q3:O8g00Z?Q2~Q10O1Q32O2S3<g00Zaf0f2Q2WQ20g00[SS3=O2Q1EQ20g00\3f0f2O2Q3=O3dg00\_Q10Q13f1O3O4S3>i274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:S3?Q10Q1~Q2cpB1000pB112:S3@f0f=f2O2i2;7__arithpB212;S3ApB0124pB0125f@f0f4f3O8Q2geQ1<Q10f:Q10Q1~Q2dQ2ppB1124pB1125pB0126Q2gQ2hQ10Q1HQ2yO1Q2zQ2yO1Q2{Q2|Q10O1Q2}Q2~Q10O1Q30Q31Q31Q32Q33Q2~Q10O1Q30Q31Q31Q32Q34Q10Q38g00]>Q35Q10Q1:O2O4Q39O7S3BQ3;Q31O1Q3BO8Q3<Q3>pB2127pB2128pB2129pB012:S3CQ10Q14f0Q1:O2S3DQ2dpB1000pB112:S3Ef0f=f1O2pB212;S3FpB0124pB0125f@f0f4f3O8Q2feO4i2<2H3pB012<Q2uQ2qQ1EQ10f?f:O3S3GQ2tQ11Q2gQ2fO2S3HQ3GQ2wQ2iQ2hQ1<Q10f;Q10Q1~Q2dQ12Q13f>O2S3Ii2=2H7pB112=i2>2H2pB112>i2?2b3pB012?Q2iQ2lQ3?Q3@f0f>f2O2pB212;S3JpB012=pB012>f@f0f3f2O8Q2ieQ1<Q10f;Q10Q1~Q2dQ14f>Q1:O2S3KpB112=pB112>pB012?Q2iQ2lQ3CQ3Ef0f>f1O2pB212;S3LpB012=pB012>f@f0f3f2O8Q2heO4i2@2H8pB012@Q2tQ2wQ2iQ2hg00]eS3MQ2if0O2Q3MQ2hf0O2O4pB012@f0O6pB012<f8O6pB012=pB012>f8O5pB0124pB0125f7O5i2A2H5pB012Ai2B2H0pB012Bf6O5i2C2H4pB012Ci2D1HpB012Df5O5i2E2HxpB012Ei2F1xpB012Fg00^DS3NQ2\O1eO4O6Q1FQ13Q1jQ10Q1hQ1cO3S3OO2Q2^Q1hQ1cQ13Q10Q2_Q10f0Q1kO3Q2`Q2aQ2bQ2eQ2aQ2fQ2`Q2gQ2fQ1;Q2gQ2hQ2`Q2iQ2hQ2kQ2iQ2lQ2`Q2mQ2lQ2oQ2mQ2pQ2qQ1EQ10f@f9O3S3PQ2sQ2rQ2uO2S3QQ2vQ3PQ2wQ2gQ2fQ1<Q10f:Q10Q1~Q2dQ2xpB112ApB112Bi2G2b1pB012GQ2gQ2hQ3ApB012ApB012BfAf0f6f5O8Q2geQ1<Q10f:Q10Q1~Q2dQ2ppB112ApB112BpB012GQ2gQ2hQ3FpB012ApB012BfAf0f6f5O8Q2feO4pB012<Q3QQ2qQ1EQ10f@f:O3S3RQ2sQ3GQ2tO2S3SQ3HQ3RQ2wQ2iQ2hQ1<Q10f;Q10Q1~Q2dQ3IpB1124pB1125pB0126Q2iQ2lQ3JpB0124pB0125fAf0f5f4O8Q2ieQ1<Q10f;Q10Q1~Q2dQ3KpB1124pB1125pB0126Q2iQ2lQ3LpB0124pB0125fAf0f5f4O8Q2heO4pB012@Q3SQ2qQ1EQ10f@f;O3S3TQ2tQ11Q2iQ2hO2S3UQ3TQ2wQ2mQ2lQ1<Q10f<Q10Q1~Q2dQ12Q13f?O2S3VpB112=pB112>pB012?Q2mQ2pQ3?Q3@f0f?f2O2pB212;S3WpB012=pB012>fAf0f4f3O8Q2meQ1<Q10f<Q10Q1~Q2dQ14f?Q1:O2S3XpB112=pB112>pB012?Q2mQ2pQ3CQ3Ef0f?f1O2pB212;S3YpB012=pB012>fAf0f4f3O8Q2leO4pB012<Q2tQ2wQ2mQ2lQ3MQ2mf0O2Q3MQ2lf0O2O4pB012<f0O6pB012@f0O6pB012<f8O6pB012=pB012>f8O5pB0124pB0125f7O5pB012ApB012Bf6O5pB012CpB012Df5O5pB012EpB012FQ3NQ3OO1eO4O6Q1FQ13Q1jQ10Q1eQ1dO3S3ZO2Q2^Q1eQ1dQ13Q10Q2_Q10f0Q1jQ10Q1lQ1KO3O3Q2`Q2aQ2bQ2eQ2aQ2fQ2`Q2gQ2fQ1;Q2gQ2hQ2`Q2iQ2hQ2kQ2iQ2lQ2`Q2mQ2lQ2oQ2mQ2pQ2qQ1EQ10fAf9O3S3[Q2sQ3PQ3QO2S3\Q2vQ3[Q2wQ2gQ2fQ1<Q10f:Q10Q1~Q2dQ2xpB112CpB112Di2H2b0pB012HQ2gQ2hQ3ApB012CpB012DfBf0f8f7O8Q2geQ1<Q10f:Q10Q1~Q2dQ2ppB112CpB112DpB012HQ2gQ2hQ3FpB012CpB012DfBf0f8f7O8Q2feO4pB012<Q3\Q2qQ1EQ10fAf:O3S3]Q2sQ3RQ3SO2S3^Q3HQ3]Q2wQ2iQ2hQ1<Q10f;Q10Q1~Q2dQ3IpB112ApB112BpB012GQ2iQ2lQ3JpB012ApB012BfBf0f7f6O8Q2ieQ1<Q10f;Q10Q1~Q2dQ3KpB112ApB112BpB012GQ2iQ2lQ3LpB012ApB012BfBf0f7f6O8Q2heO4pB012@Q3^Q2qQ1EQ10fAf;O3S3_Q2sQ3TQ2tO2S3`Q3UQ3_Q2wQ2mQ2lQ1<Q10f<Q10Q1~Q2dQ3VpB1124pB1125pB0126Q2mQ2pQ3WpB0124pB0125fBf0f6f5O8Q2meQ1<Q10f<Q10Q1~Q2dQ3XpB1124pB1125pB0126Q2mQ2pQ3YpB0124pB0125fBf0f6f5O8Q2leO4pB012<Q3`Q2qQ1EQ10fAf<O3S3aQ2tQ11Q2mQ2lO2Q3aQ2wQ2xQ2pQ1<Q10f=Q10Q1~Q2dQ12Q13f@O2pB112=pB112>pB012?Q2xQ3KQ3?Q3@f0f@f2O2pB212;pB012=pB012>fBf0f5f4O8Q2xeQ1<Q10f=Q10Q1~Q2dQ14f@Q1:O2pB112=pB112>pB012?Q2xQ3KQ3CQ3Ef0f@f1O2pB212;pB012=pB012>fBf0f5f4O8Q2peO4pB012@Q2tQ2wQ2xQ2pQ3MQ2xf0O2Q3MQ2pf0O2O4pB012@f0O6pB012<f0O6pB012@f0O6pB012<f8O6pB012=pB012>f8O5pB0124pB0125f7O5pB012ApB012Bf6O5pB012CpB012Df5O5pB012EpB012FQ3NQ3ZO1eO4O6Q1PQ1_Q1UO2g00_dS3bf4Q13Q13Q13Q10Q1HQ2yO1Q2zQ2yO1Q2{Q2|Q10O1Q2}Q2~Q10O1Q30Q31Q31Q32g00aGS3cQ2~Q10O1Q30Q31Q31Q32Q3:Q3BO7S3dQ3;Q31O1Q3dO8Q3<Q3>pB2127pB2128pB2129pB012:S3eQ10Q11Q1~Q3DO2Q2epB1000pB112:S3ff0f5f1O2pB212;Q1HQ2yO1Q2zQ2yO1g00akQ10O1Q2|Q10O1Q33Q2~Q10O1Q30Q31Q31Q32Q34Q10Q36Q37Q36O4Q39O7Q3<Q3>pB2127pB2128pB2129Q12Q13Q13O2f0pB212;S3gQ3gQ3gO8O6Q1QQ1]Q1RO2g00bIS3hf5f4Q13Q13Q3eQ3ff0f6f2O2pB212;S3ip-0Q10Q1HQ2yO1Q2zQ2yO1Q2{Q2|Q10O1Q2}Q2~Q10O1Q30Q31Q31Q32Q3cQ2~Q10O1Q30Q31Q31Q32Q3:g00cnQ2~Q10O1Q30Q31Q31Q32f3O6O7Q3;Q31O1Q3:O8Q3<Q3>pB2127pB2128pB2129pB012:i2I4__p1pB012IS3jp-0Q10Q11Q1~f1O2Q2cpB1000pB112:pB112IS3kf0Q2jf5f1O3pB212;S3lQ3gQ3gO8O6Q1PQ1]Q1UO2Q3bf5f4Q13Q13Q3iQ3lQ3gQ3gO8O6Q1QQ1WQ1RO2Q3hf6f5f4Q13Q3eQ3ff0f7f3O2pB212;S3mQ3jQ3kf0Q14f6Q1:O2f6f2O3pB212;S3nQ3lQ3gO8O6Q1PQ1WQ1UO2Q3bf6f5f4Q13Q3mQ3nQ3lQ3gO8O6Q1QQ1CQ1RO2Q3hf7f6f5f4Q3eQ3ff0f8f4O2pB212;S3oQ3jQ3kf0Q2nf7f3O3pB212;S3pQ3nQ3lO8O6Q1PQ1CQ1UO2Q3bf7f6f5f4Q3oQ3pQ3nQ3lO8O6Q1EQ10Q1FQ13Q1GQ10f7Q1dO3O2Q1DO3eQ1NQ1AQ1CO2g00dRQ1Cg00f7f7f6f5f4f3f2f1f0O8O2O6pB012<pB012>pB0125pB012BpB012?pB0126pB012GpB012Ho").
Qed.

(** ** The braid loop *)

Definition crc_words (c : Z) (ws : list Z) : Z :=
  fold_left (fun s w => advz 4 (Z.lxor s w)) ws c.

Lemma crc_words_lin : forall ws c d,
  crc_words (Z.lxor c d) ws = Z.lxor (crc_words c ws) (advz (4 * length ws) d).
Proof.
  unfold crc_words.
  induction ws as [|w r IH]; intros c d; [now rewrite Nat.mul_0_r|].
  cbn [fold_left length].
  replace (Z.lxor (Z.lxor c d) w) with (Z.lxor (Z.lxor c w) d) by xac.
  rewrite advz_lxor, IH. f_equal.
  rewrite <- advz_add. f_equal. lia.
Qed.

Lemma crc_words_from0 : forall l c,
  crc_words c l = Z.lxor (advz (4 * length l) c) (crc_words 0 l).
Proof.
  intros l c. pose proof (crc_words_lin l 0 c) as H.
  rewrite Z.lxor_0_l in H. rewrite H. apply Z.lxor_comm.
Qed.

Lemma crc_words_app : forall l1 l2 c,
  crc_words c (l1 ++ l2)
  = Z.lxor (advz (4 * length l2) (crc_words c l1)) (crc_words 0 l2).
Proof.
  intros l1 l2 c.
  assert (Hsplit : crc_words c (l1 ++ l2) = crc_words (crc_words c l1) l2)
    by (unfold crc_words; apply fold_left_app).
  rewrite Hsplit, crc_words_from0. reflexivity.
Qed.

(** [le_words] turns a byte list whose length is a multiple of 4 into the
    word list the braid consumes, and [crc_bytes] follows. *)
Lemma crc_words_bytes : forall k l c, bytes l -> length l = (4 * k)%nat ->
  crc_bytes c l = crc_words c (le_words l).
Proof.
  induction k as [|k IH]; intros l c Hb Hk.
  - destruct l as [|b r]; [reflexivity | cbn [length] in Hk; lia].
  - destruct l as [|b0 [|b1 [|b2 [|b3 r]]]]; cbn [length] in Hk; try lia.
    assert (Hb0 : 0 <= b0 < 256) by (apply Hb; cbn; tauto).
    assert (Hb1 : 0 <= b1 < 256) by (apply Hb; cbn; tauto).
    assert (Hb2 : 0 <= b2 < 256) by (apply Hb; cbn; tauto).
    assert (Hb3 : 0 <= b3 < 256) by (apply Hb; cbn; tauto).
    cbn [le_words crc_words fold_left].
    change (b0 :: b1 :: b2 :: b3 :: r) with ([b0; b1; b2; b3] ++ r).
    unfold crc_bytes at 1. rewrite fold_left_app.
    change (fold_left crc_byte [b0; b1; b2; b3] c)
      with (crc_bytes c [b0; b1; b2; b3]).
    replace (crc_bytes c [b0; b1; b2; b3])
       with (advz 4 (Z.lxor c (le32 b0 b1 b2 b3))).
    2:{ rewrite crc_bytes_from0
          by (intros x Hx; cbn in Hx; intuition (subst; lia)).
        rewrite word_step by assumption. cbn [length].
        rewrite advz_lxor. reflexivity. }
    (* both sides are now the same statement on [r], up to unfolding *)
    apply (IH r); [intros x Hx; apply Hb; cbn; tauto | lia].
Qed.

(** The last-block combine ([crc32.c:826-844]), in closed form. *)
Lemma br_final_combine :
  forall c0 c1 c2 c3 c4 w0 w1 w2 w3 w4 rest,
    br_final {| b_c0 := c0; b_c1 := c1; b_c2 := c2; b_c3 := c3; b_c4 := c4;
                b_ws := w0 :: w1 :: w2 :: w3 :: w4 :: rest |}
    = Z.lxor (advz 20 (Z.lxor c0 w0))
      (Z.lxor (advz 16 (Z.lxor c1 w1))
      (Z.lxor (advz 12 (Z.lxor c2 w2))
      (Z.lxor (advz 8 (Z.lxor c3 w3)) (advz 4 (Z.lxor c4 w4))))).
Proof.
  intros. cbn [br_final b_ws b_c0 b_c1 b_c2 b_c3 b_c4]. unfold crc_word.
  set (x0 := Z.lxor c0 w0). set (x1 := Z.lxor c1 w1). set (x2 := Z.lxor c2 w2).
  set (x3 := Z.lxor c3 w3). set (x4 := Z.lxor c4 w4).
  rewrite (advz_lxor 4 x1), (advz_lxor 4 x2), (advz_lxor 4 x3), (advz_lxor 4 x4).
  rewrite <- !advz_add. cbn [Nat.add].
  rewrite !advz_lxor, <- !advz_add. cbn [Nat.add].
  xac.
Qed.

Lemma crc_words5 : forall w0 w1 w2 w3 w4,
  crc_words 0 [w0; w1; w2; w3; w4]
  = Z.lxor (advz 20 w0)
    (Z.lxor (advz 16 w1)
    (Z.lxor (advz 12 w2) (Z.lxor (advz 8 w3) (advz 4 w4)))).
Proof.
  intros. unfold crc_words; cbn [fold_left]. rewrite Z.lxor_0_l.
  rewrite !advz_lxor, <- !advz_add. cbn [Nat.add]. xac.
Qed.

(** The five-lane invariant.  After [m] trips the braid state holds each
    lane's partial CRC advanced by the bytes the other lanes consumed; the
    last-block combine then folds them back together. *)
Lemma braid_correct : forall m c0 c1 c2 c3 c4 ws,
  length ws = (5 * S m)%nat ->
  (forall w, In w ws -> w32 w) ->
  w32 c0 -> w32 c1 -> w32 c2 -> w32 c3 -> w32 c4 ->
  br_final (br_iter m {| b_c0 := c0; b_c1 := c1; b_c2 := c2;
                         b_c3 := c3; b_c4 := c4; b_ws := ws |})
  = Z.lxor
      (Z.lxor (advz (20 * m + 20) c0)
      (Z.lxor (advz (20 * m + 16) c1)
      (Z.lxor (advz (20 * m + 12) c2)
      (Z.lxor (advz (20 * m + 8) c3) (advz (20 * m + 4) c4)))))
      (crc_words 0 ws).
Proof.
  induction m as [|m IH]; intros c0 c1 c2 c3 c4 ws Hlen Hw H0 H1 H2 H3 H4.
  - destruct ws as [|w0 [|w1 [|w2 [|w3 [|w4 r]]]]];
      cbn [length] in Hlen; try lia.
    destruct r as [|w5 r]; [|cbn [length] in Hlen; lia].
    cbn [br_iter]. rewrite br_final_combine, crc_words5.
    cbn [Nat.mul Nat.add].
    rewrite !advz_lxor. xac.
  - destruct ws as [|w0 [|w1 [|w2 [|w3 [|w4 r]]]]];
      cbn [length] in Hlen; try lia.
    assert (Hw0 : w32 w0) by (apply Hw; cbn; tauto).
    assert (Hw1 : w32 w1) by (apply Hw; cbn; tauto).
    assert (Hw2 : w32 w2) by (apply Hw; cbn; tauto).
    assert (Hw3 : w32 w3) by (apply Hw; cbn; tauto).
    assert (Hw4 : w32 w4) by (apply Hw; cbn; tauto).
    assert (Hlr : length r = (5 * S m)%nat) by (cbn [length] in Hlen; lia).
    cbn [br_iter br_step b_ws b_c0 b_c1 b_c2 b_c3 b_c4].
    rewrite !br_one_advz by assumption.
    rewrite IH; try (apply w32_advz, w32_lxor; assumption);
      [| exact Hlr | intros x Hx; apply Hw; cbn; tauto].
    change (w0 :: w1 :: w2 :: w3 :: w4 :: r) with ([w0; w1; w2; w3; w4] ++ r).
    rewrite crc_words_app, crc_words5, Hlr.
    rewrite !advz_lxor, <- !advz_add.
    replace (20 * m + 20 + 20)%nat with (4 * (5 * S m) + 20)%nat by lia.
    replace (20 * m + 16 + 20)%nat with (4 * (5 * S m) + 16)%nat by lia.
    replace (20 * m + 12 + 20)%nat with (4 * (5 * S m) + 12)%nat by lia.
    replace (20 * m + 8 + 20)%nat with (4 * (5 * S m) + 8)%nat by lia.
    replace (20 * m + 4 + 20)%nat with (4 * (5 * S m) + 4)%nat by lia.
    replace (20 * S m + 20)%nat with (4 * (5 * S m) + 20)%nat by lia.
    replace (20 * S m + 16)%nat with (4 * (5 * S m) + 16)%nat by lia.
    replace (20 * S m + 12)%nat with (4 * (5 * S m) + 12)%nat by lia.
    replace (20 * S m + 8)%nat with (4 * (5 * S m) + 8)%nat by lia.
    replace (20 * S m + 4)%nat with (4 * (5 * S m) + 4)%nat by lia.
    xac.
Qed.

(** ** From the braid loop back to [crc32_z] *)

Lemma w32_crc_byte : forall c b, w32 c -> w32 (crc_byte c b).
Proof.
  intros c b Hc. unfold crc_byte, crc_table.
  apply w32_lxor; [now apply w32_shiftr | apply w32_crc_e].
Qed.

Lemma w32_crc_bytes : forall l c, w32 c -> w32 (crc_bytes c l).
Proof.
  unfold crc_bytes. induction l as [|b r IH]; intros c Hc; [exact Hc|].
  cbn [fold_left]. apply IH, w32_crc_byte, Hc.
Qed.

Lemma bytes_firstn : forall n l, bytes l -> bytes (firstn n l).
Proof.
  intros n l H x Hx. apply H. rewrite <- (firstn_skipn n l).
  apply in_or_app; now left.
Qed.

Lemma bytes_skipn : forall n l, bytes l -> bytes (skipn n l).
Proof.
  intros n l H x Hx. apply H. rewrite <- (firstn_skipn n l).
  apply in_or_app; now right.
Qed.

Lemma le_words_length : forall k l, length l = (4 * k)%nat -> length (le_words l) = k.
Proof.
  induction k as [|k IH]; intros l Hl.
  - destruct l as [|b0 [|b1 [|b2 [|b3 r]]]]; cbn [length] in Hl; try lia; reflexivity.
  - destruct l as [|b0 [|b1 [|b2 [|b3 r]]]]; cbn [length] in Hl; try lia.
    cbn [le_words length]. rewrite IH by lia. reflexivity.
Qed.

Lemma le_words_w32 : forall l, bytes l -> forall w, In w (le_words l) -> w32 w.
Proof.
  intro l. remember (length l) as n eqn:Hn. revert l Hn.
  induction n as [n IHn] using (well_founded_induction lt_wf).
  intros l Hn Hb w Hw.
  destruct l as [|b0 [|b1 [|b2 [|b3 r]]]]; cbn [le_words] in Hw;
    try (now cbn in Hw).
  destruct Hw as [<-|Hw].
  - apply w32_le32; apply Hb; cbn; tauto.
  - apply (IHn (length r)) with (l := r);
      [ subst n; cbn [length]; lia | reflexivity
      | intros x Hx; apply Hb; cbn; tauto | exact Hw ].
Qed.

Lemma braid_run : forall m c mid,
  bytes mid -> w32 c -> length mid = (20 * S m)%nat ->
  br_final (br_iter m {| b_c0 := c; b_c1 := 0; b_c2 := 0; b_c3 := 0; b_c4 := 0;
                         b_ws := le_words mid |})
  = crc_bytes c mid.
Proof.
  intros m c mid Hb Hc Hlen.
  assert (Hlw : length (le_words mid) = (5 * S m)%nat)
    by (apply le_words_length; lia).
  rewrite braid_correct
    by (assumption || exact Hlw || apply w32_0
        || (intros w Hw; apply (le_words_w32 mid Hb w Hw))).
  rewrite !advz_0, !Z.lxor_0_r.
  rewrite (crc_bytes_from0 mid c Hb), Hlen.
  rewrite (crc_words_bytes (5 * S m) mid 0) by (assumption || lia).
  replace (20 * m + 20)%nat with (20 * S m)%nat by lia.
  reflexivity.
Qed.

(** The braid computes the byte-at-a-time CRC, at every buffer alignment. *)
Theorem crc32_braid_eq : forall crc align bs,
  bytes bs -> crc32_z_at crc align bs = crc32_ref crc bs.
Proof.
  intros crc align bs Hb. unfold crc32_z_at, crc32_ref, NBRAID, WBYTES.
  set (c0 := u32 (Z.lnot crc)).
  assert (Hc0 : w32 c0)
    by (apply w32_small; unfold c0, u32; apply Z.mod_pos_bound; lia).
  destruct (Z.leb_spec (5 * 4 + 4 - 1) (Z.of_nat (length bs))) as [Hlen|Hlen];
    [| now rewrite crc_tail_eq].
  cbv zeta.
  set (npre := (- align) mod 4).
  assert (Hnp : 0 <= npre < 4) by (unfold npre; apply Z.mod_pos_bound; lia).
  set (pre := firstn (Z.to_nat npre) bs).
  set (rst := skipn (Z.to_nat npre) bs).
  assert (Hlpre : Z.of_nat (length pre) = npre)
    by (unfold pre; rewrite firstn_length_le by lia; lia).
  assert (Hlrst : Z.of_nat (length rst) = Z.of_nat (length bs) - npre)
    by (unfold rst; rewrite length_skipn; lia).
  set (blks := (Z.of_nat (length bs) - npre) / (5 * 4)).
  assert (Hb1 : 1 <= blks).
  { assert (H : 0 < (Z.of_nat (length bs) - npre) / (5 * 4))
      by (apply Z.div_str_pos; lia).
    unfold blks; lia. }
  assert (Hbl : 5 * 4 * blks <= Z.of_nat (length bs) - npre)
    by (unfold blks; apply Z.mul_div_le; lia).
  set (nmid := Z.to_nat (blks * 5 * 4)).
  set (mid := firstn nmid rst).
  set (tl := skipn nmid rst).
  assert (Hlmid : length mid = nmid)
    by (unfold mid; apply firstn_length_le; unfold nmid; lia).
  assert (Hbpre : bytes pre) by (apply bytes_firstn, Hb).
  assert (Hbrst : bytes rst) by (apply bytes_skipn, Hb).
  assert (Hbmid : bytes mid) by (apply bytes_firstn, Hbrst).
  assert (Hc1 : w32 (crc_bytes c0 pre)) by (apply w32_crc_bytes, Hc0).
  rewrite (braid_run (Z.to_nat (blks - 1)) (crc_bytes c0 pre) mid Hbmid Hc1)
    by (rewrite Hlmid; unfold nmid; lia).
  assert (Hcat : pre ++ mid ++ tl = bs).
  { unfold mid, tl. rewrite firstn_skipn. unfold pre, rst. apply firstn_skipn. }
  assert (Hsplit : crc_bytes c0 bs
                   = crc_bytes (crc_bytes (crc_bytes c0 pre) mid) tl).
  { rewrite <- Hcat. unfold crc_bytes. rewrite !fold_left_app. reflexivity. }
  rewrite crc_tail_eq, Hsplit. reflexivity.
Qed.

(** Corollaries the round-trip DAG actually consumes. *)
Corollary crc32_z_at_align : forall crc a b bs,
  bytes bs -> crc32_z_at crc a bs = crc32_z_at crc b bs.
Proof. intros; now rewrite !crc32_braid_eq. Qed.

Lemma w32_bound : forall x, w32 x -> 0 <= x < 4294967296.
Proof.
  intros x H. unfold w32 in H. rewrite Z.shiftr_div_pow2 in H by lia.
  change (2 ^ 32) with 4294967296 in H.
  apply Z.div_small_iff in H; [| lia]. destruct H as [H|H]; lia.
Qed.

Lemma u32_lnot_lxor : forall y, u32 (Z.lnot y) = Z.lxor (u32 y) 4294967295.
Proof.
  intro y. unfold u32. change 4294967296 with (2 ^ 32).
  rewrite <- !Z.land_ones by lia.
  change 4294967295 with (Z.ones 32).
  apply Z.bits_inj'; intros n Hn.
  rewrite Z.land_spec, Z.lxor_spec, Z.land_spec, Z.lnot_spec by lia.
  destruct (Z.ltb_spec n 32) as [Hlt|Hge].
  - rewrite Z.ones_spec_low by lia. btauto.
  - rewrite Z.ones_spec_high by lia. btauto.
Qed.

(** zlib's incremental usage: [crc32(crc32(c, a), b) = crc32(c, a ++ b)].
    libpng relies on this at every [png_calculate_crc] call
    ([pngrutil.c] / [pngwutil.c]), and it is what makes the write-side and
    read-side CRCs of one chunk the same number even though the two sides
    split the chunk into different pieces. *)
Corollary crc32_ref_app : forall crc l1 l2,
  crc32_ref crc (l1 ++ l2) = crc32_ref (crc32_ref crc l1) l2.
Proof.
  intros crc l1 l2.
  assert (Hc0 : w32 (u32 (Z.lnot crc)))
    by (apply w32_small; unfold u32; apply Z.mod_pos_bound; lia).
  set (X := crc_bytes (u32 (Z.lnot crc)) l1).
  assert (HX : w32 X) by (unfold X; now apply w32_crc_bytes).
  assert (HXo : w32 (Z.lxor X 4294967295))
    by (apply w32_lxor; [exact HX | apply w32_small; lia]).
  unfold crc32_ref. fold X.
  rewrite (u32_lnot_lxor (Z.lxor X 4294967295)).
  replace (u32 (Z.lxor X 4294967295)) with (Z.lxor X 4294967295)
    by (unfold u32; symmetry; apply Z.mod_small, w32_bound, HXo).
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
  unfold X, crc_bytes. now rewrite fold_left_app.
Qed.


(** ** 32-bit range of the CRC

    [crc32_ref]'s outer operation is [Z.lxor _ 4294967295], NOT a [u32], so
    the 32-bit range is not syntactic — which is why the
    container bridge takes it as a
    hypothesis rather than assuming it.  Three lines from the [w32] algebra
    already in this file. *)
Corollary crc32_ref_range : forall crc bs,
  0 <= crc32_ref crc bs < 4294967296.
Proof.
  intros crc bs. apply w32_bound. unfold crc32_ref.
  apply w32_lxor.
  - apply w32_crc_bytes.
    apply w32_small; unfold u32; apply Z.mod_pos_bound; lia.
  - apply w32_small; lia.
Qed.
