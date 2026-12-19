(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Bits.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Huff () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes3nat00I47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff<ValidLengthsI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff8code_forK47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff9is_prefixK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff>code_for_valueI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C46Stdlib5Lists4List9nth_errorI47Corelib4Init5Peano2le00K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C47Corelib4Init3Nat3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff2ncC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff;code_offsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff8bl_countC47Corelib4Init5Peano2ltC56Stdlib5Arith8PeanoNat3Nat3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff9code_bitsC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Logic5False00C47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9not_morphC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff;two_pow_natC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff@is_prefix_lengthC47Corelib4Init9Datatypes6lengthC47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff@code_bits_lengthC56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4HuffBis_prefix_true_iffC46Stdlib5Lists4List:length_appK47Corelib4Init9Datatypes4list02C46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith4Znat5Nat2Z8inj_succK46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03C46Stdlib5Lists4List9app_nil_rC47Corelib4Init5Logic6eq_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff=code_bits_injC46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff?code_offset_injK46Stdlib9micromega5Tauto8GFormula07C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff@is_prefix_firstnC47Corelib5Lists7ListDef6firstnC56Stdlib6ZArith6BinInt1Z3divC47Corelib4Init3Nat3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff@code_bits_firstnK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic8iff_reflC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z9pow_add_rC56Stdlib6ZArith6BinInt1Z?mul_succ_div_gtC46Stdlib9micromega;ZifyClasses9and_morphC47Corelib4Init3Nat3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff?two_pow_mul_natC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Program6Basics4flipC47Corelib7Program6Basics4implC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClassesCPreOrder_TransitiveC56Stdlib5Arith8PeanoNat3Nat;le_preorderC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes?RelationClasses<eq_SymmetricC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff;nc_mono_powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff7nc_succK46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega=RingMicromega5Psatz07".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

(** ** 1. Codewords: MSB first

    [code_bits v w] is the [w]-bit codeword whose value is [v]: bit [w-1]
    of [v] first, bit [0] of [v] last.  It is total — for [v] outside
    [[0, 2^w)] it still produces exactly [w] bits ([code_bits_length]),
    namely bits [w-1 .. 0] of [v]'s two's-complement expansion, i.e. it
    sees [v] only through [v mod 2^w] ([code_bits_mod]). *)

Fixpoint code_bits (v : Z) (w : nat) : list bool :=
  match w with
  | O => []
  | S k => Z.testbit v (Z.of_nat k) :: code_bits v k
  end.

Lemma code_bits_length : forall v w, length (code_bits v w) = w.
Proof.
  intros v w; induction w as [|k IH]; cbn [code_bits length]; [reflexivity|].
  now rewrite IH.
Qed.

(** The append form of the recursion: peel the LAST (least significant)
    bit rather than the first.  This is what makes [code_bits_firstn]
    a one-step induction. *)
Lemma code_bits_snoc : forall k v,
  code_bits v (S k) = code_bits (v / 2)%Z k ++ [Z.odd v].
Proof.
  induction k as [|k IH]; intro v.
  - reflexivity.
  - change (code_bits v (S (S k)))
      with (Z.testbit v (Z.of_nat (S k)) :: code_bits v (S k)).
    change (code_bits (v / 2)%Z (S k))
      with (Z.testbit (v / 2)%Z (Z.of_nat k) :: code_bits (v / 2)%Z k).
    rewrite (IH v). cbn [app]. f_equal.
    rewrite Nat2Z.inj_succ. symmetry. apply Z.div2_bits. lia.
Qed.

(** THE MSB/LSB DUALITY, stated.  A codeword is the REVERSE of the
    LSB-first [Bits.write_bits] of the same value at the same width.
    This is the only sanctioned way to move between the two orders. *)
Lemma code_bits_rev_write_bits : forall w v, code_bits v w = rev (write_bits w v).
Proof.
  intro w; induction w as [|k IH]; intro v; [reflexivity|].
  rewrite code_bits_snoc, (IH (v / 2)%Z).
  cbn [write_bits rev]. reflexivity.
Qed.

(** [code_bits] reads only the low [w] bits of [v].  Consequence worth
    spelling out: any error in a code's base value that shifts it by a
    MULTIPLE of [2^w] produces byte-identical codewords, so no codeword
    test can catch it — only [nc_bound] below can.  That is exactly the
    shape of the [bl_count[0]] mistake discussed in §3. *)
Lemma code_bits_mod : forall w v,
  code_bits (v mod 2 ^ Z.of_nat w)%Z w = code_bits v w.
Proof.
  intros w v. rewrite !code_bits_rev_write_bits, !write_bits_testbit.
  f_equal. apply map_ext_in. intros i Hi. apply in_seq in Hi.
  apply Z.mod_pow2_bits_low. lia.
Qed.

(** Codewords of the same width determine their value, in range. *)
Lemma code_bits_inj : forall w v1 v2,
  (0 <= v1 < 2 ^ Z.of_nat w)%Z -> (0 <= v2 < 2 ^ Z.of_nat w)%Z ->
  code_bits v1 w = code_bits v2 w -> v1 = v2.
Proof.
  intros w v1 v2 H1 H2 Heq.
  rewrite !code_bits_rev_write_bits in Heq.
  assert (Hw : write_bits w v1 = write_bits w v2).
  { rewrite <- (rev_involutive (write_bits w v1)), Heq, rev_involutive.
    reflexivity. }
  pose proof (read_bits_write_bits w v1 [] H1) as R1.
  pose proof (read_bits_write_bits w v2 [] H2) as R2.
  rewrite Hw in R1. rewrite R1 in R2. congruence.
Qed.

(** Truncating a codeword to its top [w1] bits is the codeword of the
    value shifted right — the fact the whole prefix-freeness argument
    turns on. *)
Lemma code_bits_firstn : forall w2 w1 v, w1 <= w2 ->
  firstn w1 (code_bits v w2) = code_bits (v / 2 ^ Z.of_nat (w2 - w1))%Z w1.
Proof.
  intro w2; induction w2 as [|k IH]; intros w1 v Hle.
  - assert (w1 = 0) by lia. subst w1. reflexivity.
  - destruct (Nat.eq_dec w1 (S k)) as [->|Hne].
    + replace (2 ^ Z.of_nat (S k - S k))%Z with 1%Z
        by (rewrite Nat.sub_diag; reflexivity).
      rewrite Z.div_1_r. apply firstn_all2. rewrite code_bits_length. lia.
    + assert (Hw1 : w1 <= k) by lia.
      rewrite code_bits_snoc, firstn_app, code_bits_length.
      replace (w1 - k) with 0 by lia.
      change (firstn 0 [Z.odd v]) with (@nil bool).
      rewrite app_nil_r, (IH w1 (v / 2)%Z Hw1).
      f_equal.
      rewrite Zdiv_Zdiv by (first [lia | apply Z.pow_nonneg; lia]).
      f_equal.
      replace (S k - w1) with (S (k - w1)) by lia.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.

(** ** 2. Prefixes

    [is_prefix p q] is a decision procedure, not a specification: the
    specification is [is_prefix_true_iff].  [hdecode] below does not
    require prefix-freeness in order to be DEFINED — only in order to be
    CORRECT. *)

Fixpoint is_prefix (p q : list bool) : bool :=
  match p with
  | [] => true
  | a :: p' =>
      match q with
      | [] => false
      | b :: q' => Bool.eqb a b && is_prefix p' q'
      end
  end.

Lemma is_prefix_true_iff : forall p q,
  is_prefix p q = true <-> exists r, q = p ++ r.
Proof.
  induction p as [|a p IH]; intro q.
  - split; [intros _; exists q; reflexivity | intros _; reflexivity].
  - split.
    + destruct q as [|b q]; cbn [is_prefix]; [discriminate|].
      intro H. apply andb_true_iff in H as [Hab Hp].
      apply eqb_prop in Hab. subst b.
      apply IH in Hp as [r Hr]. exists r. cbn [app]. now rewrite Hr.
    + intros [r Hr]. cbn [app] in Hr. subst q. cbn [is_prefix].
      apply andb_true_iff. split; [apply eqb_reflx|].
      apply IH. exists r. reflexivity.
Qed.

Lemma is_prefix_app : forall p r, is_prefix p (p ++ r) = true.
Proof. intros p r. apply is_prefix_true_iff. exists r. reflexivity. Qed.

Lemma is_prefix_refl : forall p, is_prefix p p = true.
Proof.
  intro p. pose proof (is_prefix_app p []) as H. rewrite app_nil_r in H. exact H.
Qed.

Lemma is_prefix_length : forall p q, is_prefix p q = true -> length p <= length q.
Proof.
  intros p q H. apply is_prefix_true_iff in H as [r ->]. rewrite length_app. lia.
Qed.

Lemma is_prefix_firstn : forall p q, is_prefix p q = true -> firstn (length p) q = p.
Proof.
  intros p q H. apply is_prefix_true_iff in H as [r ->].
  rewrite firstn_app, Nat.sub_diag.
  change (firstn 0 r) with (@nil bool). rewrite app_nil_r.
  apply firstn_all2. lia.
Qed.

Lemma is_prefix_skipn : forall p q,
  is_prefix p q = true -> p ++ skipn (length p) q = q.
Proof.
  intros p q H. apply is_prefix_true_iff in H as [r ->].
  rewrite skipn_app, Nat.sub_diag, skipn_all2 by lia. reflexivity.
Qed.

Lemma is_prefix_of_firstn : forall p q, firstn (length p) q = p -> is_prefix p q = true.
Proof.
  intros p q Hf. apply is_prefix_true_iff. exists (skipn (length p) q).
  transitivity (firstn (length p) q ++ skipn (length p) q).
  - symmetry. apply firstn_skipn.
  - rewrite Hf. reflexivity.
Qed.

(** Two prefixes of the same list are comparable.  This is the whole
    reason prefix-freeness makes a linear scan deterministic. *)
Lemma is_prefix_common : forall p q l,
  is_prefix p l = true -> is_prefix q l = true -> length p <= length q ->
  is_prefix p q = true.
Proof.
  intros p q l Hp Hq Hlen.
  apply is_prefix_of_firstn.
  rewrite <- (is_prefix_firstn q l Hq).
  rewrite firstn_firstn, Nat.min_l by exact Hlen.
  apply is_prefix_firstn. exact Hp.
Qed.

(** ** 3. Length histograms and canonical base values

    RFC 1951 §3.2.2 step 2:

<<
        code = 0;
        bl_count[0] = 0;
        for (bits = 1; bits <= MAX_BITS; bits++) {
            code = (code + bl_count[bits-1]) << 1;
            next_code[bits] = code;
        }
>>

    [count_len lengths b] is the plain histogram — how many entries of
    [lengths] equal [b].  [bl_count] is that histogram AFTER the RFC's
    [bl_count[0] = 0] fixup, and [nc] is [next_code], as a four-line
    structural recursion (no array, no [set!], no well-founded loop).

    THE FIXUP IS NOT COSMETIC.  A symbol whose length is 0 is ABSENT from
    the code, not a code of length 0; the RFC zeroes [bl_count[0]] before
    running the loop for exactly that reason.  Feeding the raw histogram
    in instead adds [z * 2^b] to every [nc b] (where [z] is the number of
    unused symbols).  That is a multiple of [2^b], so by [code_bits_mod]
    every CODEWORD comes out byte-identical and no codeword test can see
    it — but [nc_bound] becomes false, and with it the whole
    prefix-freeness argument.  [nc_1] and [nc_ignores_zero_lengths] pin
    the fixup by computation. *)

Definition count_len (lengths : list nat) (b : nat) : nat :=
  count_occ Nat.eq_dec lengths b.

Definition bl_count (lengths : list nat) (b : nat) : nat :=
  match b with
  | O => O
  | S _ => count_len lengths b
  end.

Fixpoint nc (lengths : list nat) (b : nat) : nat :=
  match b with
  | O => O
  | S b' => 2 * (nc lengths b' + bl_count lengths b')
  end.

Lemma count_len_app : forall l1 l2 b,
  count_len (l1 ++ l2) b = count_len l1 b + count_len l2 b.
Proof. intros; apply count_occ_app. Qed.

Lemma bl_count_0 : forall lengths, bl_count lengths 0 = 0.
Proof. reflexivity. Qed.

Lemma bl_count_pos : forall lengths b,
  1 <= b -> bl_count lengths b = count_len lengths b.
Proof. intros lengths [|b] H; [lia|reflexivity]. Qed.

Lemma nc_0 : forall lengths, nc lengths 0 = 0.
Proof. reflexivity. Qed.

(** The RFC's [bl_count[0] = 0], visible. *)
Lemma nc_1 : forall lengths, nc lengths 1 = 0.
Proof. reflexivity. Qed.

Lemma nc_succ : forall lengths b,
  nc lengths (S b) = 2 * (nc lengths b + bl_count lengths b).
Proof. reflexivity. Qed.

(** The blueprint's [ncRec blCount (b+1) = (ncRec blCount b + blCount[b]) * 2],
    verbatim, on the range where the histogram is the raw count. *)
Lemma nc_succ_pos : forall lengths b, 1 <= b ->
  nc lengths (S b) = 2 * (nc lengths b + count_len lengths b).
Proof. intros lengths b H. rewrite nc_succ, bl_count_pos by lia. reflexivity. Qed.

(** [nc] at least doubles per level. *)
Lemma nc_mono_pow : forall lengths b k, 2 ^ k * nc lengths b <= nc lengths (b + k).
Proof.
  intros lengths b k; induction k as [|k IH].
  - rewrite Nat.add_0_r. cbn [Nat.pow]. lia.
  - replace (b + S k) with (S (b + k)) by lia.
    rewrite nc_succ. cbn [Nat.pow]. nia.
Qed.

(** ** 4. Kraft sums and validity

    [kraft_term maxBits len] is the leaf weight [2^(maxBits - len)] of a
    code of length [len], and 0 for an absent symbol ([len = 0]).
    [kraft_sum_from lengths maxBits b] adds the weights of all entries
    with length at least [b] (so entries of length 0 never contribute).

    [ValidLengths] is the Kraft INEQUALITY, not the equality: RFC 1951
    admits incomplete codes, and zlib deliberately accepts the
    single-symbol distance code ([valid_lengths_incomplete] below).
    Everything is [nat]: no rationals, no division. *)

Definition kraft_term (maxBits len : nat) : nat :=
  match len with
  | O => O
  | S _ => 2 ^ (maxBits - len)
  end.

Definition kraft_at (maxBits b len : nat) : nat :=
  if b <=? len then kraft_term maxBits len else 0.

Definition kraft_sum_from (lengths : list nat) (maxBits b : nat) : nat :=
  list_sum (map (kraft_at maxBits b) lengths).

Definition kraft_sum (lengths : list nat) (maxBits : nat) : nat :=
  kraft_sum_from lengths maxBits 0.

Definition ValidLengths (lengths : list nat) (maxBits : nat) : Prop :=
  (forall len, In len lengths -> len <= maxBits)
  /\ kraft_sum lengths maxBits <= 2 ^ maxBits.

Definition valid_lengths_b (lengths : list nat) (maxBits : nat) : bool :=
  forallb (fun len => len <=? maxBits) lengths
  && (kraft_sum lengths maxBits <=? 2 ^ maxBits).

Lemma valid_lengths_reflect : forall lengths maxBits,
  reflect (ValidLengths lengths maxBits) (valid_lengths_b lengths maxBits).
Proof.
  intros lengths maxBits. apply iff_reflect. unfold ValidLengths, valid_lengths_b.
  split.
  - intros [H1 H2]. apply andb_true_iff. split.
    + apply forallb_forall. intros x Hx. apply Nat.leb_le. apply H1, Hx.
    + apply Nat.leb_le. exact H2.
  - intro H. apply andb_true_iff in H as [Ha Hb]. split.
    + intros len Hin. apply Nat.leb_le.
      exact (proj1 (forallb_forall _ _) Ha len Hin).
    + apply Nat.leb_le. exact Hb.
Qed.

Corollary valid_lengths_b_true : forall lengths maxBits,
  valid_lengths_b lengths maxBits = true -> ValidLengths lengths maxBits.
Proof.
  intros lengths maxBits H.
  destruct (valid_lengths_reflect lengths maxBits); [assumption|discriminate].
Qed.

Corollary valid_lengths_b_false : forall lengths maxBits,
  valid_lengths_b lengths maxBits = false -> ~ ValidLengths lengths maxBits.
Proof.
  intros lengths maxBits H.
  destruct (valid_lengths_reflect lengths maxBits); [discriminate|assumption].
Qed.

Lemma kraft_at_lt : forall maxBits b len, len < b -> kraft_at maxBits b len = 0.
Proof.
  intros maxBits b len H. unfold kraft_at.
  replace (b <=? len) with false by (symmetry; apply Nat.leb_gt; lia). reflexivity.
Qed.

Lemma kraft_at_ge : forall maxBits b len,
  b <= len -> kraft_at maxBits b len = kraft_term maxBits len.
Proof.
  intros maxBits b len H. unfold kraft_at.
  replace (b <=? len) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
Qed.

Lemma kraft_sum_from_nil : forall maxBits b, kraft_sum_from [] maxBits b = 0.
Proof. reflexivity. Qed.

Lemma kraft_sum_from_cons : forall len l maxBits b,
  kraft_sum_from (len :: l) maxBits b
  = kraft_at maxBits b len + kraft_sum_from l maxBits b.
Proof. reflexivity. Qed.

(** Peeling one level off a Kraft sum. *)
Lemma kraft_sum_from_step : forall maxBits b lengths,
  kraft_sum_from lengths maxBits b
  = count_len lengths b * kraft_term maxBits b + kraft_sum_from lengths maxBits (S b).
Proof.
  intros maxBits b lengths. unfold count_len.
  induction lengths as [|len l IH].
  - cbn. lia.
  - rewrite !kraft_sum_from_cons, IH.
    destruct (Nat.eq_dec len b) as [He|Hne].
    + subst len.
      rewrite (count_occ_cons_eq Nat.eq_dec l (eq_refl b)).
      rewrite (kraft_at_ge maxBits b b (Nat.le_refl b)).
      rewrite (kraft_at_lt maxBits (S b) b (Nat.lt_succ_diag_r b)).
      nia.
    + rewrite (count_occ_cons_neq Nat.eq_dec l Hne).
      assert (Hsame : kraft_at maxBits b len = kraft_at maxBits (S b) len).
      { destruct (Nat.le_gt_cases b len) as [Hle|Hlt].
        - rewrite (kraft_at_ge maxBits b len Hle).
          rewrite (kraft_at_ge maxBits (S b) len) by lia. reflexivity.
        - rewrite (kraft_at_lt maxBits b len Hlt).
          rewrite (kraft_at_lt maxBits (S b) len) by lia. reflexivity. }
      rewrite Hsame. lia.
Qed.

(** The same step, in the [bl_count] form the [nc] recurrence uses. *)
Lemma kraft_sum_from_step_bl : forall maxBits b lengths,
  kraft_sum_from lengths maxBits b
  = bl_count lengths b * 2 ^ (maxBits - b) + kraft_sum_from lengths maxBits (S b).
Proof.
  intros maxBits b lengths. rewrite (kraft_sum_from_step maxBits b lengths).
  destruct b as [|b]; cbn [bl_count kraft_term]; lia.
Qed.

(** ** 5. The conservation law and the bound

    Everything canonical codes need, in two lemmas. *)

Theorem nc_kraft_conservation : forall lengths maxBits b, b <= maxBits ->
  nc lengths b * 2 ^ (maxBits - b) + kraft_sum_from lengths maxBits b
  = kraft_sum_from lengths maxBits 0.
Proof.
  intros lengths maxBits b. induction b as [|b IH]; intro Hb.
  - cbn [nc]. lia.
  - assert (Hb' : b <= maxBits) by lia. specialize (IH Hb').
    rewrite nc_succ.
    rewrite (kraft_sum_from_step_bl maxBits b lengths) in IH.
    assert (Hp : 2 ^ (maxBits - b) = 2 * 2 ^ (maxBits - S b)).
    { replace (maxBits - b) with (S (maxBits - S b)) by lia.
      cbn [Nat.pow]. lia. }
    rewrite Hp in IH. nia.
Qed.

Lemma two_pow_pos : forall k, 0 < 2 ^ k.
Proof. induction k as [|k IH]; cbn [Nat.pow]; lia. Qed.

(** [nc b + bl_count b] is the first code value of length [b+1], halved;
    Kraft says it fits in [b] bits. *)
Theorem nc_count_bound : forall lengths maxBits b,
  ValidLengths lengths maxBits -> b <= maxBits ->
  nc lengths b + bl_count lengths b <= 2 ^ b.
Proof.
  intros lengths maxBits b [_ Hk] Hb.
  pose proof (nc_kraft_conservation lengths maxBits b Hb) as Hc.
  rewrite (kraft_sum_from_step_bl maxBits b lengths) in Hc.
  unfold kraft_sum in Hk.
  assert (Hpow : 2 ^ b * 2 ^ (maxBits - b) = 2 ^ maxBits).
  { rewrite <- Nat.pow_add_r. f_equal. lia. }
  apply (proj2 (Nat.mul_le_mono_pos_r
                  (nc lengths b + bl_count lengths b) (2 ^ b)
                  (2 ^ (maxBits - b)) (two_pow_pos (maxBits - b)))).
  rewrite Hpow. nia.
Qed.

(** The blueprint's [nc_bound].  The [1 <= b] hypothesis is not
    decoration: at [b = 0] the left-hand side counts the ABSENT symbols
    and can be arbitrarily large, while [2^0 = 1]. *)
Corollary nc_bound : forall lengths maxBits b,
  ValidLengths lengths maxBits -> 1 <= b -> b <= maxBits ->
  nc lengths b + count_len lengths b <= 2 ^ b.
Proof.
  intros lengths maxBits b HV H1 Hb.
  rewrite <- (bl_count_pos lengths b H1).
  exact (nc_count_bound lengths maxBits b HV Hb).
Qed.

(** ** 6. [code_for] / [all_codes] / [code_table]

    [code_for lengths maxBits sym] is total and unconditional: [None] if
    [sym] is out of range, or its length is 0, or its length exceeds
    [maxBits]; otherwise the canonical codeword.  The value is
    [nc lengths len] plus the number of EARLIER symbols with the SAME
    length ([code_offset]).

    [code_table] is [all_codes] with the components flipped, and it is
    named rather than inlined on purpose: symbol-first and codeword-first
    tables both occur, and prefix-freeness is a statement about the
    codeword-first one.

    COMPLEXITY, honestly.  Both [nc] and [code_offset] are recomputed per
    symbol, exactly as in the blueprint, so [all_codes] is quadratic in
    [length lengths].  Hoisting them would mean either a memo table in
    [code_for]'s statement or a fold whose equality with the per-symbol
    spec is its own proof obligation; neither is worth complicating the
    statements for, since the only reductions this layer performs
    are the small worked examples at the bottom of this file.  The
    executable table builder is [inftrees.c]'s, in another file. *)

Definition code_offset (lengths : list nat) (sym len : nat) : nat :=
  count_len (firstn sym lengths) len.

Definition code_for (lengths : list nat) (maxBits sym : nat) : option (list bool) :=
  match nth_error lengths sym with
  | None => None
  | Some len =>
      if (len =? 0) || (maxBits <? len) then None
      else Some (code_bits (Z.of_nat (nc lengths len + code_offset lengths sym len)) len)
  end.

Definition code_entry (lengths : list nat) (maxBits sym : nat)
                      (acc : list (nat * list bool)) : list (nat * list bool) :=
  match code_for lengths maxBits sym with
  | Some cw => (sym, cw) :: acc
  | None => acc
  end.

Definition all_codes (lengths : list nat) (maxBits : nat) : list (nat * list bool) :=
  fold_right (code_entry lengths maxBits) [] (seq 0 (length lengths)).

Definition code_table (lengths : list nat) (maxBits : nat) : list (list bool * nat) :=
  map (fun p => (snd p, fst p)) (all_codes lengths maxBits).

Lemma code_for_inv : forall lengths maxBits sym cw,
  code_for lengths maxBits sym = Some cw ->
  exists len, nth_error lengths sym = Some len
           /\ 1 <= len /\ len <= maxBits
           /\ cw = code_bits (Z.of_nat (nc lengths len + code_offset lengths sym len)) len.
Proof.
  intros lengths maxBits sym cw H. unfold code_for in H.
  destruct (nth_error lengths sym) as [len|] eqn:E; [|discriminate].
  destruct ((len =? 0) || (maxBits <? len)) eqn:Eb; [discriminate|].
  apply orb_false_iff in Eb as [E1 E2].
  apply Nat.eqb_neq in E1. apply Nat.ltb_ge in E2.
  exists len. split; [reflexivity|]. split; [lia|]. split; [lia|]. congruence.
Qed.

Lemma code_for_range : forall lengths maxBits sym cw,
  code_for lengths maxBits sym = Some cw -> sym < length lengths.
Proof.
  intros lengths maxBits sym cw H. unfold code_for in H.
  destruct (nth_error lengths sym) eqn:E; [|discriminate].
  apply nth_error_Some. rewrite E. discriminate.
Qed.

Lemma fold_code_entry_In : forall lengths maxBits L sym cw,
  In (sym, cw) (fold_right (code_entry lengths maxBits) [] L)
  <-> In sym L /\ code_for lengths maxBits sym = Some cw.
Proof.
  intros lengths maxBits L. induction L as [|s L IH]; intros sym cw.
  - cbn [fold_right In]. split; [contradiction | intros [[] _]].
  - cbn [fold_right]. unfold code_entry at 1.
    destruct (code_for lengths maxBits s) as [cws|] eqn:Es.
    + cbn [In]. split.
      * intros [Heq | Hin].
        -- inversion Heq; subst. split; [left; reflexivity|exact Es].
        -- apply IH in Hin as [H1 H2]. split; [right; exact H1|exact H2].
      * intros [[Heq|Hin] Hc].
        -- subst s. left. rewrite Es in Hc. inversion Hc. reflexivity.
        -- right. apply IH. split; assumption.
    + cbn [In]. split.
      * intro Hin. apply IH in Hin as [H1 H2]. split; [right; exact H1|exact H2].
      * intros [[Heq|Hin] Hc].
        -- subst s. rewrite Es in Hc. discriminate.
        -- apply IH. split; assumption.
Qed.

Theorem all_codes_In_iff : forall lengths maxBits sym cw,
  In (sym, cw) (all_codes lengths maxBits) <-> code_for lengths maxBits sym = Some cw.
Proof.
  intros lengths maxBits sym cw. unfold all_codes.
  rewrite fold_code_entry_In. split.
  - intros [_ H]; exact H.
  - intro H. split; [|exact H].
    pose proof (code_for_range lengths maxBits sym cw H) as Hlt.
    apply in_seq. lia.
Qed.

Theorem code_table_In_iff : forall lengths maxBits sym cw,
  In (cw, sym) (code_table lengths maxBits) <-> code_for lengths maxBits sym = Some cw.
Proof.
  intros lengths maxBits sym cw. unfold code_table. rewrite in_map_iff. split.
  - intros [[s c] [Heq Hin]]. cbn [fst snd] in Heq. inversion Heq; subst.
    apply all_codes_In_iff in Hin. exact Hin.
  - intro H. exists (sym, cw). split; [reflexivity|].
    apply all_codes_In_iff. exact H.
Qed.

(** ** 7. The crown jewel: canonical codes are prefix free

    Two ingredients: the offset of a symbol is strictly monotone in the
    symbol index (so distinct symbols of the same length get distinct
    values), and [nc_bound] (so a value never overflows its width). *)

Lemma code_offset_mono : forall lengths s1 s2 len,
  s1 < s2 -> nth_error lengths s1 = Some len ->
  code_offset lengths s1 len < code_offset lengths s2 len.
Proof.
  intros lengths s1 s2 len Hlt Hn.
  apply nth_error_split in Hn as [l1 [l2 [-> Hl1]]].
  unfold code_offset, count_len.
  rewrite !firstn_app, Hl1, Nat.sub_diag.
  change (firstn 0 (len :: l2)) with (@nil nat).
  rewrite app_nil_r.
  rewrite (@firstn_all2 nat s1 l1) by lia.
  rewrite (@firstn_all2 nat s2 l1) by lia.
  rewrite count_occ_app.
  replace (s2 - s1) with (S (s2 - s1 - 1)) by lia.
  cbn [firstn].
  rewrite (count_occ_cons_eq Nat.eq_dec (firstn (s2 - s1 - 1) l2) (eq_refl len)).
  lia.
Qed.

Lemma code_offset_inj : forall lengths s1 s2 len,
  nth_error lengths s1 = Some len -> nth_error lengths s2 = Some len ->
  code_offset lengths s1 len = code_offset lengths s2 len -> s1 = s2.
Proof.
  intros lengths s1 s2 len H1 H2 Heq.
  destruct (lt_eq_lt_dec s1 s2) as [[Hlt|Heqs]|Hgt]; [|exact Heqs|].
  - pose proof (code_offset_mono lengths s1 s2 len Hlt H1). lia.
  - pose proof (code_offset_mono lengths s2 s1 len Hgt H2). lia.
Qed.

Lemma code_offset_lt : forall lengths sym len,
  nth_error lengths sym = Some len ->
  code_offset lengths sym len < count_len lengths len.
Proof.
  intros lengths sym len H.
  apply nth_error_split in H as [l1 [l2 [-> Hl1]]].
  unfold code_offset, count_len.
  rewrite firstn_app, Hl1, Nat.sub_diag.
  change (firstn 0 (len :: l2)) with (@nil nat).
  rewrite app_nil_r, (@firstn_all2 nat sym l1) by lia.
  rewrite count_occ_app, (count_occ_cons_eq Nat.eq_dec l2 (eq_refl len)).
  lia.
Qed.

Lemma two_pow_nat : forall k, (2 ^ Z.of_nat k)%Z = Z.of_nat (2 ^ k).
Proof. intro k. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Lemma two_pow_mul_nat : forall k n,
  (2 ^ Z.of_nat k * (Z.of_nat n + 1))%Z = Z.of_nat (2 ^ k * (n + 1)).
Proof.
  intros k n. rewrite Nat2Z.inj_mul, Nat2Z.inj_add, two_pow_nat. reflexivity.
Qed.

(** Everything the prefix-freeness argument needs about one codeword,
    in one package. *)
Lemma code_for_value : forall lengths maxBits sym cw,
  ValidLengths lengths maxBits ->
  code_for lengths maxBits sym = Some cw ->
  exists len v,
       nth_error lengths sym = Some len
    /\ 1 <= len /\ len <= maxBits
    /\ v = nc lengths len + code_offset lengths sym len
    /\ nc lengths len <= v
    /\ v + 1 <= nc lengths len + bl_count lengths len
    /\ v < 2 ^ len
    /\ cw = code_bits (Z.of_nat v) len.
Proof.
  intros lengths maxBits sym cw HV H.
  apply code_for_inv in H as [len [Hn [H1 [Hm Hcw]]]].
  exists len, (nc lengths len + code_offset lengths sym len).
  pose proof (code_offset_lt lengths sym len Hn) as Ho.
  pose proof (bl_count_pos lengths len H1) as Hb.
  pose proof (nc_count_bound lengths maxBits len HV Hm) as Hbd.
  split; [exact Hn|]. split; [exact H1|]. split; [exact Hm|].
  split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. exact Hcw.
Qed.

Theorem canonical_prefix_free : forall lengths maxBits s1 s2 cw1 cw2,
  ValidLengths lengths maxBits ->
  code_for lengths maxBits s1 = Some cw1 ->
  code_for lengths maxBits s2 = Some cw2 ->
  s1 <> s2 ->
  is_prefix cw1 cw2 = false.
Proof.
  ltac2:(KReplay.run1 (kr_t_Huff ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3g0000S10g000PS11O1Q11Q11Q11Q10g000oS12O1Q10Q12O1g001Of5f4O2g0030S13g003JS14Q10Q12O1O1S15g003lS16f6f5f4O3g005IS17Q10Q12O1f2O2S18O3Q13Q15Q16f7f6f4O3Q18O3g005kS19Q13Q11f6f5O3O1g006DS1:f5f4O2Q12g007bS1;Q12f0O2Q13Q12Q1:f6f5O2f0O3Q12Q13Q12Q1:f8f7O2f0O3Q13Q12f1g008<S1<O3i202HppB1120f1Q13Q12Q1:f7f6O2S1=g008\S1>O3g009<Q13Q12Q1>Q1<O3g009[S1?f<f;f:f8f6f5O6g00;>S1@Q11Q11Q1@Q11Q11g00;XS1AQ13Q14Q11O1g00<3S1BQ11f>f<O3Q17Q11f1O2S1CO3Q1Ag00<QS1Dg00<kS1Eg00=JS1FO1f1O2S1GQ1AQ1Df1f=O2Q1AQ13Q11f0g00=iS1Hg00>@S1If>f1O2S1Jg00?WS1Kf>f<f1O3O2O3Q1AQ1DQ1Jf0O2Q1AQ1DQ1Hf0Q1EQ1FO1O2S1LQ1HQ1Jg00A7S1Mf>f1O2O2O2Q1Ag00BTS1Nf0g00BlS1OQ1EQ1EQ1FO1O1S1Pf1O2O2S1QQ13Q10Q12O1f:g00CLS1Rg00DjS1Sf0O1f1O2S1TO3O2O2O2O2O2O2O2i211vpB0121O2i223lenpB0122O2Q1@Q11Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11f?f=O3Q1CO3Q1AQ1GQ1AQ1Df1f>O2Q1AQ13Q11f0Q1HQ1If?f1O2S1UQ1Kf?f=f1O3O2O3Q1AQ1DQ1Uf0O2Q1AQ1DQ1LQ1HQ1UQ1Mf?f1O2O2O2Q1AQ1QQ13Q10Q12O1f;Q1TO3O2O2O2O2O2O2O2pB0121O2pB0122g00EJS1Vf0Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fAf?O3Q1CO3Q1AQ1GQ1AQ1Df1f@O2Q1AQ13Q11f0Q1HQ1IfAf1O2S1WQ1KfAf?f1O3O2O3Q1AQ1DQ1Wf0O2Q1AQ1DQ1LQ1HQ1WQ1MfAf1O2O2O2Q1AQ1QQ13Q10Q12O1f=Q1TO3O2O2O2O2O2O2O2pB0121O2Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fBf@O3Q17Q11f2O2S1XO3Q1AQ1DQ1EQ1FO1f2O2S1YQ1AQ1Df2fAO2Q1AQ13Q11f0Q1HQ1IfBf2O2S1ZQ1KfBf@f2O3O2O3Q1AQ1DQ1Zf0O2Q1AQ1DQ1LQ1HQ1ZQ1MfBf2O2O2O2Q1AQ1Nf0Q1OQ1Pf2O2O2S1[Q13Q10Q12O1f>Q1RQ1Sf0O1f2O2S1\O3O2O2O2O2O2O2O2pB0121Q1Vf0Q11Q1AQ13Q14Q11O1Q1BQ11fDfBO3Q17Q11f4O2S1]O3Q1AQ1DQ1EQ1FO1f4O2S1^Q1AQ1Df4fCO2Q1AQ13Q11f0Q1HQ1IfDf4O2S1_Q1KfDfBf4O3O2O3Q1AQ1DQ1_f0O2Q1AQ1DQ1LQ1HQ1_Q1MfDf4O2O2O2Q1AQ1Nf0Q1OQ1Pf4O2O2S1`Q13Q10Q12O1f@Q1RQ1Sf0O1f4O2S1aO3O2O2O2O2O2O2O2Q1AQ13Q14Q11O1Q1BQ11fEfCO3Q17Q11f5O2S1bO3Q1AQ1DQ1EQ1FO1f5O2S1cQ1AQ1Df5fDO2Q1AQ13Q11f1Q1HQ1IfEf5O2S1dQ1KfEfCf5O3O2O3Q1AQ1DQ1df1O2Q1AQ1DQ1Hf1Q1EQ1FO1O2S1eQ1HQ1dQ1MfEf5O2O2O2Q1AQ1Nf1Q1OQ1Pf5O2O2S1fQ13Q10Q12O1fAQ1RQ1Sf1O1f5O2S1gO3O2O2O2O2O2O2Q1Vf0Q13Q14Q11O1Q1BQ11fGfEO3Q17Q11f7O2S1hO3Q1AQ1DQ1EQ1FO1f8O2S1iQ1AQ1Df8fGO2Q1AQ13Q11f4Q1HQ1IfHf8O2S1jQ1KfHfFf8O3O2O3Q1AQ1DQ1jf4O2Q1AQ1DQ1Hf4Q1EQ1FO1O2S1kQ1HQ1jQ1MfHf8O2O2O2Q1AQ1Nf4Q1OQ1Pf8O2O2S1lQ13Q10Q12O1fDQ1RQ1Sf4O1f8O2S1mO3O2O2O2O2O2O2Q1AQ1DQ1EQ1FO1f9O2S1nQ1AQ1Df9fHO2Q1AQ13Q11f5Q1HQ1IfIf9O2S1oQ1KfIfGf9O3O2O3Q1AQ1DQ1of5O2Q1AQ1DQ1Hf5Q1EQ1FO1O2S1pQ1HQ1oQ1MfIf9O2O2O2Q1AQ1Nf5Q1OQ1Pf9O2O2S1qQ13Q10Q12O1fEQ1RQ1Sf5O1f9O2S1rO3O2O2O2O2O2Q1Vf0Q1DQ1EQ1FO1f;O2S1sQ1AQ1Df<fKO2Q1AQ13Q11f8Q1HQ1IfLf<O2S1tQ1KfLfJf<O3O2O3Q1AQ1DQ1tf8O2Q1AQ1DQ1Hf8Q1EQ1FO1O2S1uQ1HQ1tQ1MfLf<O2O2O2Q1AQ1Nf8Q1OQ1Pf<O2O2S1vQ13Q10Q12O1fHQ1RQ1Sf8O1f<O2S1wO3O2O2O2O2O2Q1AQ1Df=fLO2Q1AQ13Q11f9Q1HQ1IfMf=O2S1xQ1KfMfKf=O3O2O3Q1AQ1DQ1xf9O2Q1AQ1DQ1Hf9Q1EQ1FO1O2S1yQ1HQ1xQ1MfMf=O2O2O2Q1AQ1Nf9Q1OQ1Pf=O2O2S1zQ13Q10Q12O1fIQ1RQ1Sf9O1f=O2S1{O3O2O2O2O2Q1Vf0Q1Df?fNO2Q1AQ13Q11f<Q1HQ1IfPf@O2S1|Q1KfPfNf@O3O2O3Q1AQ1DQ1|f<O2Q1AQ1DQ1Hf<Q1EQ1FO1O2S1}Q1HQ1|Q1MfPf@O2O2O2Q1AQ1Nf<Q1OQ1Pf@O2O2S1~Q13Q10Q12O1fLQ1RQ1Sf<O1f@O2S20O3O2O2O2O2Q1AQ13Q11f=Q1HQ1IfQfAO2S21Q1KfQfOfAO3O2O3Q1AQ1DQ21f=O2Q1AQ1DQ1Hf=Q1EQ1FO1O2S22Q1HQ21Q1MfQfAO2O2O2Q1AQ1Nf=Q1OQ1PfAO2O2S23Q13Q10Q12O1fMQ1RQ1Sf=O1fAO2S24O3O2O2O2Q1Vf0Q13Q11f?Q1HQ1IfSfCO2Q1KfSfQfCO3O2O3Q1AQ1DQ1IfTfDO2S25f@O2Q1AQ1DQ1Hf@Q1EQ1FO1O2S26Q1HQ25Q1MfTfDO2O2O2Q1AQ1Nf@Q1OQ1PfDO2O2S27Q13Q10Q12O1fPQ1RQ1Sf@O1fDO2S28O3O2O2O2Q1AQ1DQ1IfUfEO2S29fAO2Q1AQ1DQ1HfAQ1EQ1FO1O2S2:Q1HQ29Q1MfUfEO2O2O2Q1AQ1NfAQ1OQ1PfEO2O2S2;Q13Q10Q12O1fQQ1RQ1SfAO1fEO2S2<O3O2O2Q1Vf0Q1DQ1IfWfGO2fCO2Q1AQ1DQ1HfDQ1EQ1FO1O2S2=Q1HQ1IfXfHO2Q1MfXfHO2O2O2Q1AQ1NfDQ1OQ1PfHO2O2S2>Q13Q10Q12O1fTQ1RQ1SfDO1fHO2S2?O3O2O2Q1AQ1DQ1HfEQ1EQ1FO1O2S2@Q1HQ1IfYfIO2Q1MfYfIO2O2O2Q1AQ1NfEQ1OQ1PfIO2O2S2AQ13Q10Q12O1fUQ1RQ1SfEO1fIO2S2BO3O2Q1Vf0Q1DQ1HfGQ1EQ1FO1O2S2CQ1HQ1If[fKO2Q1Mf[fKO2O2O2Q1AQ1NfHQ1OQ1PfLO2O2S2DQ13Q10Q12O1fXQ1RQ1SfHO1fLO2S2EO3O2Q1AQ1NfIQ1OQ1PfMO2O2S2FQ13Q10Q12O1fYQ1RQ1SfIO1fMO2S2GO3Q1Vf0Q1NfKQ1OQ1PfOO2O2S2HQ13Q10Q12O1f\Q1RQ1SfLO1fPO2S2IO3Q1?faf`f^f\f[fYO6Q1@Q11Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fcf`O3Q1CO3Q1AQ1GQ1AQ1Df1fbO2Q1AQ13Q11f0Q1HQ1Ifcf1O2S2JQ1Kfcf`f1O3O2O3Q1AQ1DQ2Jf0O2Q1AQ1DQ1LQ1HQ2JQ1Mfcf1O2O2O2Q1AQ1QQ13Q10Q12O1f^Q1TO3O2O2O2O2O2O2O2pB0121O2pB0122O2Q1@Q11Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fdfaO3Q1CO3Q1AQ1GQ1AQ1Df1fcO2Q1AQ13Q11f0Q1HQ1Ifdf1O2S2KQ1Kfdfaf1O3O2O3Q1AQ1DQ2Kf0O2Q1AQ1DQ1LQ1HQ2KQ1Mfdf1O2O2O2Q1AQ1QQ13Q10Q12O1f_Q1TO3O2O2O2O2O2O2O2pB0121O2pB0122Q1Vf0Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fffcO3Q1CO3Q1AQ1GQ1AQ1Df1feO2Q1AQ13Q11f0Q1HQ1Ifff1O2S2LQ1Kfffcf1O3O2O3Q1AQ1DQ2Lf0O2Q1AQ1DQ1LQ1HQ2LQ1Mfff1O2O2O2Q1AQ1QQ13Q10Q12O1faQ1TO3O2O2O2O2O2O2O2pB0121O2Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fgfdO3Q1XO3Q1AQ1YQ1AQ1Df2ffO2Q1AQ13Q11f0Q1HQ1Ifgf2O2S2MQ1Kfgfdf2O3O2O3Q1AQ1DQ2Mf0O2Q1AQ1DQ1LQ1HQ2MQ1Mfgf2O2O2O2Q1AQ1[Q13Q10Q12O1fbQ1\O3O2O2O2O2O2O2O2pB0121Q1Vf0Q11Q1AQ13Q14Q11O1Q1BQ11fiffO3Q1]O3Q1AQ1^Q1AQ1Df4fhO2Q1AQ13Q11f0Q1HQ1Ifif4O2S2NQ1Kfifff4O3O2O3Q1AQ1DQ2Nf0O2Q1AQ1DQ1LQ1HQ2NQ1Mfif4O2O2O2Q1AQ1`Q13Q10Q12O1fdQ1aO3O2O2O2O2O2O2O2Q1AQ13Q14Q11O1Q1BQ11fjfgO3Q1bO3Q1AQ1cQ1AQ1Df5fiO2Q1AQ13Q11f1Q1HQ1Ifjf5O2S2OQ1Kfjfgf5O3O2O3Q1AQ1DQ2Of1O2Q1AQ1DQ1eQ1HQ2OQ1Mfjf5O2O2O2Q1AQ1fQ13Q10Q12O1feQ1gO3O2O2O2O2O2O2Q1Vf0Q13Q14Q11O1Q1BQ11flfiO3Q1hO3Q1AQ1iQ1AQ1Df8flO2Q1AQ13Q11f4Q1HQ1Ifmf8O2S2PQ1Kfmfjf8O3O2O3Q1AQ1DQ2Pf4O2Q1AQ1DQ1kQ1HQ2PQ1Mfmf8O2O2O2Q1AQ1lQ13Q10Q12O1fhQ1mO3O2O2O2O2O2O2Q1AQ1nQ1AQ1Df9fmO2Q1AQ13Q11f5Q1HQ1Ifnf9O2S2QQ1Kfnfkf9O3O2O3Q1AQ1DQ2Qf5O2Q1AQ1DQ1pQ1HQ2QQ1Mfnf9O2O2O2Q1AQ1qQ13Q10Q12O1fiQ1rO3O2O2O2O2O2Q1Vf0Q1sQ1AQ1Df<fpO2Q1AQ13Q11f8Q1HQ1Ifqf<O2S2RQ1Kfqfnf<O3O2O3Q1AQ1DQ2Rf8O2Q1AQ1DQ1uQ1HQ2RQ1Mfqf<O2O2O2Q1AQ1vQ13Q10Q12O1flQ1wO3O2O2O2O2O2Q1AQ1Df=fqO2Q1AQ13Q11f9Q1HQ1Ifrf=O2S2SQ1Kfrfof=O3O2O3Q1AQ1DQ2Sf9O2Q1AQ1DQ1yQ1HQ2SQ1Mfrf=O2O2O2Q1AQ1zQ13Q10Q12O1fmQ1{O3O2O2O2O2Q1Vf0Q1Df?fsO2Q1AQ13Q11f<Q1HQ1Ifuf@O2S2TQ1Kfufrf@O3O2O3Q1AQ1DQ2Tf<O2Q1AQ1DQ1}Q1HQ2TQ1Mfuf@O2O2O2Q1AQ1~Q13Q10Q12O1fpQ20O3O2O2O2O2Q1AQ13Q11f=Q1HQ1IfvfAO2S2UQ1KfvfsfAO3O2O3Q1AQ1DQ2Uf=O2Q1AQ1DQ22Q1HQ2UQ1MfvfAO2O2O2Q1AQ23Q13Q10Q12O1fqQ24O3O2O2O2Q1Vf0Q13Q11f?Q1HQ1IfxfCO2Q1KfxfufCO3O2O3Q1AQ1DQ1IfyfDO2S2Vf@O2Q1AQ1DQ26Q1HQ2VQ1MfyfDO2O2O2Q1AQ27Q13Q10Q12O1ftQ28O3O2O2O2Q1AQ1DQ1IfzfEO2S2WfAO2Q1AQ1DQ2:Q1HQ2WQ1MfzfEO2O2O2Q1AQ2;Q13Q10Q12O1fuQ2<O3O2O2Q1Vf0Q1DQ1If|fGO2fCO2Q1AQ1DQ2=Q1HQ1If}fHO2Q1Mf}fHO2O2O2Q1AQ2>Q13Q10Q12O1fxQ2?O3O2O2Q1AQ1DQ2@Q1HQ1If~fIO2Q1Mf~fIO2O2O2Q1AQ2AQ13Q10Q12O1fyQ2BO3O2Q1Vf0Q1DQ2CQ1HQ1Ip+01AfKO2Q1Mp+01AfKO2O2O2Q1AQ2DQ13Q10Q12O1f|Q2EO3O2Q1AQ2FQ13Q10Q12O1f}Q2GO3Q1Vf0Q2HQ13Q10Q12O1p+01AQ2IO3g00EgS2XQ10Q12O1Q1RQ1SfrO1fvO2S2YQ10Q12O1Q13Q12Q1:f0p+01CO2Q1>O3Q1VpB1120i233cw1pB0123Q13Q12Q1:Q2Yp+01BO2Q1>O3Q2XQ10Q12O1Q1RQ1SfNO1fRO2S2ZQ10Q12O1Q13Q12Q1:Q1RQ1SftO1fxO2f0O2Q1>O3Q1VpB1120i243cw2pB0124Q13Q12Q1:Q1RQ1SfsO1fwO2Q2ZO2Q1>O3Q2Xg00FES2[Q1SQ1OQ1PfxO2S2\O1S2]Q2[Q1Ag00FcS2^g00G?S2_Q1SfuO1O2S2`g00G]S2aQ1SfuO1f0O2O2i251zpB0125g00H9S2bQ19Q13Q11p+01Gp+01FO3S2cO1Q19Q13Q2[Q1Sp+01GO1Q1Sp+01FO1O3S2dO1S2eg00H`S2fQ2cQ2dg00IIS2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q11Q11g00InQ13Q2[Q1Sf1O1Q1Sf0O1O3Q13Q11f1f0O3g00JKf1f0O2O3i261ypB0126i271xpB0127S2hp+01GQ1Sp+01GO1Q1;Q2[Q1Sp+01GO1O2S2ip+01FQ1Sp+01FO1Q1;Q2[Q1Sp+01FO1O2S2jO<O3p+01@O4Q2eQ2bQ1NfPQ1OQ1PfTO2S2kO2Q2aQ1SfPO1Q1SQ2kO1S2lO2S2mQ2gQ11Q2[Q1NQ1SQ2ag00JnS2nfPQ1SfPO1Q1;Q2[Q1SfPO1O2Q2kQ2lQ1;Q2[Q2lO2O<f4O4Q2mQ2bQ1DQ1HfQQ1EQ1FO1O2S2oQ1HQ1Ip+01KfUO2S2pQ1Mp+01KfUO2S2qO2S2rO2Q2^g00KPS2sQ1SfQO1g00KmS2tg00LKS2uO1O2S2vQ2sQ1SQ2pO1S2wQ1SQ2qO1S2xO2S2yO2S2zQ2gQ11Q2[Q1DQ1SQ2^g00M0S2{Q2oQ2vg00MRS2|Q11Q11Q11Q2[Q2[Q2[g00N8S2}Q1SQ1SQ1SQ2sg00NXS2~fQQ1SfQO1Q1;Q2[Q1SfQO1O2S30Q1EQ1FO1Q2tQ2uO1Q1;Q2[Q2tQ2uO1O2S31OBQ2rQ2yQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q2pQ2wQ1;Q2[Q2wO2Q2qQ2xQ1;Q2[Q2xO2OBO<f9O4Q2zQ2bQ1DQ1Ip+01LfVO2S32fRO2Q2^Q1SQ32O1S33Q1SfRO1O2S34Q2gQ11Q2[Q1DQ1SQ2^Q2{Q32Q33Q1;Q2[Q33O2S35fRQ1SfRO1Q1;Q2[Q1SfRO1O2S36O<f>O4Q34Q2bQ13Q11fSQ1HQ1Ip+01MfWO2S37Q1Kp+01Mp+01JfWO3S38O2S39O3Q13Q2[Q1SfSO1Q2sQ1SQ37O1S3:Q1SQ38O1S3;O2S3<O3S3=Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfSQ1SfSO1Q1;Q2[Q1SfSO1O2S3>Q39Q3<Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q37Q3:Q1;Q2[Q3:O2S3?Q38Q3;Q1;Q2[Q3;O2OBO<fCO4Q3=Q2bQ1DfXp+01MO2Q2^Q1SfXO1Q1Sp+01MO1O2S3@Q2gQ11Q2[Q1DQ1SQ2^Q2{fXQ1SfXO1Q1;Q2[Q1SfXO1O2S3Ap+01MQ1Sp+01MO1Q1;Q2[Q1Sp+01MO1O2S3BO<fHO4Q3@Q2bQ1DQ1EQ1FO1fYO2Q2^Q2tQ2uO1Q1SfYO1O2S3CQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31fYQ1SfYO1Q1;Q2[Q1SfYO1O2S3DO<fMO4Q3CQ2bQ1Nf{Q1OQ1Pp+01@O2S3EO2Q2aQ1Sf{O1Q1SQ3EO1S3FO2S3GQ2gQ11Q2[Q1NQ1SQ2aQ2nf{Q1Sf{O1Q1;Q2[Q1Sf{O1O2Q3EQ3FQ1;Q2[Q3FO2O<f_O4Q3GQ2bQ1DQ1Hf|Q1EQ1FO1O2S3HQ1HQ1Ip+01Qp+01AO2S3IQ1Mp+01Qp+01AO2S3JO2S3KO2Q2^Q2sQ1Sf|O1Q2tQ2uO1O2S3LQ2sQ1SQ3IO1S3MQ1SQ3JO1S3NO2S3OO2S3PQ2gQ11Q2[Q1DQ1SQ2^Q2{Q3HQ3LQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~f|Q1Sf|O1Q1;Q2[Q1Sf|O1O2S3QQ1EQ1FO1Q2tQ2uO1Q31OBQ3KQ3OQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q3IQ3MQ1;Q2[Q3MO2Q3JQ3NQ1;Q2[Q3NO2OBO<fdO4Q3PQ2bQ1DQ1Ip+01Rp+01BO2S3Rf}O2Q2^Q1SQ3RO1S3SQ1Sf}O1O2S3TQ2gQ11Q2[Q1DQ1SQ2^Q2{Q3RQ3SQ1;Q2[Q3SO2S3Uf}Q1Sf}O1Q1;Q2[Q1Sf}O1O2S3VO<fiO4Q3TQ2bQ13Q11f~Q1HQ1Ip+01Sp+01CO2S3WQ1Kp+01Sp+01Qp+01CO3S3XO2S3YO3Q13Q2[Q1Sf~O1Q2sQ1SQ3WO1S3ZQ1SQ3XO1S3[O2S3\O3S3]Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hf~Q1Sf~O1Q1;Q2[Q1Sf~O1O2S3^Q3YQ3\Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q3WQ3ZQ1;Q2[Q3ZO2S3_Q3XQ3[Q1;Q2[Q3[O2OBO<fnO4Q3]Q2bQ1Dp+01Dp+01SO2Q2^Q1Sp+01DO1Q1Sp+01SO1O2S3`Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01DQ1Sp+01DO1Q1;Q2[Q1Sp+01DO1O2S3ap+01SQ1Sp+01SO1Q1;Q2[Q1Sp+01SO1O2S3bO<fsO4Q3`Q2bQ1DQ1EQ1FO1p+01EO2Q2^Q2tQ2uO1Q1Sp+01EO1O2S3cQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01EQ1Sp+01EO1Q1;Q2[Q1Sp+01EO1O2S3dO<fxO4Q3cg00O;S3eQ1Ip+01Vp+01FO2S3fO1Q2^Q2_Q1SQ3fO1O2Q3ep+01UO1Q2^Q2_Q1Sp+01UO1O2S3gQ3ep+01UO1Q3gQ3eQ1Kp+01Yp+01Wp+01IO3S3hO1Q2^Q2_Q1SQ3hO1O2Q3eQ1Kp+01Zp+01WfdO3S3iO1Q2^Q2_Q1SQ3iO1S3jO2Q3ep+01GO1Q2^Q2_Q1Sp+01GO1O2Q3eQ1Mp+01\ffO2S3kO1Q2^Q2_Q1SQ3kO1O2Q3eQ1Mp+01]p+01MO2S3lO1Q2^Q2_Q1SQ3lO1S3mO2Q3efdO1Q2^Q2_Q1SfdO1O2Q3ep+01OO1Q2^Q2_Q1Sp+01OO1O2Q3eQ1OQ1PfjO2S3nO1Q2^Q2_Q1SQ3nO1O2Q3ep+01`O1Q2^Q2_Q1Sp+01`O1O2S3oQ3eQ1OQ1Pp+01RO2S3pO1S3qQ2^Q2_Q1SQ3pO1S3rO2S3sQ3efmO1Q2^Q2_Q1SfmO1O2Q3eQ1Ip+01dfnO2S3tO1Q2^Q2_Q1SQ3tO1S3uO2Q2[Q2[g00O`S3vg00P@S3wO1Q10Q3wO1g00PlS3xQ2[g00QJS3yQ2[f2O2S3zf1g00QhS3{Q2[O1O4S3|g00RFS3}Q2[O1g00RdS3~g00SHS40Q2[O1g00T3S41g00TRS42Q42g00U2S43g00URS44Q40Q2[O1Q41Q42Q42Q43g00V6S45Q2[g00VaS46Q2[Q2_O2S47g00WDS48g00WkS49Q2[Q2uO2S4:O4g00XNS4;O7S4<g00XnS4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:g00YPS4>Q49Q2[g00Z7S4?Q2uO1O2S4@O4Q4;O7S4AQ4=Q42O1g00Z\S4BQ40Q2[O1Q41Q42Q42Q43Q4<Q4AO7O8O8g00[@Q40Q2[O1Q43O2S4Cg00[bf0f2Q1;Q12Q1>O2Q13Q12g00\Tf0f2O2Q1>O3dg00]@Q2[Q2_f1O3O4S4Di284__ffpB2128i298__varmappB2129i2:5__witpB212:i2;4__x1pB012;i2<4__x2pB012<S4EQ2[Q2[Q2^Q2_f0O2S4FQ2af1f2O2S4GQ1AQ2^Q2_f2O2Q2af2f3O2S4HO2pB1000pB1000pB112;pB112<S4If0Q1SQ1OQ1Pp+01VO2S4JO1S4KQ1Sp+01RO1f:fEO4i2=7__arithpB212=i2>6cstr13pB212>i2?6cstr12pB212?i2@6cstr11pB212@i2A6cstr10pB212Ai2B5cstr9pB212Bi2C5cstr8pB212Ci2D5cstr7pB212Di2E5cstr6pB212Ei2F5cstr5pB212Fi2G5cstr4pB212Gi2H5cstr3pB212Hi2I5cstr2pB212Ii2J5cstr1pB212Ji2K5cstr0pB212Ki2L4cstrpB212Li2M3Ha0pB212Mi2N3Hm0pB212Ni2O5Hv1e0pB212Oi2P6Hv1lo0pB212Pi2Q6Hv1hi0pB212Qi2R5Hv1b0pB212RpB212MpB212Ni2S5Hv2e0pB212Si2T6Hv2lo0pB212Ti2U6Hv2hi0pB212Ui2V5Hv2b0pB212Vi2W4Hne0pB212Wg00]_S4LQ2tQ4?Q2uO1O1S4MQ1SfxO1O2S4Ng00^<S4OfxO1O6Q1AQ2^Q2_Q1SftO1O2Q2aQ1SftO1Q4NO2O2Q2XQ2[Q2lQ2[Q1AQ2^Q2_Q1SfQO1O2Q2aQ1SfQO1f0O2O2pB0125Q2bQ19Q13Q11p+01Hp+01GO3S4PO1Q19Q13Q2[Q1Sp+01HO1Q1Sp+01GO1O3S4QO1S4RQ2fQ4PQ4QQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01HQ1Sp+01HO1Q1;Q2[Q1Sp+01HO1O2S4Sp+01GQ1Sp+01GO1Q2iO<O3p+01AO4Q4RQ2bQ1NfQQ1OQ1PfUO2S4TO2Q2aQ1SfQO1Q1SQ4TO1S4UO2S4VQ2gQ11Q2[Q1NQ1SQ2aQ2nfQQ1SfQO1Q30Q4TQ4UQ1;Q2[Q4UO2O<f5O4Q4VQ2bQ1DQ1HfRQ1EQ1FO1O2S4WQ1HQ32Q1Mp+01LfVO2S4XO2S4YO2Q2^Q2sQ1SfRO1Q2tQ2uO1O2S4ZQ2sQ33Q1SQ4XO1S4[O2S4\O2S4]Q2gQ11Q2[Q1DQ1SQ2^Q2{Q4WQ4ZQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fRQ1SfRO1Q36Q1EQ1FO1Q2tQ2uO1Q31OBQ4YQ4\Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q32Q33Q35Q4XQ4[Q1;Q2[Q4[O2OBO<f:O4Q4]Q2bQ1DQ37fSO2Q2^Q3:Q1SfSO1O2S4^Q2gQ11Q2[Q1DQ1SQ2^Q2{Q37Q3:Q3?fSQ1SfSO1Q3>O<f?O4Q4^Q2bQ13Q11fTQ1HQ1Ip+01NfXO2S4_Q1Kp+01Np+01KfXO3S4`O2S4aO3Q13Q2[Q1SfTO1Q2sQ1SQ4_O1S4bQ1SQ4`O1S4cO2S4dO3S4eQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfTQ1SfTO1Q1;Q2[Q1SfTO1O2Q4aQ4dQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q4_Q4bQ1;Q2[Q4bO2Q4`Q4cQ1;Q2[Q4cO2OBO<fDO4Q4eQ2bQ1DfYp+01NO2Q2^Q1SfYO1Q1Sp+01NO1O2S4fQ2gQ11Q2[Q1DQ1SQ2^Q2{fYQ1SfYO1Q3Dp+01NQ1Sp+01NO1Q1;Q2[Q1Sp+01NO1O2S4gO<fIO4Q4fQ2bQ1DQ1EQ1FO1fZO2Q2^Q2tQ2uO1Q1SfZO1O2S4hQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31fZQ1SfZO1Q1;Q2[Q1SfZO1O2S4iO<fNO4Q4hQ2bQ1Nf|Q1OQ1Pp+01AO2S4jO2Q2aQ1Sf|O1Q1SQ4jO1S4kO2S4lQ2gQ11Q2[Q1NQ1SQ2aQ2nf|Q1Sf|O1Q3QQ4jQ4kQ1;Q2[Q4kO2O<f`O4Q4lQ2bQ1DQ1Hf}Q1EQ1FO1O2S4mQ1HQ3RQ1Mp+01Rp+01BO2S4nO2S4oO2Q2^Q2sQ1Sf}O1Q2tQ2uO1O2S4pQ2sQ3SQ1SQ4nO1S4qO2S4rO2S4sQ2gQ11Q2[Q1DQ1SQ2^Q2{Q4mQ4pQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~f}Q1Sf}O1Q3VQ1EQ1FO1Q2tQ2uO1Q31OBQ4oQ4rQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q3RQ3SQ3UQ4nQ4qQ1;Q2[Q4qO2OBO<feO4Q4sQ2bQ1DQ3Wf~O2Q2^Q3ZQ1Sf~O1O2S4tQ2gQ11Q2[Q1DQ1SQ2^Q2{Q3WQ3ZQ3_f~Q1Sf~O1Q3^O<fjO4Q4tQ2bQ13Q11p+01@Q1HQ1Ip+01Tp+01DO2S4uQ1Kp+01Tp+01Rp+01DO3S4vO2S4wO3Q13Q2[Q1Sp+01@O1Q2sQ1SQ4uO1S4xQ1SQ4vO1S4yO2S4zO3S4{Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01@Q1Sp+01@O1Q1;Q2[Q1Sp+01@O1O2S4|Q4wQ4zQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q4uQ4xQ1;Q2[Q4xO2Q4vQ4yQ1;Q2[Q4yO2OBO<foO4Q4{Q2bQ1Dp+01Ep+01TO2Q2^Q1Sp+01EO1Q1Sp+01TO1O2S4}Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01EQ1Sp+01EO1Q3dp+01TQ1Sp+01TO1Q1;Q2[Q1Sp+01TO1O2S4~O<ftO4Q4}Q2bQ1DQ1EQ1FO1p+01FO2Q2^Q2tQ2uO1Q1Sp+01FO1O2S50Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01FQ1Sp+01FO1Q2jO<fyO4Q50Q3eQ1Ip+01Wp+01GO2S51O1Q2^Q2_Q1SQ51O1O2Q3ep+01VO1Q2^Q2_Q1Sp+01VO1O2S52Q3ep+01VO1Q52Q3eQ1OQ1PfdO2S53O1Q2^Q2_Q1SQ53O1S54O2Q3eQ1OQ1Pp+01KO2S55O1Q2^Q2_Q1SQ55O1O2Q3eQ1Kp+01\p+01Zp+01LO3S56O1Q2^Q2_Q1SQ56O1S57O2Q3eQ1Kp+01]p+01ZfgO3S58O1Q2^Q2_Q1SQ58O1S59O2Q3ep+01JO1Q2^Q2_Q1Sp+01JO1O2S5:Q3eQ1Mp+01_fiO2S5;O1Q2^Q2_Q1SQ5;O1O2Q3eQ1Mp+01`p+01PO2S5<O1Q2^Q2_Q1SQ5<O1O2Q3efgO1Q2^Q2_Q1SfgO1O2Q3ep+01RO1Q2^Q2_Q1Sp+01RO1O2Q3ep+01bO1Q2^Q2_Q1Sp+01bO1O2S5=Q3efnO1Q2^Q2_Q1SfnO1O2S5>Q3eQ1Ip+01efoO2S5?O1Q2^Q2_Q1SQ5?O1S5@O2g00_\S5AQ4MQ1Sp+01VO1O2Q2aQ2_Q4MO2S5BQ2^Q2_Q1Sp+01WO1O2Q2aQ2_Q4LQ4MQ1Sp+01XO1O2O2pB1000pB1000Q2^Q2_Q4MO2S5Cg00`DS5Dg00``S5EQ4MQ1Sp+01YO1f1O3pB0000i2X2HapB012XQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01YO1O2O2pB1000pB112XQ4EQ4If0Q1SQ1OQ1PfsO2S5FO1S5GQ1SfoO1f7fMO4pB212=i2Y7__sat14pB212Yi2Z7__sat15pB212ZpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WQ4LQ4MQ1SfTO1O2S5HQ4OfTO1O6Q1AQ2^Q2_Q1SfPO1O2Q2aQ1SfPO1Q5HO2O2g00aDQ1RQ1SfvO1fzO2S5IQ1RQ1SfQO1fUO2S5Jf2O3Q1Dg00biS5KQ12Q5IO2Q5KQ12Q5JO2O2g00cIS5LQ11Q5KQ12Q1RQ1SfwO1f{O2O2Q11Q1Df0Q5KQ12Q1RQ1SfSO1fWO2O2S5MO2i2[1npB012[f0f{g00ceS5NQ1SfwO1f{O2O6Q1Df{Q5KQ12Q1RQ1SfRO1fVO2O2O2Q5LQ11Q5MQ11Q1Df}f0O2pB012[f0fWQ5NQ1SfSO1fWO2O6Q1Df|fWO2f0i2\2HLpB212\pB212\pB212\Q1DfzfUO2g00eJf{fVO2g00emS5OQ13Q11f{fVO3S5PQ19Q5PO1O2Q5OQ13Q11f|fWO3S5QQ19Q5QO1Q1Vf0Q13Q11f}fXO3S5RQ5LQ11f~Q11Q13Q14Q11O1Q1BQ11p+01Pp+01MO3Q17Q11f0O2O3Q1GQ1Df2p+01QO2Q13Q11fYQ1HQ1Ip+01Sf3O2Q1Kp+01Sp+01Pf3O3O2O3Q1DQ1Ip+01Tf4O2fZO2Q1DQ1Hf[Q1EQ1FO1O2Q1HQ1Ip+01Uf5O2Q1Mp+01Uf5O2O2O2Q1Nf\Q1OQ1Pf6O2O2Q13Q12Q1:Q1RQ1Sp+01CO1p+01GO2Q1RQ1Sf]O1f7O2O2Q1>O3Q1AQ2^Q2_Q1Sf^O1O2Q2aQ1Sf^O1Q4LQ4MQ1Sf8O1O2O2O2Q1Dp+01If9O2Q1Vi2]3HlepB112]i2^3HZ2pB112^pB1120i2_4Hv2bpB112_i2`5Hv2hipB112`i2a5Hv2lopB112ai2b4Hv2epB112bi2c3Hm2pB112ci2d3Ha2pB112di2e3Hn2pB112ei2f2l2pB012fQ13Q14Q11O1Q1BQ11p+01Op+01LO3Q17Q11f~O2O3Q1DQ1EQ1FO1p+01@O2Q1Dp+01Ap+01PO2Q13Q11fXQ1HQ3RQ1Kp+01Rp+01Op+01BO3O2O3Q1DQ3WfYO2Q1DQ1HfZQ1EQ1FO1O2Q1HQ4uQ1Mp+01Tp+01DO2O2O2Q1Nf[Q1OQ1Pp+01EO2O2Q13Q12Q1:Q1RQ1Sp+01BO1p+01FO2Q1RQ1Sf\O1p+01FO2O2Q1>O3Q1AQ2^Q2_Q1Sf]O1O2Q2aQ1Sf]O1Q4LQ4MQ1Sp+01GO1O2S5SO2O2Q1Dp+01Hp+01HO2p+01PQ10Q12O1Q10Q12O1Q1AQ13Q12Q1:f1f0O2Q1>O3Q1@Q10Q12O1Q10Q12O1Q13Q10Q12O1f2g00fMS5TQ12f3f0O3O3i2g1rpB012gO2pB1000S5UQ1@Q10Q12O1Q10Q12O1Q13Q10Q12O1f1Q5TQ12f2f0O3O3pB012gO2Q13Q12Q1:f2f1O2Q1>O3S5VpB1000Q5VQ1@Q10Q12O1Q10Q12O1Q13Q10Q12O1f3Q5TQ12f4f0O3O3pB012gO2pB1000g00fjf1f0O2f1n2001000000120000000i2h1qpB012hi2i1ppB012iQ10Q12O1Q10Q12O1Q5UpB112hpB112if0Q1RQ1Sp+01FO1p+01JO2Q1RQ1Sf`O1p+01JO2f3O3Q1@Q10Q12O1Q10Q12O1Q13Q10Q12O1Q1RQ1SfaO1p+01KO2Q5TQ12Q1RQ1Sp+01GO1p+01KO2f0O3O3pB012gO2Q1@Q10Q12O1Q10Q12O1Q13Q10Q12O1Q1RQ1SfbO1p+01LO2S5WQ5TQ12Q1RQ1Sp+01HO1p+01LO2S5Xf0O3O3pB012gQ13Q10Q12O1Q5XQ5WO3f0Q10Q12O1Q13Q10Q12O1Q1RQ1SfdO1p+01NO2Q5TQ12Q1RQ1Sp+01JO1p+01NO2f0O3O3Q5LQ10Q12O1Q1RQ1SfeO1p+01OO2S5YQ10Q12O1Q13Q11Q5KQ12Q1RQ1SffO1p+01PO2S5ZO2S5[Q5KQ12f0O2O3i2j1lpB012jQ1;Q11Q5KQ12Q5YO2S5\O2Q5TQ12Q1RQ1Sp+01KO1p+01OO2f1O3S5]f0O6Q13Q11Q5\Q5KQ12Q5]O2O3Q5LQ11Q5KQ12Q5TQ12Q1RQ1Sp+01LO1p+01PO2S5^f2O3O2Q11Q13Q11Q5KQ12Q1RQ1SfgO1p+01QO2S5_O2S5`f0O3pB012[f0Q1HQ5KQ12Q5^O2Q5KQ12f2O2S5aO2S5bg00hQQ12Q5^f2O3O6Q13Q11Q5[Q5bO3Q5LQ11Q5`Q11Q13Q11f0Q1HQ5KQ12Q1RQ1Sp+01NO1p+01RO2S5cO2S5dQ5KQ12f4O2S5eO2O3pB012[f0p+01QQ5NQ1SfgO1p+01QO2O6Q13Q11p+01QQ1HQ5KQ12Q1RQ1Sp+01MO1p+01QO2S5fO2Q5KQ12f3O2O2O3Q5LQ11Q5dQ11Q13Q11p+01SQ1Hf0Q5KQ12f5O2O2O3pB012[f0p+01RQ5NQ1Sp+01NO1p+01RO2O6Q13Q11p+01RQ1Hp+01RQ5eO2O3Q10Q12Q13Q10Q12O1Q1RQ1SfjO1p+01TO2Q5TQ12Q1RQ1Sp+01PO1p+01TO2f0O3O3Q13Q11p+01UQ1Hp+01UQ5KQ12f1O2O2O3Q13Q10Q12O1f2Q3vQ12O1O3pB112\i2k2HrpB112kf5Q13Q10Q12O1Q1RQ1SfiO1p+01SO2Q5TQ12Q1RQ1Sp+01OO1p+01SO2Q3vQ12O1O3O3Q13Q11p+01TQ1Hp+01TQ5KQ12Q3vQ12O1O2O2O3Q1;Q10Q12O1Q3vQ12O1O2pB012\pB012kQ12Q10Q12O1Q13Q10Q12O1Q1RQ1SfmO1p+01WO2Q5TQ12Q1RQ1Sp+01SO1p+01WO2g00i0S5gQ12f1f0O3O3O3Q13Q11p+01XQ1Hp+01XQ5KQ12Q5gQ12f2f1O3O2O2O3Q2bQ13Q11p+01YQ1Hp+01YQ1EQ5aO1S5hO2S5iO3Q13Q2[Q1Sp+01YO1Q2sQ1Sp+01YO1Q2sQ1SQ5aO1S5jQ2tQ2uO1O2O2O3S5kQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01YQ1Sp+01YO1Q1;Q2[Q1Sp+01YO1O2S5lQ5iQ2sQ1Sp+01YO1Q2[Q2sf0Q2tQ2uO1O2S5mpB0127S5nQ5jO1S5oO2Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01YQ1Sp+01YO1Q5lQ5hQ5og00iPS5pQ11Q11Q2[Q2[Q1EQ1SQ1SQ5ng00j5S5qQ5aQ5jQ1;Q2[Q5jO2O<OBO<f0O4Q5kQ2bQ1Dp+01Zp+01ZO2Q2^Q1Sp+01ZO1Q1Sp+01ZO1O2S5rQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01ZQ1Sp+01ZO1Q1;Q2[Q1Sp+01ZO1O2S5sp+01ZQ1Sp+01ZO1Q5sO<fAO4Q5rQ2bQ19Q13Q11p+01ip+01hO3S5tO1Q19Q13Q2[Q1Sp+01iO1Q1Sp+01hO1O3S5uO1S5vQ2fQ5tQ5uQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01iQ1Sp+01iO1Q1;Q2[Q1Sp+01iO1O2S5wp+01hQ1Sp+01hO1Q1;Q2[Q1Sp+01hO1O2S5xO<O3p+01bO4Q5vQ2bQ1DQ1EQ1FO1p+01\O2Q2^Q2tQ2uO1Q1Sp+01\O1O2S5yQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01\Q1Sp+01\O1Q1;Q2[Q1Sp+01\O1O2S5zO<fKO4Q5yQ2bQ1Dp+01]p+01lO2S5{Q2^Q1Sp+01]O1Q1Sp+01lO1O2S5|Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01]Q1Sp+01]O1Q1;Q2[Q1Sp+01]O1O2S5}p+01lQ1Sp+01lO1Q1;Q2[Q1Sp+01lO1O2O<S5~fKO4Q5|Q2bQ13Q11ftQ1HQ1Ip+01np+01^O2S60Q1Kp+01np+01kp+01^O3S61O2S62O3Q13Q2[Q1SftO1Q2sQ1SQ60O1S63Q1SQ61O1S64O2S65O3S66Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hftQ1SftO1Q1;Q2[Q1SftO1O2S67Q62Q65Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q60Q63Q1;Q2[Q63O2S68Q61Q64Q1;Q2[Q64O2OBO<fKO4Q66Q2bQ1DQ1Ip+01op+01_O2S69fuO2Q2^Q1SQ69O1S6:Q1SfuO1O2S6;Q2gQ11Q2[Q1DQ1SQ2^Q2{Q69Q6:Q1;Q2[Q6:O2S6<fuQ1SfuO1Q1;Q2[Q1SfuO1O2S6=O<fKO4Q6;Q2bQ1DQ1HfvQ1EQ1FO1O2S6>Q1HQ1Ip+020p+01`O2S6?Q1Mp+020p+01`O2S6@O2S6AO2Q2^Q2sQ1SfvO1Q2tQ2uO1O2S6BQ2sQ1SQ6?O1S6CQ1SQ6@O1S6DO2S6EO2S6FQ2gQ11Q2[Q1DQ1SQ2^Q2{Q6>Q6BQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fvQ1SfvO1Q1;Q2[Q1SfvO1O2Q1EQ1FO1Q2tQ2uO1Q31OBQ6AQ6EQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q6?Q6CQ1;Q2[Q6CO2Q6@Q6DQ1;Q2[Q6DO2OBO<fKO4Q6FQ2bQ1NfwQ1OQ1Pp+01aO2S6GO2Q2aQ1SfwO1Q1SQ6GO1S6HO2S6IQ2gQ11Q2[Q1NQ1SQ2aQ2nfwQ1SfwO1Q1;Q2[Q1SfwO1O2Q6GQ6HQ1;Q2[Q6HO2O<fKO4Q6IQ2bQ1Np+01^Q1OQ1Pp+01bO2S6JO2Q2aQ1Sp+01^O1Q1SQ6JO1S6KO2S6LQ2gQ11Q2[Q1NQ1SQ2aQ2np+01^Q1Sp+01^O1Q1;Q2[Q1Sp+01^O1O2S6MQ6JQ6KQ1;Q2[Q6KO2O<p+01BO4Q6LQ2bQ1DQ1Hp+01_Q1EQ1FO1O2S6NQ1HQ1Ip+023p+01cO2S6OQ1Mp+023p+01cO2S6PO2S6QO2Q2^Q2sQ1Sp+01_O1Q2tQ2uO1O2S6RQ2sQ1SQ6OO1S6SQ1SQ6PO1S6TO2S6UO2S6VQ2gQ11Q2[Q1DQ1SQ2^Q2{Q6NQ6RQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01_Q1Sp+01_O1Q1;Q2[Q1Sp+01_O1O2S6WQ1EQ1FO1Q2tQ2uO1Q31OBQ6QQ6UQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q6OQ6SQ1;Q2[Q6SO2Q6PQ6TQ1;Q2[Q6TO2OBO<p+01GO4Q6VQ2bQ1DQ1Ip+024p+01dO2S6Xp+01`O2Q2^Q1SQ6XO1S6YQ1Sp+01`O1O2S6ZQ2gQ11Q2[Q1DQ1SQ2^Q2{Q6XQ6YQ1;Q2[Q6YO2p+01`Q1Sp+01`O1Q1;Q2[Q1Sp+01`O1O2S6[O<p+01LO4Q6ZQ2bQ13Q11p+01aQ1HQ1Ip+025p+01eO2S6\Q1Kp+025p+023p+01eO3S6]O2S6^O3Q13Q2[Q1Sp+01aO1Q2sQ1SQ6\O1S6_Q1SQ6]O1S6`O2S6aO3S6bQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01aQ1Sp+01aO1Q1;Q2[Q1Sp+01aO1O2S6cQ6^Q6aQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q6\Q6_Q1;Q2[Q6_O2Q6]Q6`Q1;Q2[Q6`O2OBO<p+01QO4Q6bQ2bQ1Dp+01fp+025O2Q2^Q1Sp+01fO1Q1Sp+025O1O2S6dQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01fQ1Sp+01fO1Q1;Q2[Q1Sp+01fO1O2S6ep+025Q1Sp+025O1Q1;Q2[Q1Sp+025O1O2O<p+01VO4Q6dQ2bQ1DQ1EQ1FO1p+01gO2Q2^Q2tQ2uO1Q1Sp+01gO1O2S6fQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01gQ1Sp+01gO1Q1;Q2[Q1Sp+01gO1O2S6gO<p+01[O4Q6fQ3eQ1Ip+028p+01hO2S6hO1Q2^Q2_Q1SQ6hO1O2Q3ep+027O1Q2^Q2_Q1Sp+027O1O2S6iQ3ep+027O1Q6iQ3eQ1OQ1Pp+01kO2S6jO1Q2^Q2_Q1SQ6jO1O2Q3eQ5KQ12fEO2S6kO1Q2^Q2_Q1SQ6kO1O2Q3eQ1Kp+02=p+02;p+01mO3S6lO1Q2^Q2_Q1SQ6lO1O2Q3ep+01jO1Q2^Q2_Q1Sp+01jO1O2S6mQ3eQ1Kp+02?p+02<p+01oO3S6nO1Q2^Q2_Q1SQ6nO1O2Q3eQ1Mp+02@p+020O2S6oO1Q2^Q2_Q1SQ6oO1O2Q3ep+01HO1Q2^Q2_Q1Sp+01HO1O2S6pQ3ep+022O1Q2^Q2_Q1Sp+022O1O2S6qQ3ep+02BO1Q2^Q2_Q1Sp+02BO1O2Q5AQ4MQ1Sp+024O1O2Q5BQ2^Q2_Q1Sp+025O1O2Q2aQ2_Q4LQ4MQ1Sp+026O1O2S6rO2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+027O1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+027O1O2O2pB1000pB112Xp-0Q2[Q2[Q5gQ3wg00jYS6sg00kES6tQ2[g00knS6uQ2[Q1PO2S6vg00lWS6wQ2[g00m@S6xQ2[g00maS6yQ2uO1O2S6zQ6uQ2[Q1FO2S6{O3O3g00n?S6|O2Q3vQ3wO1O3Q10Q3wO1Q3xQ2[Q3xQ2[Q3yQ2[f1O2S6}f2Q3{Q2[O1O4f2Q3xQ2[Q3zf2Q3{Q2[O1O4O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q48Q49Q2[g00nkS6~Q4?Q2uO1O1S70O2S71O4Q4;O7S72Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q46Q2[Q2tQ2uO1O2S73Q48Q49Q2[Q4?Q4?Q2uO1O1S74O2S75O4Q4;O7S76Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q75g00oPS77g0107S78Q2[Q75Q78Q2[Q71Q73O3O3O4Q4;O7Q4=Q42O1g010ZS79Q40Q2[O1Q41Q42Q42Q43f4O6S7:O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<i2l4__p1pB012lp-0Q2[Q2[Q2^Q2_f1O2S7;Q2^Q2tQ2uO1f1O2Q13Q2[f2Q2sf2Q2sf3Q2tQ2uO1O2O2O3f5pB1000pB1000pB1000pB112;pB112<pB112lf0Q13Q10Q12O1Q5gQ12fQfPO3Q3vQ12O1O3Q1SQ5KQ12fPO2O1Q1Sp+027O1f:fJfMO6pB212=i2m7__sat11pB212mi2n7__sat12pB212npB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212VpB212UpB212TpB212SpB212NpB212MpB212Wi2o4Hle0pB212oi2p3HL0pB212ppB012\pB012kpB012gpB0127f1f0O2i2q1bn10112j0002002112q12jf4f0O2pB212\pB212\pB212\pB212\Q13Q10Q12O1f1Q3vQ12O1O3Q2XQ10Q12O1Q3vQ12O1Q10Q12O1Q13Q10Q12O1Q5_Q5TQ12Q5ff0O3O3Q13Q10Q12O1Q5cQ1RQ1SfhO1p+01RO2S7<O3pB112kpB012gQ13Q10Q12O1Q5ZQ5TQ12Q5^Q3vQ12O1O3O3Q5LQ10Q12O1Q5TQ12Q5fQ3vQ12O1O3Q10Q12O1Q13Q10Q12O1Q7<f0O3pB012jf0Q5fg011>Q12Q5fO2O6Q13Q10Q12O1Q5_Q5fO3g011\Q10Q12O1Q7<Q5cf0O4pB212kpB012kf2f0f1O7i2r3HlrpB212rpB012kpB012gf1f0O2n2001000000121127000pB2120i2s1HpB212sQ13Q10Q12O1Q1RQ1Sp+01EO1p+01IO2Q1RQ1Sf_O1p+01IO2O3g0128S7=p+01JQ1Sp+01FO1Q1Sf`O1f@f2f0O6Q13Q2[Q1Sp+01FO1Q1Sf`O1O3g013ZS7>Q13Q11p+01GfaO3S7?Q13Q2[Q1Sp+01GO1Q1SfaO1O3S7@Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01GQ1Sp+01GO1Q2ifaQ1SfaO1Q1;Q2[Q1SfaO1O2S7AO<S7BQ2bQ1Dp+01Kp+01KO2Q2^Q1Sp+01KO1Q1Sp+01KO1O2S7CQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01KQ1Sp+01KO1Q1;Q2[Q1Sp+01KO1O2S7Dp+01KQ1Sp+01KO1Q7DO<f2O4Q7CQ2bQ19Q13Q11p+01Zp+01YO3S7EO1Q19Q13Q2[Q1Sp+01ZO1Q1Sp+01YO1O3S7FO1S7GQ2fQ7EQ7FQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01ZQ1Sp+01ZO1Q5sp+01YQ1Sp+01YO1Q5lO<O3p+01SO4Q7GQ2bQ1DQ1EQ1FO1p+01MO2S7HQ2^Q2tQ2uO1Q1Sp+01MO1O2S7IQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01MQ1Sp+01MO1Q3BO<S7Jf<O4Q7IQ2bQ1Dp+01Np+01]O2Q2^Q1Sp+01NO1Q1Sp+01]O1O2S7KQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01NQ1Sp+01NO1Q4gp+01]Q1Sp+01]O1Q5}O<f<O4Q7KQ2bQ13Q11feQ1HQ1Ip+01_p+01OO2S7LQ1Kp+01_p+01\p+01OO3S7MO2S7NO3Q13Q2[Q1SfeO1Q2sQ1SQ7LO1S7OQ1SQ7MO1S7PO2S7QO3S7RQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfeQ1SfeO1Q1;Q2[Q1SfeO1O2S7SQ7NQ7QQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7LQ7OQ1;Q2[Q7OO2S7TQ7MQ7PQ1;Q2[Q7PO2OBO<f<O4Q7RQ2bQ1DQ1Ip+01`p+01PO2S7UffO2Q2^Q1SQ7UO1S7VQ1SffO1O2S7WQ2gQ11Q2[Q1DQ1SQ2^Q2{Q7UQ7VQ1;Q2[Q7VO2S7XffQ1SffO1Q1;Q2[Q1SffO1O2S7YO<f<O4Q7WQ2bQ1DQ1HfgQ1EQ1FO1O2S7ZQ1HQ1Ip+01ap+01QO2S7[Q1Mp+01ap+01QO2S7\O2S7]O2Q2^Q2sQ1SfgO1Q2tQ2uO1O2S7^Q2sQ1SQ7[O1S7_Q1SQ7\O1S7`O2S7aO2S7bQ2gQ11Q2[Q1DQ1SQ2^Q2{Q7ZQ7^Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fgQ1SfgO1Q1;Q2[Q1SfgO1O2S7cQ1EQ1FO1Q2tQ2uO1Q31OBQ7]Q7aQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7[Q7_Q1;Q2[Q7_O2S7dQ7\Q7`Q1;Q2[Q7`O2OBS7eO<f<O4Q7bQ2bQ1NfhQ3pO2Q2aQ1SfhO1Q3rO2S7fQ2gQ11Q2[Q1NQ1SQ2aQ2nfhQ1SfhO1Q1;Q2[Q1SfhO1O2S7gQ3pQ3rQ1;Q2[Q3rO2O<f<O4Q7fQ2bQ1Np+01OQ1OQ1Pp+01SO2S7hO2Q2aQ1Sp+01OO1Q1SQ7hO1S7iO2S7jQ2gQ11Q2[Q1NQ1SQ2aQ2np+01OQ1Sp+01OO1Q1;Q2[Q1Sp+01OO1O2S7kQ7hQ7iQ1;Q2[Q7iO2O<frO4Q7jQ2bQ1DQ1Hp+01PQ1EQ1FO1O2S7lQ1HQ1Ip+01dp+01TO2S7mQ1Mp+01dp+01TO2S7nO2S7oO2Q2^Q2sQ1Sp+01PO1Q2tQ2uO1O2S7pQ2sQ1SQ7mO1S7qQ1SQ7nO1S7rO2S7sO2S7tQ2gQ11Q2[Q1DQ1SQ2^Q2{Q7lQ7pQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01PQ1Sp+01PO1Q1;Q2[Q1Sp+01PO1O2S7uQ1EQ1FO1Q2tQ2uO1Q31OBQ7oQ7sQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7mQ7qQ1;Q2[Q7qO2Q7nQ7rQ1;Q2[Q7rO2OBO<fwO4Q7tQ2bQ1DQ1Ip+01ep+01UO2S7vp+01QO2Q2^Q1SQ7vO1S7wQ1Sp+01QO1O2S7xQ2gQ11Q2[Q1DQ1SQ2^Q2{Q7vQ7wQ1;Q2[Q7wO2p+01QQ1Sp+01QO1Q1;Q2[Q1Sp+01QO1O2S7yO<f|O4Q7xQ2bQ13Q11p+01RQ1HQ1Ip+01fp+01VO2S7zQ1Kp+01fp+01dp+01VO3S7{O2S7|O3Q13Q2[Q1Sp+01RO1Q2sQ1SQ7zO1S7}Q1SQ7{O1S7~O2S80O3S81Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01RQ1Sp+01RO1Q1;Q2[Q1Sp+01RO1O2S82Q7|Q80Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7zQ7}Q1;Q2[Q7}O2S83Q7{Q7~Q1;Q2[Q7~O2OBO<p+01BO4Q81Q2bQ1Dp+01Wp+01fO2Q2^Q1Sp+01WO1Q1Sp+01fO1O2S84Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01WQ1Sp+01WO1Q1;Q2[Q1Sp+01WO1O2S85p+01fQ1Sp+01fO1Q6eO<p+01GO4Q84Q2bQ1DQ1EQ1FO1p+01XO2Q2^Q2tQ2uO1Q1Sp+01XO1O2S86Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01XQ1Sp+01XO1Q1;Q2[Q1Sp+01XO1O2S87O<p+01LO4Q86Q3eQ1Ip+01ip+01YO2S88O1Q2^Q2_Q1SQ88O1S89O2Q3ep+01hO1Q2^Q2_Q1Sp+01hO1O2S8:Q3ep+01hO1Q8:Q3eQ1OQ1Pp+01\O2S8;O1Q2^Q2_Q1SQ8;O1S8<O2Q3eQ1Kp+01mp+01kp+01]O3S8=O1Q2^Q2_Q1SQ8=O1S8>O2Q3ep+01ZO1Q2^Q2_Q1Sp+01ZO1O2Q3eQ1Kp+01op+01lp+01_O3S8?O1Q2^Q2_Q1SQ8?O1O2Q3eQ6@O1Q2^Q2_Q6DO2Q3efwO1Q2^Q2_Q1SfwO1O2Q3ep+01bO1Q5=Q3ep+022O1Q6qQ5AQ4MQ1Sp+01dO1O2Q5BQ2^Q2_Q1Sp+01eO1O2S8@Q2aQ2_Q4LQ4MQ1Sp+01fO1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+01gO1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01gO1O2S8AO2pB1000pB112XQ2[Q2[Q2[Q5gQ3wQ6sQ6tQ2[Q6wQ2[Q6zQ6uQ2[Q1EQ1FO1O2S8BO3Q6{O3S8CQ6|O2Q3vQ3wO1O3Q10Q3wO1Q3xQ2[Q3xQ2[Q3yQ2[f3O2S8Df2Q3{Q2[O1O4f1Q3{Q2[O1O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q76Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77Q4@O4Q4;O7S8EQ4=Q42O1Q8EO8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<i2t4__x3pB012tQ2[Q2[Q2[Q2^Q2tQ2uO1f2O2S8FQ13Q2[f1f2O3S8GQ13Q2[f2f3O3pB1000pB1000pB112;pB112<pB112tf0Q1Sp+01gO1Q1Sf}O1Q1Sp+01cO1fIfLO5pB212=i2u7__sat10pB212upB212mpB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212VpB212UpB212TpB212SpB212NpB212MpB212WpB212oO4Q7?g014Ep+01\p+01Zp+01Yp+01Lp+01Df<Q7>Q13Q11Q56Q1Kp+01\p+01Yp+01LO3S8HO3Q13Q2[Q57Q1SQ8HO1S8IO3Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hQ56Q57Q1;Q2[Q57O2Q8HQ8IQ1;Q2[Q8IO2O<Q2bQ13Q11p+01HfbO3Q13Q2[Q1Sp+01HO1Q1SfbO1O3S8JQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01HQ1Sp+01HO1Q4SfbQ1SfbO1Q1;Q2[Q1SfbO1O2S8KO<f0O4Q8JQ2bQ1Dp+01Mp+01MO2Q2^Q1Sp+01MO1Q1Sp+01MO1O2S8LQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01MQ1Sp+01MO1Q3Bp+01MQ1Sp+01MO1Q3BO<f4O4Q8LQ2bQ19Q13Q11p+01\p+01[O3S8MO1Q19Q13Q2[Q1Sp+01\O1Q1Sp+01[O1O3S8NO1S8OQ2fQ8MQ8NQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01\Q1Sp+01\O1Q5zp+01[Q1Sp+01[O1Q1;Q2[Q1Sp+01[O1O2S8PO<O3p+01UO4S8QQ8OQ2bQ1DQ1EQ1FO1p+01OO2Q2^Q2tQ2uO1Q1Sp+01OO1O2S8RQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01OQ1Sp+01OO1Q7kO<f>O4Q8RQ2bQ1Dp+01Pp+01_O2S8SQ2^Q1Sp+01PO1Q1Sp+01_O1O2S8TQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01PQ1Sp+01PO1Q7up+01_Q1Sp+01_O1Q6WO<S8Uf>O4Q8TQ2bQ13Q11fgQ1HQ7[Q1Kp+01ap+01^p+01QO3S8VO2S8WO3Q13Q2[Q1SfgO1Q2sQ7_Q1SQ8VO1S8XO2S8YO3S8ZQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfgQ1SfgO1Q7cQ8WQ8YQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7[Q7_Q7dQ8VQ8XQ1;Q2[Q8XO2OBO<f>O4Q8ZQ2bQ1DQ1Ip+01bp+01RO2S8[fhO2Q2^Q1SQ8[O1S8\Q1SfhO1O2S8]Q2gQ11Q2[Q1DQ1SQ2^Q2{Q8[Q8\Q1;Q2[Q8\O2S8^fhQ1SfhO1Q7gO<f>O4Q8]Q2bQ1DQ1HfiQ1EQ1FO1O2S8_Q1HQ1Ip+01cp+01SO2S8`Q1Mp+01cp+01SO2S8aO2S8bO2Q2^Q2sQ1SfiO1Q2tQ2uO1O2S8cQ2sQ1SQ8`O1S8dQ1SQ8aO1S8eO2S8fO2S8gQ2gQ11Q2[Q1DQ1SQ2^Q2{Q8_Q8cQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fiQ1SfiO1Q1;Q2[Q1SfiO1O2S8hQ1EQ1FO1Q2tQ2uO1Q31OBS8iQ8bQ8fQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q8`Q8dQ1;Q2[Q8dO2S8jQ8aQ8eQ1;Q2[Q8eO2OBO<f>O4Q8gQ2bQ1NfjQ1OQ1Pp+01TO2S8kO2Q2aQ1SfjO1Q1SQ8kO1S8lO2S8mQ2gQ11Q2[Q1NQ1SQ2aQ2nfjQ1SfjO1Q1;Q2[Q1SfjO1O2S8nQ8kQ8lQ1;Q2[Q8lO2O<f>O4Q8mQ2bQ1Np+01QQ1OQ1Pp+01UO2S8oO2Q2aQ1Sp+01QO1Q1SQ8oO1S8pO2S8qQ2gQ11Q2[Q1NQ1SQ2aQ2np+01QQ1Sp+01QO1Q7yQ8oQ8pQ1;Q2[Q8pO2O<ftO4S8rQ8qQ2bQ1DQ1Hp+01RQ1EQ1FO1O2S8sQ1HQ7zQ1Mp+01fp+01VO2S8tO2S8uO2Q2^Q2sQ1Sp+01RO1Q2tQ2uO1O2S8vQ2sQ7}Q1SQ8tO1S8wO2S8xO2S8yQ2gQ11Q2[Q1DQ1SQ2^Q2{Q8sQ8vQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01RQ1Sp+01RO1Q82Q1EQ1FO1Q2tQ2uO1Q31OBQ8uQ8xQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7zQ7}Q83Q8tQ8wQ1;Q2[Q8wO2OBO<fyO4S8zQ8yQ2bQ1DQ1Ip+01gp+01WO2S8{p+01SO2Q2^Q1SQ8{O1S8|Q1Sp+01SO1O2S8}Q2gQ11Q2[Q1DQ1SQ2^Q2{Q8{Q8|Q1;Q2[Q8|O2p+01SQ1Sp+01SO1Q3bO<f~O4S8~Q8}Q2bQ13Q11p+01TQ1HQ1Ip+01hp+01XO2S90Q1Kp+01hp+01fp+01XO3S91O2S92O3Q13Q2[Q1Sp+01TO1Q2sQ1SQ90O1S93Q1SQ91O1S94O2S95O3S96Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01TQ1Sp+01TO1Q4~Q92Q95Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q90Q93Q1;Q2[Q93O2Q91Q94Q1;Q2[Q94O2OBO<p+01DO4S97Q96Q2bQ1Dp+01Yp+01hO2Q2^Q1Sp+01YO1Q1Sp+01hO1O2S98Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01YQ1Sp+01YO1Q5lp+01hQ1Sp+01hO1Q5xO<p+01IO4S99Q98Q2bQ1DQ1EQ1FO1p+01ZO2Q2^Q2tQ2uO1Q1Sp+01ZO1O2S9:Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01ZQ1Sp+01ZO1Q5sO<p+01NO4S9;Q9:Q3eQ1Ip+01kp+01[O2S9<O1S9=Q2^Q2_Q1SQ9<O1S9>O2S9?Q3ep+01jO1Q6mQ3ep+01jO1Q6mQ3eQ1OQ1Pp+01^O2S9@O1Q2^Q2_Q1SQ9@O1O2Q3eQ1Kp+01op+01mp+01_O3S9AO1Q2^Q2_Q1SQ9AO1S9BO2Q3ep+01\O1Q2^Q2_Q1Sp+01\O1O2Q3eQ1Kp+021p+01np+01aO3S9CO1Q2^Q2_Q1SQ9CO1O2Q3eQ1Mp+022p+01bO2S9DO1Q2^Q2_Q1SQ9DO1O2Q3efyO1Q2^Q2_Q1SfyO1O2S9EQ3ep+01dO1Q2^Q2_Q1Sp+01dO1O2S9FQ3ep+024O1Q2^Q2_Q1Sp+024O1O2S9GQ5AQ4MQ1Sp+01fO1O2S9HQ5BQ2^Q2_Q1Sp+01gO1O2S9IQ2aQ2_Q4LQ4MQ1Sp+01hO1O2S9JO2pB1000pB1000S9KQ5CQ5DQ5EQ4MQ1Sp+01iO1f1O3pB0000pB012XS9LQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01iO1O2S9MO2pB1000pB112XS9NQ2[Q2[Q2[Q2[Q2[Q2[Q5gQ3wQ6sQ6tQ2[Q6uQ2[Q1EQ1EQ1PO1S9OO1S9PO2S9QQ6tQ2[Q6wQ2[Q6zQ6uQ2[Q9OO2S9RO3Q8CO3O3Q6|O2Q5gQ3wQ6sQ6tQ2[Q6wQ2[Q6zQ9QO3S9SQ6tQ2[Q9RQ6tQ2[Q8BQ6{O3S9TO3O3Q6|O2Q3vQ3wO1O3O3Q10Q3wO1Q3xQ2[Q3xQ2[Q3{Q2[O1f2Q3xQ2[Q3yQ2[f6O2S9Uf5Q3{Q2[O1O4O4f1Q3xQ2[Q3yQ2[f4O2S9Vf3Q3{Q2[O1O4O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q49Q2[Q6~Q2uO1O2S9WQ77Q78Q2[Q49Q2[Q4?Q70O1S9XO2S9YQ4:O3O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q71Q77Q78Q2[Q9YQ4@O3O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48Q49Q2[Q4?Q6~Q2uO1O1S9ZO2S9[O4Q4;O7S9\Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q9WQ77Q71O4Q4;O7Q4=Q42O1Q8EO8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012ti2v4__x4pB012vi2w4__x5pB012wi2x4__x6pB012xQ2[Q2[Q2[Q2[Q2[Q2[Q13Q2[f2Q2sf5f0O2O3Q13Q2[f4Q2sf6f2O2O3Q2^Q2tQ2uO1f6O2S9]Q13Q2[f5f6O3Q13Q2[f4f5O3S9^pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112wpB112xf0Q1SQ1Ip+029p+01iO2O1Q1Sp+01iO1Q1Sp+01@O1Q1Sp+01eO1Q1SQ1Kp+029p+026p+01iO3O1Q1SQ1Kp+029p+027p+01iO3O1f@fGfIfLO:pB212=pB212upB212mpB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212VpB212UpB212TpB212SpB212NpB212MpB212WpB212oi2y3Hv0pB212yO4O7i2z2HvpB212zi2{3HcwpB212{pB212{O1pB012]pB012^pB0120pB012_pB012`pB012apB012bpB012cpB012dpB012efYf0fQfMfIfEfAf=f9f6f4f3O@i2|4HeqlpB012|f0O1Q19Q5RO1Q7>Q1Nf~fYO2S9_Q2aQ1Sf~O1Q1SfYO1O2Q2gQ11Q2[Q1NQ1SQ2aQ2nf~Q1Sf~O1Q3^fYQ1SfYO1Q3DO<Q2bQ19Q13Q11f~fYO3S9`O1Q19Q13Q2[Q1Sf~O1Q1SfYO1O3S9aO1S9bQ2fQ9`Q9aQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hf~Q1Sf~O1Q3^fYQ1SfYO1Q3DO<O3f0O4Q9bQ2bQ1Dp+01@fZO2Q2^Q1Sp+01@O1Q1SfZO1O2S9cQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01@Q1Sp+01@O1Q4|fZQ1SfZO1Q4iO<f4O4Q9cQ2bQ19Q13Q11p+01Op+01NO3S9dO1Q19Q13Q2[Q1Sp+01OO1Q1Sp+01NO1O3S9eO1S9fQ2fQ9dQ9eQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01OQ1Sp+01OO1Q7kp+01NQ1Sp+01NO1Q4gO<O3p+01HO4Q9fQ2bQ1NfXQ1OQ1Pf\O2S9gO2Q2aQ1SfXO1Q1SQ9gO1S9hO2S9iQ2gQ11Q2[Q1NQ1SQ2aQ2nfXQ1SfXO1Q3AQ9gQ9hQ1;Q2[Q9hO2O<f<O4Q9iQ2bQ1DQ1HfYQ1EQ1FO1O2S9jQ1HQ1Ip+01Sf]O2S9kQ1Mp+01Sf]O2S9lO2S9mO2Q2^Q2sQ1SfYO1Q2tQ2uO1O2S9nQ2sQ1SQ9kO1S9oQ1SQ9lO1S9pO2S9qO2S9rQ2gQ11Q2[Q1DQ1SQ2^Q2{Q9jQ9nQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fYQ1SfYO1Q3DQ1EQ1FO1Q2tQ2uO1Q31OBQ9mQ9qQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q9kQ9oQ1;Q2[Q9oO2Q9lQ9pQ1;Q2[Q9pO2OBO<fAO4Q9rQ2bQ1DQ1Ip+01Tf^O2S9sfZO2Q2^Q1SQ9sO1S9tQ1SfZO1O2S9uQ2gQ11Q2[Q1DQ1SQ2^Q2{Q9sQ9tQ1;Q2[Q9tO2fZQ1SfZO1Q4iO<fFO4Q9uQ2bQ13Q11f[Q1HQ1Ip+01Uf_O2S9vQ1Kp+01Up+01Rf_O3S9wO2S9xO3Q13Q2[Q1Sf[O1Q2sQ1SQ9vO1S9yQ1SQ9wO1S9zO2S9{O3S9|Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hf[Q1Sf[O1Q1;Q2[Q1Sf[O1O2Q9xQ9{Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q9vQ9yQ1;Q2[Q9yO2Q9wQ9zQ1;Q2[Q9zO2OBO<fKO4Q9|Q2bQ1Df`p+01UO2Q2^Q1Sf`O1Q1Sp+01UO1O2S9}Q2gQ11Q2[Q1DQ1SQ2^Q2{f`Q1Sf`O1Q1;Q2[Q1Sf`O1O2S9~p+01UQ1Sp+01UO1Q1;Q2[Q1Sp+01UO1O2S:0O<fPO4Q9}Q2bQ1DQ1EQ1FO1faO2Q2^Q2tQ2uO1Q1SfaO1O2S:1Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31faQ1SfaO1Q7AO<fUO4Q:1Q2bQ1Np+01DQ1OQ1Pp+01HO2S:2O2Q2aQ1Sp+01DO1Q1SQ:2O1S:3O2S:4Q2gQ11Q2[Q1NQ1SQ2aQ2np+01DQ1Sp+01DO1Q3aQ:2Q:3Q1;Q2[Q:3O2O<fgO4Q:4Q2bQ1DQ1Hp+01EQ1EQ1FO1O2S:5Q1HQ1Ip+01Yp+01IO2S:6Q1Mp+01Yp+01IO2S:7O2S:8O2Q2^Q2sQ1Sp+01EO1Q2tQ2uO1O2S:9Q2sQ1SQ:6O1S::Q1SQ:7O1S:;O2S:<O2S:=Q2gQ11Q2[Q1DQ1SQ2^Q2{Q:5Q:9Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01EQ1Sp+01EO1Q3dQ1EQ1FO1Q2tQ2uO1Q31OBQ:8Q:<Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q:6Q::Q1;Q2[Q::O2Q:7Q:;Q1;Q2[Q:;O2OBO<flO4Q:=Q2bQ1DQ1Ip+01Zp+01JO2S:>p+01FO2Q2^Q1SQ:>O1S:?Q1Sp+01FO1O2S:@Q2gQ11Q2[Q1DQ1SQ2^Q2{Q:>Q:?Q1;Q2[Q:?O2S:Ap+01FQ1Sp+01FO1Q2jO<fqO4Q:@Q2bQ13Q11p+01GQ1HQ1Ip+01[p+01KO2S:BQ1Kp+01[p+01Yp+01KO3S:CO2S:DO3Q13Q2[Q1Sp+01GO1Q2sQ1SQ:BO1S:EQ1SQ:CO1S:FO2S:GO3S:HQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01GQ1Sp+01GO1Q2iQ:DQ:GQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q:BQ:EQ1;Q2[Q:EO2S:IQ:CQ:FQ1;Q2[Q:FO2OBO<fvO4Q:HQ2bQ1Dp+01Lp+01[O2Q2^Q1Sp+01LO1Q1Sp+01[O1O2S:JQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01LQ1Sp+01LO1Q1;Q2[Q1Sp+01LO1O2S:Kp+01[Q1Sp+01[O1Q8PO<f{O4Q:JQ2bQ7HQ7IQ7Jp+01AO4Q7IQ3eQ1Ip+01^p+01NO2S:LO1Q2^Q2_Q1SQ:LO1S:MO2Q3ep+01]O1Q2^Q2_Q1Sp+01]O1O2S:NQ3ep+01]O1Q:NQ3eQ1OQ1PfkO2S:OO1Q2^Q2_Q1SQ:OO1O2Q3qQ3sQ3eQ1Kp+01cp+01ap+01SO3S:PO1Q2^Q2_Q1SQ:PO1S:QO2Q3eQ1Kp+01dp+01afnO3S:RO1Q2^Q2_Q1SQ:RO1O2Q3ep+01QO1Q2^Q2_Q1Sp+01QO1O2S:SQ3eQ1Mp+01ffpO2S:TO1Q2^Q2_Q1SQ:TO1O2Q3eQ1Mp+01gp+01WO2S:UO1Q2^Q2_Q1SQ:UO1O2Q3efnO1Q5>Q3ep+01YO1Q2^Q2_Q1Sp+01YO1O2S:VQ3ep+01iO1Q2^Q2_Q1Sp+01iO1O2Q3efuO1Q2`Q3eQ1Ip+01lfvO2S:WO1Q2^Q2_Q1SQ:WO1O2Q5AQ4MQ1SfwO1O2Q5BQ2^Q2_Q1SfxO1O2Q2aQ2_Q4LQ4MQ1SfyO1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1SfzO1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4MQ1SfzO1O2O2pB1000pB112XQ5AQ4MQ1Sp+01_O1O2Q5BQ3oQ2aQ2_Q4LQ4MQ1Sp+01aO1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+01bO1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01bO1O2O2pB1000pB112XQ2[Q2[Q3vQ3wO1Q10Q3wO1Q3|Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q48Q4@O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43g015iS:XQ40Q2[O1Q41Q42Q42Q43Q8EO6Q4=Q42O1Q4AO8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<Q2[Q2[Q2^f0f1O2Q8GQ1VpB1000S:YQ4HpB1000pB1000pB112;pB112<f0Q1Sf|O1Q1Sp+01bO1fQfRO4pB212=pB212YpB212Zi2}7__sat16pB212}i2~7__sat17pB212~pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212oi306Hneql0pB2130O4Q9_g016MQ1RQ1Sf{O1p+01@O2S:ZQ1RQ1SfVO1fZO2S:[f7O3Q13Q10Q12O1g0182S:\Q12Q5KQ12Q:ZO2Q:[O3Q:ZO3Q5LQ11Q5KQ12Q1RQ1Sf|O1p+01AO2S:]O2Q11Q13Q10Q12O1Q:\Q12f0Q1RQ1SfXO1f\O2O3Q1RQ1Sf}O1p+01BO2S:^O3pB012[f0p+01AQ5NQ1Sf|O1p+01AO2O6Q13Q10Q12O1Q:\Q12p+01AQ1RQ1SfWO1f[O2O3S:_Q:]O3f0i312HFpB2131pB2131Q13Q10Q12O1Q:\Q12p+01@Q:[O3Q:ZO3Q5LQ10Q12O1Q:_Q10Q12O1Q13Q10Q12O1f0Q:^O3pB012jf0Q1Rg018QS:`Q1SfWO1Q4LQ4MQ1Sg018nS:af[p+01AO2O1O2O2p+01AO2S:bg019Ef[p+01AQ1SfWO1f5O4O6Q13Q10Q12O1Q:bQ:]O3g01:jQ2^Q2_Q:`Q1SfXO1Q4LQ4MQ1SQ:af\p+01BO2S:cO1S:dO2S:eO2S:fO2S:gQ2aQ:fQ4LQ4MQ1Sp+01BO1O2S:hO2S:ig01;EQ1SfXO1Q:eQ2bQ1Np+01Bf\O2Q2aQ1Sp+01BO1Q1Sf\O1O2S:jQ2gQ11Q2[Q1NQ1SQ2aQ2np+01BQ1Sp+01BO1Q1;Q2[Q1Sp+01BO1O2S:kf\Q1Sf\O1Q1;Q2[Q1Sf\O1O2S:lO<f2O4S:mQ:jQ2bQ19Q13Q11p+01Cf]O3S:nO1Q19Q13Q2[Q1Sp+01CO1Q1Sf]O1O3S:oO1S:pQ2fQ:nQ:oQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01CQ1Sp+01CO1Q1;Q2[Q1Sp+01CO1O2S:qf]Q1Sf]O1Q1;Q2[Q1Sf]O1O2S:rO<O3f4O4S:sQ:pQ2bQ1Dp+01Df^O2Q2^Q1Sp+01DO1Q1Sf^O1O2S:tQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01DQ1Sp+01DO1Q3af^Q1Sf^O1Q1;Q2[Q1Sf^O1O2S:uO<f8O4S:vQ:tQ2bQ19Q13Q11p+01Sp+01RO3S:wO1Q19Q13Q2[Q1Sp+01SO1Q1Sp+01RO1O3S:xO1S:yQ2fQ:wQ:xQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01SQ1Sp+01SO1Q3bp+01RQ1Sp+01RO1Q82O<O3p+01LO4S:zQ:yQ2bQ1Nf\Q1OQ1Pf`O2S:{O2Q2aQ1Sf\O1Q1SQ:{O1S:|O2S:}Q2gQ11Q2[Q1NQ1SQ2aQ2nf\Q1Sf\O1Q:lQ:{Q:|Q1;Q2[Q:|O2O<f@O4S:~Q:}Q2bQ1DQ1Hf]Q1EQ1FO1O2S;0Q1HQ1Ip+01WfaO2S;1Q1Mp+01WfaO2S;2O2S;3O2Q2^Q2sQ1Sf]O1Q2tQ2uO1O2S;4Q2sQ1SQ;1O1S;5Q1SQ;2O1S;6O2S;7O2S;8Q2gQ11Q2[Q1DQ1SQ2^Q2{Q;0Q;4Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~f]Q1Sf]O1Q:rQ1EQ1FO1Q2tQ2uO1Q31OBQ;3Q;7Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q;1Q;5Q1;Q2[Q;5O2Q;2Q;6Q1;Q2[Q;6O2OBO<fEO4S;9Q;8Q2bQ1DQ1Ip+01XfbO2S;:f^O2Q2^Q1SQ;:O1S;;Q1Sf^O1O2S;<Q2gQ11Q2[Q1DQ1SQ2^Q2{Q;:Q;;Q1;Q2[Q;;O2S;=f^Q1Sf^O1Q:uO<fJO4S;>Q;<Q2bQ13Q11f_Q1HQ1Ip+01YfcO2S;?Q1Kp+01Yp+01VfcO3S;@O2S;AO3Q13Q2[Q1Sf_O1Q2sQ1SQ;?O1S;BQ1SQ;@O1S;CO2S;DO3S;EQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hf_Q1Sf_O1Q1;Q2[Q1Sf_O1O2S;FQ;AQ;DQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q;?Q;BQ1;Q2[Q;BO2S;GQ;@Q;CQ1;Q2[Q;CO2OBO<fOO4S;HQ;EQ2bQ1Dfdp+01YO2Q2^Q1SfdO1Q1Sp+01YO1O2S;IQ2gQ11Q2[Q1DQ1SQ2^Q2{fdQ1SfdO1Q1;Q2[Q1SfdO1O2S;Jp+01YQ1Sp+01YO1Q5lO<fTO4S;KQ;IQ2bQ1DQ1EQ1FO1feO2Q2^Q2tQ2uO1Q1SfeO1O2S;LQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31feQ1SfeO1Q7SO<fYO4S;MQ;LQ2bQ1Np+01HQ1OQ1Pp+01LO2S;NO2Q2aQ1Sp+01HO1Q1SQ;NO1S;OO2S;PQ2gQ11Q2[Q1NQ1SQ2aQ2np+01HQ1Sp+01HO1Q4SQ;NQ;OQ1;Q2[Q;OO2O<fkO4S;QQ;PQ2bQ1DQ1Hp+01IQ1EQ1FO1O2S;RQ1HQ1Ip+01]p+01MO2S;SQ3lO2S;TO2Q2^Q2sQ1Sp+01IO1Q2tQ2uO1O2S;UQ2sQ1SQ;SO1S;VQ3mO2S;WO2S;XQ2gQ11Q2[Q1DQ1SQ2^Q2{Q;RQ;UQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01IQ1Sp+01IO1Q1;Q2[Q1Sp+01IO1O2S;YQ1EQ1FO1Q2tQ2uO1Q31OBS;ZQ;TQ;WQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q;SQ;VQ1;Q2[Q;VO2Q3lQ3mQ1;Q2[Q3mO2OBO<fpO4S;[Q;XQ2bQ1DQ:Lp+01JO2Q2^Q:MQ1Sp+01JO1O2S;\Q2gQ11Q2[Q1DQ1SQ2^Q2{Q:LQ:MQ1;Q2[Q:MO2S;]p+01JQ1Sp+01JO1Q1;Q2[Q1Sp+01JO1O2S;^O<fuO4S;_Q;\Q2bQ13Q11p+01KQ1HQ7LQ1Kp+01_p+01]p+01OO3S;`O2S;aO3Q13Q2[Q1Sp+01KO1Q2sQ7OQ1SQ;`O1S;bO2S;cO3S;dQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01KQ1Sp+01KO1Q7DQ;aQ;cQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7LQ7OQ7TQ;`Q;bQ1;Q2[Q;bO2OBO<fzO4S;eQ;dQ2bQ8SQ8TQ8Up+01@O4S;fQ8TQ2bQ1DQ1EQ1FO1p+01QO2Q2^Q2tQ2uO1Q1Sp+01QO1O2S;gQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01QQ1Sp+01QO1Q7yO<p+01EO4S;hQ;gQ3eQ8[O1S;iQ2^Q2_Q8\O2S;jQ3ep+01aO1Q2^Q2_Q1Sp+01aO1O2S;kQ3ep+01aO1Q;kQ3eQ1OQ1PfoO2S;lO1S;mQ2^Q2_Q1SQ;lO1O2S;nQ3eQ4JO1S;oQ2^Q2_Q4KO2S;pQ3eQ1Kp+01gp+01ep+01WO3S;qO1S;rQ2^Q2_Q1SQ;qO1O2S;sQ3eQ1Kp+01hp+01efrO3S;tO1S;uQ2^Q2_Q1SQ;tO1O2S;vQ3ep+01UO1Q3gQ3eQ1Mp+01jftO2S;wO1S;xQ2^Q2_Q1SQ;wO1O2S;yQ3eQ1Mp+01kp+01[O2S;zO1S;{Q2^Q2_Q1SQ;zO1S;|O2S;}Q3efrO1Q2^Q2_Q1SfrO1O2S;~Q3ep+01]O1Q:NQ3ep+01mO1Q2^Q2_Q1Sp+01mO1O2S<0Q3efyO1Q9EQ3eQ1Ip+020fzO2S<1O1S<2Q2^Q2_Q1SQ<1O1O2S<3Q5AQ4MQ1SQ:af{p+01aO2O1O2S<4Q5BQ2^Q2_Q1SQ:af|p+01bO2S<5O1O2Q2aQ2_Q4LQ4MQ1SQ:af}p+01cO2S<6O1S<7O2O2pB1000pB1000S<8Q5CQ5DQ5EQ4MQ1SQ:af~p+01dO2S<9O1S<:f1O3pB0000pB012XS<;Q5CQ5DQ2^Q2_Q4LQ4MQ<:O2O2pB1000pB112XS<<Q5AQ4MQ1Sf}O1O2S<=Q5BQ2^Q2_Q1Sf~O1O2Q2aQ2_Q4LQ4MQ1Sp+01@O1O2S<>O2pB1000pB1000S<?Q5CQ5DQ5EQ4MQ1Sp+01AO1f1O3pB0000pB012XS<@Q5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01AO1O2O2pB1000pB112XS<AQ5AQ4MQ1Sp+01eO1O2S<BQ5BQ2^Q2_Q1Sp+01fO1O2Q2aQ2_Q8AO2pB1000pB1000S<CQ5CQ5DQ5EQ4MQ1Sp+01hO1f1O3pB0000pB012XS<DQ5CQ5DQ2^Q2_Q9JO2pB1000pB112XS<Ep-0Q2[Q3vQ3wO1Q10Q3wO1Q6}Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q4<Q79Q40Q2[O1Q41Q42Q42Q43f3O6O7Q4=Q42O1Q4<O8Q4CQ4DpB2128pB2129pB212:pB012;pB012lp-0Q2[Q1AQ4Ff1O2Q7;pB1000pB112;pB112lf0Q2aQ1Sf~O1Q4LQ4MQ1Sp+01CO1O2S<FO2Q1Sf~O1f]O3pB212=pB212YpB212ZpB212}pB212~i327__sat18pB2132i337__sat19pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130i344Hlt0pB2134Q5AQ4MQ:dQ:mQ:jQ:sQ:pQ:vQ:tQ:zQ:yQ:~Q:}Q;9Q;8Q;>Q;<Q;HQ;EQ;KQ;IQ;MQ;LQ;QQ;PQ;[Q;XQ;_Q;\Q;eQ;dQ;fQ8TQ;hQ;gQ;iQ;jQ3ep+01aO1Q;kQ3ep+01aO1Q;kQ;mQ;nQ;oQ;pQ;rQ;sQ;uQ;vQ3ep+01UO1Q3gQ;xQ;yQ;{Q;}Q3efrO1Q;~Q3ep+01]O1Q:NQ3ep+01mO1Q<0Q3efyO1Q9EQ<2Q<3Q<4Q<8Q<;Q<<Q<=Q<?Q<@Q<AQ<BQ<CQ<DQ<EQ3vQ3wO1Q10Q3wO1Q3{Q2[O1Q3}Q2[O1Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q46Q2[Q4MO2S<GO4Q4;O7S<HQ4CQ4DpB2128pB2129pB212:Q5Bf0pB212=S<IpB212YpB212ZpB212}pB212~pB2132pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134Q7>Q2^Q2_Q:dO2Q2^Q2_g01;fS<JQ2_g01<CS<KQ1Sf\O1Q1Sp+01BO1O2O2S<LO2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q2[Q2[g01<`S<MQ2^f1f0O2O1pB0126pB0127S<NQ2_Q2_Q1;Q2[Q2_O2S<OQ:dQ<LQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q11Q1;Q2[Q1Sf0O1O2pB0127S<PQ:cQ<LQ2|Q11Q11Q11Q2[Q2[Q2[g01=>S<QQ1SQ1SQ1SQ2[Q2[Q<JQ2_Q<Kf1f0O2O2i351mpB0135pB012[S<Rg01=^S<Sf\Q1Sf\O1Q:lp+01BQ1Sp+01BO1Q:kOBO<S<TO<Q:mQ:jQ:sQ:pQ:vQ:tQ:zQ:yQ:~Q:}Q;9Q;8Q;>Q;<Q;HQ;EQ;KQ;IQ;MQ;LQ;QQ;PQ;[Q;XQ;_Q;\Q;eQ;dQ;fQ8TQ;hQ;gQ;iQ;jQ3ep+01aO1Q;kQ3ep+01aO1Q;kQ;mQ;nQ;oQ;pQ;rQ;sQ;uQ;vQ3ep+01UO1Q3gQ;xQ;yQ;{Q;}Q3efrO1Q;~Q3ep+01]O1Q:NQ3ep+01mO1Q<0Q3efyO1Q9EQ<2Q<3g01>ES<UQ2_Q<KQ1Sf{O1Q1Sp+01aO1O2S<VO2S<Wg01>gS<XQ1AQ2aQ2_Q<VO2Q13Q2[Q<JQ2_Q<VO2S<YQ<VO3O2Q1AQ2^Q<VQ2_O2Q13Q2[Q<YQ2_O3O2O2S<ZQ<JQ2_Q<KQ1Sf|O1Q1Sp+01bO1O2O2S<[Q2[Q5AQ4MQ<7O2S<\Q5BQ2^Q2_Q<:O2Q2aQ2_Q4LQ4MQ1SQ:ap+01@p+01eO2O1S<]O2O2pB1000pB1000S<^Q5CQ5DQ5EQ4MQ1SQ:ap+01Ap+01fO2S<_O1S<`f1O3pB0000pB012XS<aQ5CQ5DQ2^Q2_Q4LQ4MQ<`O2S<bO2pB1000pB112XS<cQ5AQ4MQ1Sp+01@O1O2S<dQ5BQ2^Q2_Q1Sp+01AO1O2S<eQ2aQ2_Q:hO2pB1000pB1000S<fQ5CQ5DQ5EQ4MQ1Sp+01CO1f1O3pB0000pB012XS<gQ5CQ5DQ2^Q2_Q<FO2pB1000pB112XS<hQ5AQ4MQ1Sp+01gO1O2S<iQ5BQ8:Q2aQ2_Q9MO2pB1000pB1000S<jQ5CQ5DQ5EQ4MQ1Sp+01jO1f1O3pB0000pB012XS<kQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01jO1O2O2pB1000pB112XS<lp-0Q2[Q2[Q2[Q5gQ3wQ6sQ6tQ2[Q8BQ6tQ2[Q6wQ2[Q6zQ6uQ2[Q1EQ9PO1S<mO2S<nO3Q6{O3S<oO3S<pQ6|O2Q3vQ3wO1O3S<qQ10Q3wO1Q3xQ2[Q3xQ2[Q3{Q2[O1f3Q3zO4S<rf1Q3xQ2[Q3{Q2[O1f3Q8DO4O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43g01?AS<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>g01?eS<tQ2[Q49Q2[Q6~Q6~Q2uO1O1S<uO2S<vQ9[O3S<wO4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77Q<wO4Q4;O7O7Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q<wQ48Q47O4Q4;O7Q79Q40Q2[O1Q41Q42Q42Q43f5O6S<xO7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q9\Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48Q<vO4Q4;O7S<yQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q:XQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q9[Q77Q<vO4Q4;O7O6Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q9[Q4>Q<vO4Q4;O7Q4=Q42O1Q4<O8O8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012tpB012lp-0Q2[Q2[Q2[Q<XQ1AQ2aQ2_Q<Kf2f1O2S<zO2Q13Q2[f0Q<zO3O2Q1AQ2^Q<zQ2_O2f3O2O2Q8FQ2^Q2tQ2uO1f4O2S<{Q9^Q1VpB1000Q2af5f6O2Q2^Q2_f5O2S<|pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112lS<}f0Q13Q2[f7Q2_O3S<~Q1Sp+01EO1Q1Sp+01jO1f7f8fHfNfVfWO9pB212=pB212ZpB212}pB212~pB2132pB2133i367__sat20pB2136i373z14pB2137i383H14pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134O4S=0O4S=1O4g01@HQ1SfXO1Q:eQ:hQ=1Q5LQ2[Q4LQ4MQ2sQ:dQ1Sp+01BO1O2S=2O2Q2[Q2aQ1SfYO1f0O2pB0125Q7>Q13Q2[Q1Sf\O1Q=2O3S=3Q13Q2[Q1Sf\O1Q2sQ<LQ1Sp+01BO1O2S=4O3Q2gQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q2[Q2[Q<MQ13Q2[f1f0O3O1pB0126pB0127S=5Q1Sf\O1Q1Sf\O1Q:lQ=2Q=4Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q2sQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q2sQ2[Q2[Q1;Q2[g01A4S=6Q2[Q2[g01AWS=7Q2sf1f0O2O4O2pB0135pB012[Q:dQ<LQ<TQ1Sp+01BO1Q1Sp+01BO1Q:kOBO<Q:mQ:jQ:sQ:pQ:vQ:tQ:zQ:yQ:~Q:}Q;9Q;8Q;>Q;<Q;HQ;EQ;KQ;IQ;MQ;LQ;QQ;PQ;[Q;XQ;_Q;\Q;eQ;dQ;fQ8TQ;hQ;gQ;iQ;jQ3ep+01aO1Q;kQ3ep+01aO1Q;kQ;mQ;nQ;oQ;pQ;rQ;sQ;uQ;vQ3ep+01UO1Q3gQ;xQ;yQ;{Q;}Q3efrO1Q;~Q3ep+01]O1Q:NQ3ep+01mO1Q<0Q3efyO1Q9EQ<2Q<3Q<WQ<ZQ<[Q2[Q<\Q<^Q<aQ<cQ<dQ<fQ<gQ<hQ<iQ<jQ<kQ<lp-0p-0Q2[Q2[Q2[Q5gQ3wQ6sQ<oQ6|O2S=8Q3vQ3wO1O3Q10Q3wO1Q3xQ2[Q3zf1Q8DO4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q<xQ44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4@Q77Q<tQ2[Q4:Q9WO3S=9O4Q4;O7O7Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q=9Q48Q47O4Q4;O7Q79Q40Q2[O1Q41Q42Q42Q43f6O6S=:O7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48Q9WO4Q4;O7S=;Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48Q4:O4Q4;O7S=<Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q:XQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q9WQ77Q4:O4Q4;O7O6Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q9WQ4>Q4:O4Q4;O7Q4=Q42O1Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77Q78Q2[Q4@Q9WO3O4Q4;O7O8O8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012tpB012li394__p2pB0139p-0p-0Q2[Q2[Q2[Q<XQ1Af3Q13Q2[f1Q<Kf0f2O2S==O3O2Q1AQ2^Q==Q2_O2f4O2O2Q2^Q2tQ2uO1f3O2Q8FQ13Q2[f5f3O3Q1VpB1000Q2af6f4O2Q13Q2[f5Q2sf6f7O2O3pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112lpB1139f0Q<~Q2aQ2_Q<KQ1Sp+01EO1Q1Sp+01jO1O2O2Q1Sp+01jO1f7Q1Sp+01EO1f8fHfNfVfWO:pB212=pB212ZpB212}pB212~pB2132pB2133pB2136pB2137pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134O4Q=3Q5LQ2[Q1Sf]O1Q2[Q2aQ1SfZO1Q4LQ4Mf0O2O2pB0125Q2bQ1Np+01Cf]O2Q2aQ1Sp+01CO1Q1Sf]O1O2S=>Q2gQ11Q2[Q1NQ1SQ2aQ2np+01CQ1Sp+01CO1Q:qf]Q1Sf]O1Q:rO<f3O4Q=>Q2bQ19Q13Q11p+01Df^O3S=?O1Q19Q13Q2[Q1Sp+01DO1Q1Sf^O1O3S=@O1S=AQ2fQ=?Q=@Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01DQ1Sp+01DO1Q3af^Q1Sf^O1Q:uO<O3f5O4Q=AQ2bQ1Dp+01Ef_O2Q2^Q1Sp+01EO1Q1Sf_O1O2S=BQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01EQ1Sp+01EO1Q3df_Q1Sf_O1Q;FO<f9O4Q=BQ2bQ19Q13Q11p+01Tp+01SO3S=CO1Q19Q13Q2[Q1Sp+01TO1Q1Sp+01SO1O3S=DO1S=EQ2fQ=CQ=DQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01TQ1Sp+01TO1Q4~p+01SQ1Sp+01SO1Q3bO<O3p+01MO4Q=EQ2bQ1Nf]Q1OQ1PfaO2S=FO2Q2aQ1Sf]O1Q1SQ=FO1S=GO2S=HQ2gQ11Q2[Q1NQ1SQ2aQ2nf]Q1Sf]O1Q:rQ=FQ=GQ1;Q2[Q=GO2O<fAO4Q=HQ2bQ1DQ1Hf^Q1EQ1FO1O2S=IQ1HQ;:Q1Mp+01XfbO2S=JO2S=KO2Q2^Q2sQ1Sf^O1Q2tQ2uO1O2S=LQ2sQ;;Q1SQ=JO1S=MO2S=NO2S=OQ2gQ11Q2[Q1DQ1SQ2^Q2{Q=IQ=LQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~f^Q1Sf^O1Q:uQ1EQ1FO1Q2tQ2uO1Q31OBQ=KQ=NQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q;:Q;;Q;=Q=JQ=MQ1;Q2[Q=MO2OBO<fFO4Q=OQ2bQ1DQ;?f_O2Q2^Q;BQ1Sf_O1O2S=PQ2gQ11Q2[Q1DQ1SQ2^Q2{Q;?Q;BQ;Gf_Q1Sf_O1Q;FO<fKO4Q=PQ2bQ13Q11f`Q1HQ1Ip+01ZfdO2S=QQ3iO2S=RO3Q13Q2[Q1Sf`O1Q2sQ1SQ=QO1S=SQ3jO2S=TO3S=UQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hf`Q1Sf`O1Q9~Q=RQ=TQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q=QQ=SQ1;Q2[Q=SO2S=VQ3iQ3jQ1;Q2[Q3jO2OBO<fPO4Q=UQ2bQ1Dfep+01ZO2Q2^Q1SfeO1Q1Sp+01ZO1O2S=WQ2gQ11Q2[Q1DQ1SQ2^Q2{feQ1SfeO1Q7Sp+01ZQ1Sp+01ZO1Q5sO<fUO4Q=WQ2bQ1DQ1EQ1FO1ffO2Q2^Q2tQ2uO1Q1SffO1O2S=XQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31ffQ1SffO1Q7YO<fZO4Q=XQ2bQ1Np+01IQ1OQ1Pp+01MO2S=YO2Q2aQ1Sp+01IO1Q1SQ=YO1S=ZO2S=[Q2gQ11Q2[Q1NQ1SQ2aQ2np+01IQ1Sp+01IO1Q;YQ=YQ=ZQ1;Q2[Q=ZO2O<flO4Q=[Q2bQ1DQ1Hp+01JQ1EQ1FO1O2S=\Q1HQ:LQ1Mp+01^p+01NO2S=]O2S=^O2Q2^Q2sQ1Sp+01JO1Q2tQ2uO1O2S=_Q2sQ:MQ1SQ=]O1S=`O2S=aO2S=bQ2gQ11Q2[Q1DQ1SQ2^Q2{Q=\Q=_Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01JQ1Sp+01JO1Q;^Q1EQ1FO1Q2tQ2uO1Q31OBQ=^Q=aQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q:LQ:MQ;]Q=]Q=`Q1;Q2[Q=`O2OBS=cO<fqO4Q=bQ2bQ1DQ7Lp+01KO2Q2^Q7OQ1Sp+01KO1O2S=dQ2gQ11Q2[Q1DQ1SQ2^Q2{Q7LQ7OQ7Tp+01KQ1Sp+01KO1Q7DO<fvO4Q=dQ2bQ13Q11p+01LQ1HQ7UQ1Kp+01`p+01^p+01PO3S=eO2S=fO3Q13Q2[Q1Sp+01LO1Q2sQ7VQ1SQ=eO1S=gO2S=hO3S=iQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01LQ1Sp+01LO1Q:KQ=fQ=hQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q7UQ7VQ7XQ=eQ=gQ1;Q2[Q=gO2OBO<f{O4Q=iQ2bQ1Dp+01Qp+01`O2Q2^Q1Sp+01QO1Q1Sp+01`O1O2S=jQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01QQ1Sp+01QO1Q7yp+01`Q1Sp+01`O1Q6[O<p+01AO4Q=jQ2bQ1DQ1EQ1FO1p+01RO2Q2^Q2tQ2uO1Q1Sp+01RO1O2S=kQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01RQ1Sp+01RO1Q82O<p+01FO4Q=kQ3eQ8`O1Q2^Q2_Q8dO2Q3ep+01bO1Q5=Q3ep+01bO1Q5=Q3eQ1OQ1PfpO2S=lO1Q2^Q2_Q1SQ=lO1S=mO2Q3eQ1OQ1Pp+01WO2S=nO1Q2^Q2_Q1SQ=nO1O2Q3eQ91O1Q2^Q2_Q94O2Q3eQ1Kp+01ip+01ffsO3S=oO1Q2^Q2_Q1SQ=oO1S=pO2Q3ep+01VO1Q52Q3eQ1Mp+01kfuO2S=qO1Q2^Q2_Q1SQ=qO1O2Q3eQ1Mp+01lp+01\O2S=rO1Q2^Q2_Q1SQ=rO1O2Q3efsO1Q2^Q2_Q1SfsO1O2Q3ep+01^O1Q2^Q2_Q1Sp+01^O1O2Q3ep+01nO1Q2^Q2_Q1Sp+01nO1O2S=sQ3efzO1Q2^Q2_Q1SfzO1O2Q3eQ1Ip+021f{O2S=tO1Q2^Q2_Q1SQ=tO1O2Q5AQ4MQ1Sf|O1O2Q5BQ2^Q2_Q1Sf}O1O2S=uQ2aQ2_Q4LQ4MQ1Sf~O1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+01@O1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q<>O2pB1000pB112XQ5AQ4MQ<:O2Q5BQ2^Q2_Q<]O2Q2aQ2_Q<bO2pB1000pB1000Q5CQ5DQ5EQ4MQ1SQ:ap+01Bp+01gO2O1S=vf1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4MQ=vO2O2pB1000pB112XQ9HQ9KQ9LQ9Np-0Q2[Q2[Q3vQ3wO1Q10Q3wO1Q3|Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q7:Q4AO7Q4=Q42O1Q4AO8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012lp-0Q2[Q2[Q1Af2Q2af0f1O2O2Q4GpB1000pB112;pB112<pB112lf0Q2^Q2_Q1Sp+01@O1O2Q4LQ4MQ1Sp+01DO1O2S=wQ1Sp+01@O1f^O4pB212=pB212YpB212ZpB212}pB212~pB2132pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134Q2sQ1SQ:af]p+01CO2O1S=xQ1Sp+01CO1O2f0O6pB212sg01B;S=yQ:eQ:hO2g01BXQ4MQ:dQ1Sp+01BO1Q=0Q:mQ:jQ:sQ:pQ:vQ:tQ:zQ:yQ:~Q:}Q;9Q;8Q;>Q;<Q;HQ;EQ;KQ;IQ;MQ;LQ;QQ;PQ;[Q;XQ;_Q;\Q;eQ;dQ;fQ8TQ;hQ;gQ;iQ;jQ3ep+01aO1Q;kQ3ep+01aO1Q;kQ;mQ;nQ;oQ;pQ;rQ;sQ;uQ;vQ3ep+01UO1Q3gQ;xQ;yQ;{Q;}Q3efrO1Q;~Q3ep+01]O1Q:NQ3ep+01mO1Q<0Q3efyO1Q9EQ<2Q<3Q<4Q<8Q<;Q<<Q<=Q<?Q<@Q<AQ<BQ<CQ<DQ<EQ2[Q2[Q3vQ3wO1Q10Q3wO1Q3xQ2[Q3xQ2[Q3{Q2[O1f2Q3zO4f1Q3{Q2[O1O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q=<Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q:XQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77Q9[O4Q4;O7O6Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q4>Q9[O4Q4;O7Q4=Q42O1Q4<O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<Q2[Q2[Q2^Q2tQ2uO1f0O2Q:YQ4HQ2^Q2_f3O2S=zpB1000pB1000pB1000pB112;pB112<f0Q1Sp+01CO1Q1Sp+01hO1fFfTfUO5pB212=pB212YpB212ZpB212}pB212~pB2132pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134O5O6O5O4Q1AQ:gQ:iO2Q7=p+01CQ:`Q1SfYO1Q4LQ4MQ=xO2O2S={Q1Sf~O1f0f9f1O6Q13Q2[Q={Q1Sf~O1O3Q5LQ2[Q:`Q1SfZO1Q4LQ4MQ1SQ:af^p+01DO2S=|O1S=}O2S=~O2S>0Q2[Q2aQ1Sf[O1Q=yQ4LQ4MQ1SQ:af_p+01EO2S>1O1S>2O2S>3Q5mO2O2pB0125g01C;Q1SfZO1Q=~Q5AQ4MQ=}Q2bQ1AQ2^Q2_Q>0O2S>4Q2aQ>0Q=wO2S>5O2Q1AQ2^Q2_Q:`Q1SfZO1Q4LQ4MQ<JQ2_Q<KQ1Sf^O1Q1Sp+01DO1O2O2S>6O2O2S>7O2Q2aQ>7Q=wO2O2S>8g01CdS>9Q>4Q>5Q2^Q2_Q:`Q2[f0pB0127Q1SfZO1O1S>:Q4LQ4MQ2[f0pB0127Q<RQ1Sf^O1Q1Sp+01DO1O2S>;O1S><O2S>=O2S>>O2Q2aQ>>Q4LQ4MQ2[f0pB0127Q1Sp+01DO1O1O2S>?O2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q<NQ2_Q2_Q<OQ>0Q>>Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q2[Q2[Q1;Q2[Q=6Q2[Q2[Q=7Q:`f1f0O2O4O2pB0135pB012[S>@Q1SfZO1Q>:Q1;Q2[Q>:O2Q13Q2[Q1SfZO1Q>:O3eQ=~Q>=Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ2[Q2[Q1;Q2[Q=6Q2[Q2[Q=7Q4Lf1f0O2O4O2pB0135pB012[S>AQ4MQ4MQ1;Q2[Q4MO2S>BQ=}Q><Q5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQ=|Q>;Q2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<Sf^Q1Sf^O1Q:up+01DQ1Sp+01DO1Q3aOBS>CO<OBOBS>DO<Q2gQ2[Q2[Q2aQ2[f0pB0127Q2aQ2[Q2[Q<MQ2af1f0O2O1pB0126pB0127S>EQ>0Q>>Q>DQ=wQ>?Q1;Q2[Q>?O2Q13Q2[Q=wQ>?O3eO<O6f1O4S>FQ>8Q2bQ13Q2[Q:`Q1Sf[O1Q>3O2S>GQ1Sp+01AO1O3Q13Q2[Q:`Q1Sf[O1Q4LQ4MQ<JQ2_Q<KQ1Sf_O1Q1Sp+01EO1O2O2O2O2Q1Sp+01AO1O3S>HQ2gQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=5Q>GQ:`Q2[f0pB0127Q1Sf[O1O1S>IQ4LQ4MQ2[f0pB0127Q<RQ1Sf_O1Q1Sp+01EO1O2S>JO1S>KO2S>LO2Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1Sf[O1Q>IQ1;Q2[Q>IO2Q13Q2[Q1Sf[O1Q>IO3eQ>3Q>LQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQ>2Q>KQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQ>1Q>JQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<Sf_Q1Sf_O1Q;Fp+01EQ1Sp+01EO1Q3dOBO<OBOBQ1Sp+01AO1Q2[f0pB0127Q1Sp+01AO1O1S>MQ1;Q2[Q>MO2Q13Q2[Q1Sp+01AO1Q>MO3eO<f1O4S>NQ>HQ2bQ1Np+01Ff`O2Q2aQ1Sp+01FO1Q1Sf`O1O2S>OQ2gQ11Q2[Q1NQ1SQ2aQ2np+01FQ1Sp+01FO1Q2jf`Q1Sf`O1Q9~O<f6O4S>PQ>OQ2bQ19Q7?O1Q19Q7@O1S>QQ2fQ7?Q7@Q7BO3f8O4S>RQ>QQ2bQ1Dp+01HfbO2Q2^Q1Sp+01HO1Q1SfbO1O2S>SQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01HQ1Sp+01HO1Q4SfbQ1SfbO1Q8KO<f<O4S>TQ>SQ2bQ19Q13Q11p+01Wp+01VO3S>UO1Q19Q13Q2[Q1Sp+01WO1Q1Sp+01VO1O3S>VO1S>WQ2fQ>UQ>VQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01WQ1Sp+01WO1Q85p+01VQ1Sp+01VO1Q1;Q2[Q1Sp+01VO1O2S>XO<O3p+01PO4S>YQ>WQ2bQ1Nf`Q53O2Q2aQ1Sf`O1Q54O2S>ZQ2gQ11Q2[Q1NQ1SQ2aQ2nf`Q1Sf`O1Q9~Q53Q54Q1;Q2[Q54O2O<fDO4S>[Q>ZQ2bQ1DQ1HfaQ1EQ1FO1O2S>\Q1HQ1Ip+01[feO2S>]Q1Mp+01[feO2S>^O2S>_O2Q2^Q2sQ1SfaO1Q2tQ2uO1O2S>`Q2sQ1SQ>]O1S>aQ1SQ>^O1S>bO2S>cO2S>dQ2gQ11Q2[Q1DQ1SQ2^Q2{Q>\Q>`Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~faQ1SfaO1Q7AQ1EQ1FO1Q2tQ2uO1Q31OBQ>_Q>cQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q>]Q>aQ1;Q2[Q>aO2S>eQ>^Q>bQ1;Q2[Q>bO2OBO<fIO4S>fQ>dQ2bQ1DQ1Ip+01\ffO2S>gfbO2Q2^Q1SQ>gO1S>hQ1SfbO1O2S>iQ2gQ11Q2[Q1DQ1SQ2^Q2{Q>gQ>hQ1;Q2[Q>hO2S>jfbQ1SfbO1Q8KO<fNO4S>kQ>iQ2bQ13Q11fcQ1HQ1Ip+01]fgO2S>lQ58O2S>mO3Q13Q2[Q1SfcO1Q2sQ1SQ>lO1S>nQ59O2S>oO3S>pQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfcQ1SfcO1Q1;Q2[Q1SfcO1O2S>qQ>mQ>oQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q>lQ>nQ1;Q2[Q>nO2Q58Q59Q1;Q2[Q59O2OBO<fSO4S>rQ>pQ2bQ1Dfhp+01]O2Q2^Q1SfhO1Q1Sp+01]O1O2S>sQ2gQ11Q2[Q1DQ1SQ2^Q2{fhQ1SfhO1Q7gp+01]Q1Sp+01]O1Q5}O<fXO4S>tQ>sQ2bQ1DQ1EQ1FO1fiO2Q2^Q2tQ2uO1Q1SfiO1O2S>uQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31fiQ1SfiO1Q8hO<f]O4S>vQ>uQ2bQ1Np+01LQ1OQ1Pp+01PO2S>wO2Q2aQ1Sp+01LO1Q1SQ>wO1S>xO2S>yQ2gQ11Q2[Q1NQ1SQ2aQ2np+01LQ1Sp+01LO1Q:KQ>wQ>xQ1;Q2[Q>xO2O<foO4S>zQ>yQ2bQ1DQ1Hp+01MQ1EQ1FO1O2S>{Q7]O2Q2^Q2sQ1Sp+01MO1Q2tQ2uO1O2S>|Q7aO2S>}Q2gQ11Q2[Q1DQ1SQ2^Q2{Q>{Q>|Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01MQ1Sp+01MO1Q3BQ1EQ1FO1Q2tQ2uO1Q31OBQ7]Q7aQ7eO<ftO4S>~Q>}Q2bQ1DQ8[p+01NO2Q2^Q8\Q1Sp+01NO1O2S?0Q2gQ11Q2[Q1DQ1SQ2^Q2{Q8[Q8\Q8^p+01NQ1Sp+01NO1Q4gO<fyO4S?1Q?0Q2bQ13Q11p+01OQ1HQ8`Q:PO2S?2O3Q13Q2[Q1Sp+01OO1Q2sQ8dQ:QO2S?3O3S?4Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01OQ1Sp+01OO1Q7kQ?2Q?3Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q8`Q8dQ8jQ:PQ:QQ1;Q2[Q:QO2OBO<f~O4S?5Q?4Q2bQ1Dp+01Tp+01cO2Q2^Q1Sp+01TO1Q1Sp+01cO1O2S?6Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01TQ1Sp+01TO1Q4~p+01cQ1Sp+01cO1Q1;Q2[Q1Sp+01cO1O2S?7O<p+01DO4S?8Q?6Q2bQ1DQ1EQ1FO1p+01UO2Q2^Q2tQ2uO1Q1Sp+01UO1O2S?9Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01UQ1Sp+01UO1Q:0O<p+01IO4S?:Q?9Q3eQ7zO1S?;Q2^Q2_Q7}O2S?<Q3ep+01eO1Q8@Q3ep+01eO1Q8@Q3eQ5FO1S?=Q2^Q2_Q5GO2S?>Q3eQ1OQ1Pp+01ZO2S??O1S?@Q2^Q2_Q1SQ??O1S?AO2S?BQ3eQ1Kp+01kp+01ip+01[O3S?CO1S?DQ2^Q2_Q1SQ?CO1S?EO2S?FQ3eQ1Kp+01lp+01ifvO3S?GO1S?HQ2^Q2_Q1SQ?GO1O2S?IQ3ep+01YO1Q:VQ3eQ1Mp+01nfxO2S?JO1S?KQ2^Q2_Q1SQ?JO1O2S?LQ3eQ1Mp+01op+01_O2S?MO1S?NQ2^Q2_Q1SQ?MO1O2S?OQ3efvO1Q2^Q2_Q1SfvO1O2S?PQ3ep+01aO1Q;kQ3ep+021O1Q2^Q2_Q1Sp+021O1O2S?QQ3ef}O1Q=uQ3eQ1Ip+024f~O2S?RO1S?SQ2^Q2_Q1SQ?RO1O2S?TQ<UQ2_Q<KQ1Sp+01@O1Q1Sp+01eO1O2S?UO2S?VQ<XQ1AQ2aQ2_Q?UO2Q13Q2[Q<JQ2_Q?UO2S?WQ?UO3O2Q1AQ2^Q?UQ2_O2Q13Q2[Q?WQ2_O3O2O2S?XQ<JQ2_Q<KQ1Sp+01AO1Q1Sp+01fO1O2O2S?YQ2[Q5AQ4Mf0O2S?ZQ5BQ7;Q2aQ2_Q4LQ4Mf2O2O2pB1000pB1000S?[Q5CQ5DQ5EQ4Mf3f1O3pB0000pB012XS?\Q5CQ5DQ2^Q2_Q4LQ4Mf3O2O2pB1000pB112XS?]Q5AQ4MQ1Sp+01DO1O2S?^Q5BQ2^Q2_Q1Sp+01EO1O2S?_Q2aQ2_Q4LQ4MQ1Sp+01FO1O2O2pB1000pB1000S?`Q5CQ5DQ5EQ4MQ1Sp+01GO1f1O3pB0000pB012XS?aQ5CQ5DQ2^Q2_Q5SO2pB1000pB112XS?bQ5AQ4MQ1Sp+01kO1O2S?cQ5BQ2^Q2_Q1Sp+01lO1O2S?dQ2aQ2_Q4LQ4MQ1Sp+01mO1O2O2pB1000pB1000S?eQ5CQ5DQ5EQ4MQ1Sp+01nO1f1O3pB0000pB012XS?fQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01nO1O2O2pB1000pB112XS?gQ<IpB212ZpB212}pB212~pB2132pB2133pB2136pB2137pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134i3:5Hfir0pB213:i3;3Hd0pB213;Q7>Q2^Q2_Q=}O2Q2^Q2_Q>6O2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q<NQ2_Q2_Q<OQ=}Q>6Q5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQ=|Q>6Q>CO<O<Q>FQ>8Q>NQ>HQ>PQ>OQ>RQ>QQ>TQ>SQ>YQ>WQ>[Q>ZQ>fQ>dQ>kQ>iQ>rQ>pQ>tQ>sQ>vQ>uQ>zQ>yQ>~Q>}Q?1Q?0Q?5Q?4Q?8Q?6Q?:Q?9Q?;Q?<Q3ep+01eO1Q8@Q3ep+01eO1Q8@Q?=Q?>Q?@Q?BQ?DQ?FQ?HQ?IQ3ep+01YO1Q:VQ?KQ?LQ?NQ?OQ3efvO1Q?PQ3ep+01aO1Q;kQ3ep+021O1Q?QQ3ef}O1Q=uQ?SQ?TQ?VQ?XQ?YQ2[Q?ZQ?[Q?\Q?]Q?^Q?`Q?aQ?bQ?cQ?eQ?fQ?gp-0Q2[Q2[Q2[Q<qQ10Q3wO1Q3xQ2[Q3xQ2[Q3xQ2[Q8Df3Q3{Q2[O1O4f3Q3{Q2[O1O4f1Q<rO4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q<tQ2[Q49Q2[Q4?Q74O1S?hO2S?iQ<vO3S?jO4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77Q?jO4Q4;O7O7Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q?jQ48Q47O4Q4;O7Q<xO7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<yQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48Q?iO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q:XQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q<vQ77Q?iO4Q4;O7O6Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q<vQ4>Q?iO4Q4;O7Q4=Q42O1Q4<O8O8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012tpB012lQ<}f0Q<~Q1Sp+01IO1Q1Sp+01nO1f7f8fHfNfVfWO9pB212=pB212ZpB212}pB212~pB2132pB2133pB2136pB2137pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;O4O4O3Q1Sp+01@O1f0O6Q2aQ1SfZO1Q=yQ=~Q2sQ1Sp+01@O1Q2tQ2uO1O2O2O2Q5LQ2[Q=yQ>3Q2sQ1Sp+01AO1Q2tQ2uO1O2O2Q2[Q2aQ1Sf\O1f0O2pB0125f0Q1Sg01DMS?kQ1OQ1PQ>1O2Q1Hp+01AQ1EQ1FO1O2O2O1S?lg01DdQ>1p+01AO2O6Q2aQ1Sf[O1Q?lO2Q11Q11Q1AQ1Nf1f0O2Q2aQ1Sf2O1Q1Sf1O1O2S?mpB1000Q2aQ1Sf1O1Q1Sf0O1O2Q1Nf2f1O2pB1000S?nQ?mQ1Nf3f2O2pB1000Q2nf1f0O2f0n2001000000120000000pB0135pB012[Q11Q11Q?npB1135pB112[f0f]Q?kQ1OQ1PQ:afap+01GO2O2Q1Hp+01CQ1EQ1FO1O2O2S?of1O3Q1Nf]Q?oO2Q7>Q13Q11Q1HQ1Ep+01HO1Q:afbQ1Ep+01HO1O2S?pO2S?qfbO3S?rQ13Q2[Q2sQ2sQ1Sp+01HO1Q2tQ2uO1O2S?sQ<JQ2_Q<KQ1SfbO1Q?sO2O2S?tO2S?uQ1SfbO1O3Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hQ?qQ?uQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q1Ep+01HO1Q?sQ5pQ11Q11Q2[Q2[Q1EQ1SQ1SQ5nQ5qp+01HQ1Sp+01HO1Q4SO<S?vQ?pQ?tQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfbQ1SfbO1Q8KQ1Ep+01HO1Q?sQ?vOBOBfbQ1SfbO1Q8KO<Q2bQ1Nf^Q?kQ1OQ1PQ:afbp+01HO2O2S?wQ1Hp+01DQ1EQ1FO1O2S?xO2S?yO2Q2aQ1Sf^O1Q=yQ1SQ?wO1S?zQ2sQ1Sp+01DO1Q2tQ2uO1O2S?{O2S?|O2S?}Q2gQ11Q2[Q1NQ1SQ2aQ2nf^Q1Sf^O1Q:uQ?yQ?|Q2|Q11Q11Q11Q2[Q2[Q2[g01FHS?~Q1SQ1SQ1SQ=yg01FhS@0Q?wQ?zQ1;Q2[Q?zO2Q?xQ?{Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01DQ1Sp+01DO1Q3aQ1EQ1FO1Q2tQ2uO1Q31OBOBO<f0O4Q?}Q2bQ1AQ2^Q2_Q:`Q1Sf_O1Q4LQ4MQ1SQ:afcp+01IO2S@1O1S@2O2S@3O2S@4O2S@5Q2aQ@4Q4LQ4MQ1Sp+01IO1O2S@6O2S@7O2Q1AQ2^Q2_Q:`Q1Sf_O1Q4LQ4MQ<JQ2_Q<KQ1SfcO1Q1Sp+01IO1O2O2O2O2S@8O2Q2aQ@8Q@6O2O2S@9Q>9Q@5Q@7Q2^Q2_Q:`Q2[f0pB0127Q1Sf_O1O1S@:Q4LQ4MQ2[f0pB0127Q<RQ1SfcO1Q1Sp+01IO1O2S@;O1S@<O2S@=O2S@>O2Q2aQ@>Q4LQ4MQ2[f0pB0127Q1Sp+01IO1O1S@?O2S@@O2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q<NQ2_Q2_Q<OQ@4Q@>Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1Sf_O1Q@:Q1;Q2[Q@:O2Q13Q2[Q1Sf_O1Q@:O3eQ@3Q@=Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQ@2Q@<Q5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQ@1Q@;Q2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfcQ1SfcO1Q>qp+01IQ1Sp+01IO1Q;YOBO<OBOBS@AO<Q2gQ2[Q2[Q2aQ2[f0pB0127Q2aQ>EQ@4Q@>Q@AQ@6Q@@Q1;Q2[Q@@O2Q13Q2[Q@6Q@@O3eO<O6f6O4Q@9Q2bQ13Q2[Q:`Q1Sf`O1Q4LQ4MQ1SQ:afdp+01JO2S@BO1S@CO2S@DO2S@EQ1Sp+01FO1O3Q13Q2[Q:`Q1Sf`O1Q4LQ4MQ<JQ2_Q<KQ1SfdO1Q1Sp+01JO1O2O2S@FO2O2Q1Sp+01FO1O3S@GQ2gQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=5Q@EQ:`Q2[f0pB0127Q1Sf`O1O1S@HQ4LQ4MQ2[f0pB0127Q<RQ1SfdO1Q1Sp+01JO1O2S@IO1S@JO2S@KO2Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1Sf`O1Q@HQ1;Q2[Q@HO2Q13Q2[Q1Sf`O1Q@HO3eQ@DQ@KQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQ@CQ@JQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQ@BQ@IQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfdQ1SfdO1Q;Jp+01JQ1Sp+01JO1Q;^OBS@LO<OBOBQ1Sp+01FO1Q2[f0pB0127Q1Sp+01FO1O1S@MQ1;Q2[Q@MO2Q13Q2[Q1Sp+01FO1Q@MO3eO<f6O4Q@GQ2bQ1Np+01KfeO2Q2aQ1Sp+01KO1Q1SfeO1O2S@NQ2gQ11Q2[Q1NQ1SQ2aQ2np+01KQ1Sp+01KO1Q7DfeQ1SfeO1Q7SO<f;O4Q@NQ2bQ19Q13Q11p+01LffO3S@OO1Q19Q13Q2[Q1Sp+01LO1Q1SffO1O3S@PO1S@QQ2fQ@OQ@PQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01LQ1Sp+01LO1Q:KffQ1SffO1Q7YO<O3f=O4Q@QQ2bQ1Dp+01MfgO2Q2^Q1Sp+01MO1Q1SfgO1O2S@RQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01MQ1Sp+01MO1Q3BfgQ1SfgO1Q7cO<fAO4Q@RQ8QQ8OQ2bQ1NfeQ1OQ1PfiO2S@SO2Q2aQ1SfeO1Q1SQ@SO1S@TO2S@UQ2gQ11Q2[Q1NQ1SQ2aQ2nfeQ1SfeO1Q7SQ@SQ@TQ1;Q2[Q@TO2O<fIO4Q@UQ2bQ1DQ1HffQ1EQ1FO1O2S@VQ1HQ1Ip+01`fjO2S@WQ1Mp+01`fjO2S@XO2S@YO2Q2^Q2sQ1SffO1Q2tQ2uO1O2S@ZQ2sQ1SQ@WO1S@[Q1SQ@XO1S@\O2S@]O2S@^Q2gQ11Q2[Q1DQ1SQ2^Q2{Q@VQ@ZQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~ffQ1SffO1Q7YQ1EQ1FO1Q2tQ2uO1Q31OBQ@YQ@]Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q@WQ@[Q1;Q2[Q@[O2Q@XQ@\Q1;Q2[Q@\O2OBO<fNO4Q@^Q2bQ1DQ1Ip+01afkO2S@_fgO2Q2^Q1SQ@_O1S@`Q1SfgO1O2S@aQ2gQ11Q2[Q1DQ1SQ2^Q2{Q@_Q@`Q1;Q2[Q@`O2fgQ1SfgO1Q7cO<fSO4Q@aQ2bQ13Q11fhQ1HQ1Ip+01bflO2S@bQ1Kp+01bp+01_flO3S@cO2S@dO3Q13Q2[Q1SfhO1Q2sQ1SQ@bO1S@eQ1SQ@cO1S@fO2S@gO3S@hQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfhQ1SfhO1Q7gQ@dQ@gQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q@bQ@eQ1;Q2[Q@eO2Q@cQ@fQ1;Q2[Q@fO2OBO<fXO4Q@hQ2bQ1Dfmp+01bO2Q2^Q1SfmO1Q1Sp+01bO1O2S@iQ2gQ11Q2[Q1DQ1SQ2^Q2{fmQ1SfmO1Q1;Q2[Q1SfmO1O2S@jp+01bQ1Sp+01bO1Q1;Q2[Q1Sp+01bO1O2S@kO<f]O4Q@iQ2bQ1DQ1EQ1FO1fnO2Q2^Q2tQ2uO1Q1SfnO1O2S@lQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31fnQ1SfnO1Q1;Q2[Q1SfnO1O2S@mO<fbO4Q@lQ8rQ8qQ8zQ8yQ8~Q8}Q97Q96Q99Q98Q9;Q9:Q9=Q9?Q3ep+01jO1Q6mQ3ep+01jO1Q6mQ3eQ2\O1Q2^Q2_Q2]O2Q3eQ1OQ1PQ:afyp+01_O2O2S@nO1Q2^Q2_Q1SQ@nO1O2Q3eQ1OQ1Pp+01`O2S@oO1Q2^Q2_Q1SQ@oO1O2Q3eQ1Kp+021p+01op+01aO3S@pO1Q2^Q2_Q1SQ@pO1O2Q3eQ1Kp+022p+01of|O3S@qO1Q2^Q2_Q1SQ@qO1O2Q3ep+01_O1Q2^Q2_Q1Sp+01_O1O2Q3eQ1Mp+024f~O2S@rO1Q2^Q2_Q1SQ@rO1O2Q3eQ1Mp+025p+01eO2S@sO1Q2^Q2_Q1SQ@sO1O2Q3ef|O1Q2^Q2_Q1Sf|O1O2Q3ep+01gO1Q9IQ3ep+027O1Q6iQ3ep+01DO1Q2^Q2_Q1Sp+01DO1O2Q3eQ1Ip+02:p+01EO2S@tO1Q2^Q2_Q1SQ@tO1O2Q<UQ2_Q<KQ1Sp+01FO1Q2sQ1Sp+01kO1Q2tQ2uO1O2O2S@uO2Q<XQ1AQ2aQ2_Q@uO2Q13Q2[Q<JQ2_Q@uO2S@vQ@uO3O2Q1AQ2^Q@uQ2_O2Q13Q2[Q@vQ2_O3O2O2Q<JQ2_Q<KQ1Sp+01GO1Q2sQ1Sp+01lO1Q2tQ2uO1O2O2O2Q2[Q<UQ2_Q<KQ1Sp+01HO1Q1Sp+01mO1O2S@wO2Q<XQ1AQ2aQ2_Q@wO2Q13Q2[Q<JQ2_Q@wO2S@xQ@wO3O2Q1AQ2^Q@wQ2_O2Q13Q2[Q@xQ2_O3O2O2Q<JQ2_Q<KQ1Sp+01IO1Q1Sp+01nO1O2O2Q2[Q?ZQ?[Q?\Q?]Q5AQ4MQ1Sp+01LO1O2Q5BQ2^Q2_Q1Sp+01MO1O2Q2aQ2_Q4LQ4MQ1Sp+01NO1O2S@yO2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+01OO1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01OO1O2O2pB1000pB112XQ5AQ4MQ1Sp+023O1O2Q5BQ9GQ2aQ2_Q4LQ4MQ1Sp+025O1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+026O1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q6rO2pB1000pB112Xp-0Q2[Q2[Q2[Q2[Q5gQ3wQ=8Q5gQ3wQ6sQ6tQ2[Q8BQ6tQ2[Q<nQ6{O3S@zO3Q6|O2Q5gQ3wQ6sQ6tQ2[Q6uQ2[Q1EQ<mO1S@{O2S@|Q<oO3Q6|O2Q3vQ3wO1O3O3O3Q10Q3wO1Q3xQ2[Q3zf1Q3xQ2[Q3xQ2[Q3{Q2[O1f4Q3xQ2[Q9Vf4Q3{Q2[O1O4O4f3Q3{Q2[O1O4O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q<tQ2[Q9WQ4:O3S@}O4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q49Q2[Q6~Q9XO1O2S@~Q77Q@}O4Q4;O7O7Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q@}Q48Q47O4Q4;O7Q=:O7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q<tQ2[Q9WQ78Q2[Q4:Q73O3SA0O3SA1O4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4@Q77QA1O4Q4;O7O7Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QA1Q48Q47O4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4@Q77Q47O4Q4;O7O7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q=<Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q=;Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q:XQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77Q9WO4Q4;O7O6Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q4>Q9WO4Q4;O7Q4=Q42O1Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q78Q2[QA0Q4@O3Q77Q9WO4Q4;O7O8O8O8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012lp-0Q2[Q2[Q2[Q2[Q<XQ1AQ2aQ2_Q<Kf2f0O2SA2O2Q13Q2[f3QA2O3O2Q1AQ2^QA2Q2_O2f4O2O2Q<XQ1AQ2aQ2_Q<Kf3Q2sf1Q2tQ2uO1O2O2SA3O2Q13Q2[f2QA3O3O2Q1AQ2^QA3Q2_O2Q13Q2[f2Q2_O3O2O2Q8FQ2^Q2tQ2uO1f5O2Q13Q2[f4f6O3Q1VpB1000Q2af5f7O2Q13Q2[Q2sQ2sf6Q2tQ2uO1O2SA4f7O2f8O3pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112lf0Q<~f7Q1Sp+01QO1f9Q1Sp+026O1f8f:fKfQfYfZO;pB212=pB212~pB2132pB2133pB2136i3<7__sat21pB213<i3=7__sat22pB213=i3>3z16pB213>i3?3H16pB213?i3@3z15pB213@i3A3H15pB213Ai3B6cstr14pB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;i3C4Hub0pB213CO4Q?rQ13Q11Q1HQ1Ep+01IO1Q:afcQ1Ep+01IO1O2SA5O2fcO3g01GKSA6Q11Q11p-0pB1000Q1Dg01HFSA7Q11p-0Q13Q11O1g01Hmp-0p-0p-0g01IKO4O4Q1Dg01IiQ11Q1Dg01JcQ11Q1Dg01KYSA8O3O3Q?kQ1OQ1PQ:afdQ1Ep+01JO1O2SA9O2SA:Q1Ip+01ZQ1Ep+01JO1O2O2SA;g01LAQ11Q1Dg01M4SA<Q11Q1Dg01MjQ11Q1DQA8O3O3QA;O4Q=QQ1Ip+01ZQ1HQ1Ep+01JO1QA9O2SA=O2QA6Q10Q11O1Q11Q11pB112qQ13Q10Q11O1O1SA>QA7Q11Q11Q13Q11O1Q13Q11O1O4SA?Q1Ig01N_Q10Q11O1Q11Q11pB112qpB1000SA@QA7Q10Q11O1Q11Q11pB112qQA>QA?O4SAAQA<QA@QAAg01OLSABQ10Q11O1Q11Q11pB112qQA?QABQ11Q11Q13Q11O1g01PCQ11O1O4O4O3Q1IO4p+01Zg01Q2Q10Q11O1p+01ZO2fdQA=g01Q^Q11Q13Q11O1g01RIQ11O1QA=fdf0O6O;O;i3D5lemmapB013Df0g01S8p+01YQ1Ep+01IO1QA5O3O2pB212sQ1DQ?kQ1OQ1PQ?pO2Q1Ip+01XQ1Ep+01HO1O2O2Q;:O2Q5LQ11Q1Ip+01YQ1Ep+01IO1O2Q11Q1DQ?kQA:f0O2Q=QO2pB012[f0Q?kQ1PQ:8O2SACg01TXp+01Yp+01IO2O6Q1DQ?kQ1OQ1PQA5O2QACO2Q;?O2Q7>Q13Q11Q1EQA9O1SADQ@BO3SAEQ13Q2[Q2sQ<JQ2_Q<KQ1SfdO1Q=_O2O2SAFQ2tQ2uO1O2SAGQ@FO3Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hQADQAGQ5pQ11Q11Q2[Q2[Q1EQ1SQ1SQ5nQ5qQA9QAFQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfdQ1SfdO1Q;JQ1Ep+01JO1Q=_Q5pQ11Q11Q2[Q2[Q1EQ1SQ1SQ5nQ5qp+01JQ1Sp+01JO1Q;^O<OBO<Q@BQ@FQ@LO<Q2bQ1DQ?kQA:Q?kQ1PQ1HQ:>Q1Mp+01Zp+01JO2SAHO2SAIO2SAJO2SAKQ=QO2Q2^Q=yQ1SQA:O1SALQ=yQ4MQ2sQ:?Q1SQAHO1SAMO2SANO2SAOO2SAPQ=SO2SAQQ2gQ11Q2[Q1DQ1SQ2^Q2{QAKQAPQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QA:QALQ1;Q2[QALO2QAJQAOQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0Q1PQ4MQ>BQAIQANQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q:>Q:?Q:AQAHQAMQ1;Q2[QAMO2OBOBOBQ=QQ=SQ=VO<f0O4QAQQ2bQ1NfaQ?kQ1OQ1PQ:afep+01KO2SARO2SASQ1Hp+01GQ1EQ1FO1O2SATO2SAUO2Q2aQ1SfaO1Q=yQ1SQASO1SAVQ2sQ1Sp+01GO1Q2tQ2uO1O2SAWO2SAXO2SAYQ2gQ11Q2[Q1NQ1SQ2aQ2nfaQ1SfaO1Q7AQAUQAXQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QASQAVQ1;Q2[QAVO2SAZQATQAWQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01GQ1Sp+01GO1Q2iQ1EQ1FO1Q2tQ2uO1Q31OBSA[OBO<f3O4QAYQ2bQ1AQ2^Q2_Q:`Q1SfbO1Q4LQ4MQ1SQ:affp+01LO2SA\O1SA]O2SA^O2SA_O2SA`Q2aQA_Q4LQ4MQ1Sp+01LO1O2SAaO2SAbO2Q1AQ2^Q2_Q:`Q1SfbO1Q4LQ4MQ<JQ2_Q<KQ1SffO1Q1Sp+01LO1O2O2O2O2SAcO2Q2aQAcQAaO2O2SAdQ>9QA`QAbQ2^Q2_Q:`Q2[f0pB0127Q1SfbO1O1SAeQ4LQ4MQ2[f0pB0127Q<RQ1SffO1Q1Sp+01LO1O2SAfO1SAgO2SAhO2SAiO2Q2aQAiQ4LQ4MQ2[f0pB0127Q1Sp+01LO1O1O2SAjO2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q<NQ2_Q2_Q<OQA_QAiQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1SfbO1QAeQ1;Q2[QAeO2Q13Q2[Q1SfbO1QAeO3eQA^QAhQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQA]QAgQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQA\QAfQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SffQ1SffO1Q7Yp+01LQ1Sp+01LO1Q:KOBO<OBOBSAkO<Q2gQ2[Q2[Q2aQ2[f0pB0127Q2aQ>EQA_QAiQAkQAaQAjQ1;Q2[QAjO2Q13Q2[QAaQAjO3eO<O6f9O4QAdQ2bQ13Q2[Q:`Q1SfcO1Q4LQ4MQ1SQ:afgp+01MO2SAlO1SAmO2SAnO2SAoQ1Sp+01IO1O3Q13Q2[Q:`Q1SfcO1Q4LQ4MQ<JQ2_Q<KQ1SfgO1Q1Sp+01MO1O2O2O2O2SApQ1Sp+01IO1O3SAqQ2gQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=5QAoQ:`Q2[f0pB0127Q1SfcO1O1SArQ4LQ4MQ2[f0pB0127Q<RQ1SfgO1Q1Sp+01MO1O2SAsO1SAtO2SAuO2SAvQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1SfcO1QArQ1;Q2[QArO2Q13Q2[Q1SfcO1QArO3eQAnQAuQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQAmQAtQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQAlQAsQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfgQ1SfgO1Q7cp+01MQ1Sp+01MO1Q3BOBO<OBOBSAwQ1Sp+01IO1Q@?Q1;Q2[Q@?O2Q13Q2[Q1Sp+01IO1Q@?O3eO<f9O4QAqQ2bQ1Np+01NfhO2Q2aQ1Sp+01NO1Q1SfhO1O2SAxQ2gQ11Q2[Q1NQ1SQ2aQ2np+01NQ1Sp+01NO1Q4gfhQ1SfhO1Q7gO<f>O4QAxQ2bQ19Q13Q11p+01OfiO3SAyO1Q19Q13Q2[Q1Sp+01OO1Q1SfiO1O3SAzO1SA{Q2fQAyQAzQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01OQ1Sp+01OO1Q7kfiQ1SfiO1Q8hO<O3f@O4QA{Q2bQ1Dp+01PfjO2Q2^Q1Sp+01PO1Q1SfjO1O2SA|Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01PQ1Sp+01PO1Q7ufjQ1SfjO1Q8nO<fDO4QA|Q2bQ19Q13Q11p+01_p+01^O3SA}O1Q19Q13Q2[Q1Sp+01_O1Q1Sp+01^O1O3SA~O1SB0Q2fQA}QA~Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01_Q1Sp+01_O1Q6Wp+01^Q1Sp+01^O1Q6MO<O3p+01XO4QB0Q2bQ1NfhQ1OQ1PflO2SB1O2Q2aQ1SfhO1Q1SQB1O1SB2O2SB3Q2gQ11Q2[Q1NQ1SQ2aQ2nfhQ1SfhO1Q7gQB1QB2Q1;Q2[QB2O2O<fLO4QB3Q2bQ1DQ8_Q1HQ1Ip+01cfmO2SB4Q1Mp+01cfmO2SB5O2SB6O2Q2^Q8cQ2sQ1SQB4O1SB7Q1SQB5O1SB8O2SB9O2SB:Q2gQ11Q2[Q1DQ1SQ2^Q2{Q8_Q8cQ8iQB6QB9Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QB4QB7Q1;Q2[QB7O2QB5QB8Q1;Q2[QB8O2OBO<fQO4QB:Q2bQ1DQ3tfjO2Q2^Q3uQ1SfjO1O2SB;Q2gQ11Q2[Q1DQ1SQ2^Q2{Q3tQ3uQ1;Q2[Q3uO2SB<fjQ1SfjO1Q8nO<fVO4QB;Q2bQ13Q11fkQ1HQ5?Q1Kp+01ep+01bfoO3SB=O2SB>O3Q13Q2[Q1SfkO1Q2sQ5@Q1SQB=O1SB?O2SB@O3SBAQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfkQ1SfkO1Q1;Q2[Q1SfkO1O2SBBQB>QB@Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q5?Q5@Q1;Q2[Q5@O2SBCQB=QB?Q1;Q2[QB?O2OBO<f[O4QBAQ2bQ1Dfpp+01eO2Q2^Q1SfpO1Q1Sp+01eO1O2SBDQ2gQ11Q2[Q1DQ1SQ2^Q2{fpQ1SfpO1Q1;Q2[Q1SfpO1O2p+01eQ1Sp+01eO1Q1;Q2[Q1Sp+01eO1O2O<f`O4QBDQ2bQ1DQ1EQ1FO1fqO2Q2^Q2tQ2uO1Q1SfqO1O2SBEQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31fqQ1SfqO1Q1;Q2[Q1SfqO1O2SBFO<feO4QBEQ2bQ1Np+01TQ1OQ1Pp+01XO2SBGO2Q2aQ1Sp+01TO1Q1SQBGO1SBHO2SBIQ2gQ11Q2[Q1NQ1SQ2aQ2np+01TQ1Sp+01TO1Q4~QBGQBHQ1;Q2[QBHO2O<fwO4QBIQ2bQ1DQ1Hp+01UQ1EQ1FO1O2SBJQ1HQ88Q1Mp+01ip+01YO2SBKO2SBLO2Q2^Q2sQ1Sp+01UO1Q2tQ2uO1O2SBMQ2sQ89Q1SQBKO1SBNO2SBOO2SBPQ2gQ11Q2[Q1DQ1SQ2^Q2{QBJQBMQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01UQ1Sp+01UO1Q:0Q1EQ1FO1Q2tQ2uO1Q31OBQBLQBOQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q88Q89Q1;Q2[Q89O2QBKQBNQ1;Q2[QBNO2OBO<f|O4QBPQ2bQ1DQ1Ip+01jp+01ZO2SBQp+01VO2Q2^Q1SQBQO1SBRQ1Sp+01VO1O2SBSQ2gQ11Q2[Q1DQ1SQ2^Q2{QBQQBRQ1;Q2[QBRO2SBTp+01VQ1Sp+01VO1Q>XO<p+01BO4QBSQ2bQ13Q11p+01WQ1HQ9<Q?CO2SBUO3Q13Q2[Q1Sp+01WO1Q2sQ9>Q?EO2SBVO3SBWQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01WQ1Sp+01WO1Q85QBUQBVQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q9<Q9>Q1;Q2[Q9>O2SBXQ?CQ?EQ1;Q2[Q?EO2OBO<p+01GO4QBWQ2bQ1Dp+01\p+01kO2Q2^Q1Sp+01\O1Q1Sp+01kO1O2SBYQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01\Q1Sp+01\O1Q5zp+01kQ1Sp+01kO1Q1;Q2[Q1Sp+01kO1O2O<p+01LO4QBYQ2bQ1DQ1EQ1FO1p+01]O2Q2^Q2tQ2uO1Q1Sp+01]O1O2SBZQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01]Q1Sp+01]O1Q5}O<p+01QO4QBZQ3eQ60O1Q2^Q2_Q63O2Q3ep+01mO1Q<0Q3ep+01mO1Q<0Q3eQ1OQ1Pf{O2SB[O1Q2^Q2_Q1SQB[O1O2Q3eQ1OQ1PQ<5O2SB\O1Q2^Q2_Q1SQB\O1O2Q3eQ1OQ1Pp+01cO2SB]O1Q2^Q2_Q1SQB]O1O2Q3eQ1Kp+024p+022p+01dO3SB^O1Q2^Q2_Q1SQB^O1O2Q3eQ1Kp+025p+022p+01@O3SB_O1Q2^Q2_Q1SQB_O1O2Q3eQ1OQ1PQ:ap+01AQ1Ep+01fO1O2O2SB`O1Q2^Q2_Q1SQB`O1O2Q3ep+01cO1Q2^Q2_Q1Sp+01cO1O2Q3eQ1Mp+028p+01CO2SBaO1Q2^Q2_Q1SQBaO1O2Q3eQ1Mp+029p+01iO2SBbO1Q2^Q2_Q1SQBbO1O2Q3ep+01AO1Q<eQ3ep+01kO1Q2^Q2_Q1Sp+01kO1O2Q3ep+02;O1Q2^Q2_Q1Sp+02;O1O2Q3ep+01HO1Q6pQ3eQ1Ip+02>p+01IO2SBcO1Q2^Q2_Q1SQBcO1O2Q<UQ2_Q<KQ1Sp+01JO1Q1Sp+01oO1O2SBdO2Q<XQ1AQ2aQ2_QBdO2Q13Q2[Q<JQ2_QBdO2SBeQBdO3O2Q1AQ2^QBdQ2_O2Q13Q2[QBeQ2_O3O2O2Q<JQ2_Q<KQ1Sp+01KO1Q1Sp+020O1O2SBfO2SBgQ2[Q<UQ2_Q<KQ1Sp+01LO1Q2sQ1Sp+021O1Q2tQ2uO1O2O2SBhO2Q<XQ1AQ2aQ2_QBhO2Q13Q2[Q<JQ2_QBhO2SBiQBhO3O2Q1AQ2^QBhQ2_O2Q13Q2[QBiQ2_O3O2O2Q<JQ2_Q<KQ1Sp+01MO1Q2sQ1Sp+022O1Q2tQ2uO1O2O2O2Q2[Q5AQ4Mf2O2Q5BQ=zQ2aQ2_Q4LQ4Mf4O2O2pB1000pB1000Q5CQ5DQ5EQ4Mf5f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4Mf5O2O2pB1000pB112XQ5AQ4MQ1Sp+01PO1O2SBjQ5BQ:SQ2aQ2_Q4LQ4MQ1Sp+01RO1O2SBkO2pB1000pB1000SBlQ5CQ5DQ5EQ4MQ1Sp+01SO1f1O3pB0000pB012XSBmQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+01SO1O2O2pB1000pB112XSBnQ5AQ4MQ1Sp+027O1O2SBoQ5BQ2^Q2_Q1Sp+028O1O2Q2aQ2_Q4LQ4MQ1Sp+029O1O2SBpO2pB1000pB1000SBqQ5CQ5DQ5EQ4MQ1Sp+02:O1f1O3pB0000pB012XSBrQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+02:O1O2SBsO2pB1000pB112XSBtp-0Q2[Q2[Q2[Q2[Q5gQ3wQ6sQ6tQ2[Q6uQ2[Q1EQ@{O1SBuO2SBvQ<pO3Q6|O2Q5gQ3wQ6sQ6tQ2[Q6uQ2[Q1EQBuO1SBwO2Q6tQ2[Q6wQ2[Q6zQBvO3Q@zO3SBxO3Q6|O2Q5gQ3wQ6sQBxQ6|O2Q5gQ3wQ6sQ6tQ2[QBvQ<oO3Q6|O2Q3vQ3wO1O3O3O3O3Q10Q3wO1Q3xQ2[Q3xQ2[Q3{Q2[O1f2Q3xQ2[Q3{Q2[O1f4Q9VO4O4f1Q3xQ2[Q3xQ2[Q3{Q2[O1f4Q8DO4f4Q3{Q2[O1O4O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q<tQ2[Q49Q2[Q4?Q<uO1O2SByQ78Q2[Q49Q2[Q6~Q9ZO1O2SBzQ73O3O3SB{O4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77QB{O4Q4;O7O7Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QB{Q48Q47O4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4:Q77Q47O4Q4;O7O7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q<tQ2[QByQBzO3SB|O4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4@Q77QB|O4Q4;O7O7Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QB|Q48Q47O4Q4;O7Q=:O7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48QBzO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48QByO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q:XQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QBzQ77QByO4Q4;O7O6Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QBzQ4>QByO4Q4;O7Q4=Q42O1Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QA0Q77Q4@O4Q4;O7O8O8O8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012lp-0Q2[Q2[Q2[Q2[Q<XQ1AQ2aQ2_Q<Kf3Q2sf2Q2tQ2uO1O2O2SB}O2Q13Q2[f0QB}O3O2Q1AQ2^QB}Q2_O2Q13Q2[f0Q2_O3O2O2Q<XQ1AQ2aQ2_Q<Kf4f3O2SB~O2Q13Q2[f2QB~O3O2Q1AQ2^QB~Q2_O2f5O2O2Q<{Q9]Q13Q2[f6f7O3Q1VpB1000Q2af7f8O2Q13Q2[QA4f7O3pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112lf0Q13Q2[f9Q2_O3Q1Sp+01UO1Q1Sp+02:O1f9f7f8f:fLfRfZf[O;pB212=pB2132pB2133pB2136pB213<pB213=i3E7__sat23pB213Ei3F3z17pB213Fi3G3H17pB213GpB213>pB213?i3H6cstr15pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213Ci3I6Hmono0pB213IO4QAEQ5LQ11Q1EQ:afeQ1Ep+01KO1O2SC0O1SC1Q11Q13Q11Q1OQ1Pf0O2Q?kQ1PQ1OQ1PQ:affQ1Ep+01LO1O2O2SC2O2O3pB012[Q7>Q13Q11Q?~Q1PQ1OQ1PQC0O2SC3O2SC4Q?kQ1PQC3O2SC5O3Q13Q2[Q=yQ4MQ1SQC3O1SC6O2SC7QC7O3Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hQC4QC7Q2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0Q1PQ4MQ>BQC3QC6Q1;Q2[QC6O2SC8OBSC9QC5QC7QC9O<Q2bQ1DQ?kQC3Q?kQ1PQ1HQ:BQ1Mp+01[p+01KO2SC:O2SC;O2SC<O2SC=Q>]O2Q2^Q=yQC6Q=yQ4MQ2sQ:EQ1SQC:O1SC>O2SC?O2SC@O2SCAQ>aO2SCBQ2gQ11Q2[Q1DQ1SQ2^Q2{QC=QCAQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QC3QC6QC8QC<QC@Q2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0Q1PQ4MQ>BQC;QC?Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q:BQ:EQ:IQC:QC>Q1;Q2[QC>O2OBOBOBQ>]Q>aQ>eO<f1O4QCBQ2bQ1NfbQ?kQ1OQ1PQA\O2SCCQ1Hp+01HQ1EQ1FO1O2SCDO2SCEO2Q2aQ1SfbO1Q=yQ1SQCCO1SCFQ?sO2SCGO2SCHQ2gQ11Q2[Q1NQ1SQ2aQ2nfbQ1SfbO1Q8KQCEQCGQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QCCQCFQ1;Q2[QCFO2QCDQ?sQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01HQ1Sp+01HO1Q4SQ1EQ1FO1Q2tQ2uO1Q31OBOBSCIO<f4O4QCHQ2bQ1AQ2^Q2_QAoO2SCJQ2aQAoQ4LQ4MQ1Sp+01MO1O2SCKO2SCLO2Q1AQ2^Q2_QApO2Q2aQApQCKO2O2SCMQ>9QCJQCLQ2^Q2_QAvO2Q2aQAvQ4LQ4MQ2[f0pB0127Q1Sp+01MO1O1SCNO2SCOO2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q<NQ2_Q2_Q<OQAoQAvQAwO<Q2gQ2[Q2[Q2aQ2[f0pB0127Q2aQ>EQAoQAvQAwQCKQCOQ1;Q2[QCOO2Q13Q2[QCKQCOO3eO<O6f:O4QCMQ2bQ13Q2[Q:`Q1SfdO1Q4LQ4MQ1SQ:afhp+01NO2SCPO1SCQO2SCRO2SCSQ1Sp+01JO1O3Q13Q2[Q:`Q1SfdO1Q4LQ4MQ<JQ2_Q<KQ1SfhO1Q1Sp+01NO1O2O2O2O2SCTQ1Sp+01JO1O3SCUQ2gQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=5QCSQ:`Q2[f0pB0127Q1SfdO1O1SCVQ4LQ4MQ2[f0pB0127Q<RQ1SfhO1Q1Sp+01NO1O2SCWO1SCXO2SCYO2SCZQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1SfdO1QCVQ1;Q2[QCVO2Q13Q2[Q1SfdO1QCVO3eQCRQCYQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQCQQCXQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQCPQCWQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfhQ1SfhO1Q7gp+01NQ1Sp+01NO1Q4gOBO<OBOBSC[Q1Sp+01JO1Q2[f0pB0127Q1Sp+01JO1O1SC\Q1;Q2[QC\O2Q13Q2[Q1Sp+01JO1QC\O3eO<f:O4QCUQ2bQ1Np+01OfiO2Q2aQ1Sp+01OO1Q1SfiO1O2SC]Q2gQ11Q2[Q1NQ1SQ2aQ2np+01OQ1Sp+01OO1Q7kfiQ1SfiO1Q8hO<f?O4QC]Q2bQ19Q13Q11p+01PfjO3SC^O1Q19Q13Q2[Q1Sp+01PO1Q1SfjO1O3SC_O1SC`Q2fQC^QC_Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01PQ1Sp+01PO1Q7ufjQ1SfjO1Q8nO<O3fAO4QC`Q2bQ1Dp+01QfkO2Q2^Q1Sp+01QO1Q1SfkO1O2SCaQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01QQ1Sp+01QO1Q7yfkQ1SfkO1QBBO<fEO4QCaQ2bQ19Q13Q11p+01`p+01_O3SCbO1Q19Q13Q2[Q1Sp+01`O1Q1Sp+01_O1O3SCcO1SCdQ2fQCbQCcQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01`Q1Sp+01`O1Q6[p+01_Q1Sp+01_O1Q6WO<O3p+01YO4QCdQ2bQ1NfiQ1OQ1PfmO2SCeO2Q2aQ1SfiO1Q1SQCeO1SCfO2SCgQ2gQ11Q2[Q1NQ1SQ2aQ2nfiQ1SfiO1Q8hQCeQCfQ1;Q2[QCfO2O<fMO4QCgQ2bQ1DQ1HfjQ1EQ1FO1O2SChQ1HQ3tQ1Mp+01dfnO2SCiO2SCjO2Q2^Q2sQ1SfjO1Q2tQ2uO1O2SCkQ2sQ3uQ1SQCiO1SClO2SCmO2SCnQ2gQ11Q2[Q1DQ1SQ2^Q2{QChQCkQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fjQ1SfjO1Q8nQ1EQ1FO1Q2tQ2uO1Q31OBQCjQCmQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q3tQ3uQB<QCiQClQ1;Q2[QClO2OBO<fRO4QCnQ2bQ1DQ5?fkO2Q2^Q5@Q1SfkO1O2SCoQ2gQ11Q2[Q1DQ1SQ2^Q2{Q5?Q5@QBCfkQ1SfkO1QBBO<fWO4QCoQ2bQ13Q11flQ1HQ1Ip+01ffpO2SCpQ1Kp+01fp+01cfpO3SCqO2SCrO3Q13Q2[Q1SflO1Q2sQ1SQCpO1SCsQ1SQCqO1SCtO2SCuO3SCvQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hflQ1SflO1Q1;Q2[Q1SflO1O2SCwQCrQCuQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QCpQCsQ1;Q2[QCsO2SCxQCqQCtQ1;Q2[QCtO2OBO<f\O4QCvQ2bQ1Dfqp+01fO2Q2^Q1SfqO1Q1Sp+01fO1O2SCyQ2gQ11Q2[Q1DQ1SQ2^Q2{fqQ1SfqO1QBFp+01fQ1Sp+01fO1Q6eO<faO4QCyQ2bQ1DQ1EQ1FO1frO2Q2^Q2tQ2uO1Q1SfrO1O2SCzQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31frQ1SfrO1Q1;Q2[Q1SfrO1O2SC{O<ffO4QCzQ2bQ1Np+01UQ1OQ1Pp+01YO2SC|O2Q2aQ1Sp+01UO1Q1SQC|O1SC}O2SC~Q2gQ11Q2[Q1NQ1SQ2aQ2np+01UQ1Sp+01UO1Q:0QC|QC}Q1;Q2[QC}O2O<fxO4QC~Q2bQ1DQ1Hp+01VQ1EQ1FO1O2SD0Q1HQBQQ1Mp+01jp+01ZO2SD1O2SD2O2Q2^Q2sQ1Sp+01VO1Q2tQ2uO1O2SD3Q2sQBRQ1SQD1O1SD4O2SD5O2SD6Q2gQ11Q2[Q1DQ1SQ2^Q2{QD0QD3Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01VQ1Sp+01VO1Q>XQ1EQ1FO1Q2tQ2uO1Q31OBQD2QD5Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QBQQBRQBTQD1QD4Q1;Q2[QD4O2OBO<f}O4QD6Q2bQ1DQ9<p+01WO2Q2^Q9>Q1Sp+01WO1O2SD7Q2gQ11Q2[Q1DQ1SQ2^Q2{Q9<Q9>QBXp+01WQ1Sp+01WO1Q85O<p+01CO4QD7Q2bQ13Q11p+01XQ1HQ1Ip+01lp+01\O2SD8Q1Kp+01lp+01jp+01\O3SD9O2SD:O3Q13Q2[Q1Sp+01XO1Q2sQ1SQD8O1SD;Q1SQD9O1SD<O2SD=O3SD>Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01XQ1Sp+01XO1Q87QD:QD=Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QD8QD;Q1;Q2[QD;O2SD?QD9QD<Q1;Q2[QD<O2OBO<p+01HO4QD>Q2bQ5{Q5|Q5~p+01MO4Q5|Q2bQ1DQ1EQ1FO1p+01^O2Q2^Q2tQ2uO1Q1Sp+01^O1O2SD@Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01^Q1Sp+01^O1Q6MO<p+01RO4QD@Q3eQ69O1Q2^Q2_Q6:O2Q3ep+01nO1Q=sQ3ep+01nO1Q=sQ3eQ1OQ1Pf|O2SDAO1Q2^Q2_Q1SQDAO1O2Q3eQ1OQ1PQ<6O2SDBO1Q2^Q2_Q1SQDBO1O2Q3eQ1OQ1Pp+01dO2SDCO1Q2^Q2_Q1SQDCO1O2Q3eQ6]O1Q2^Q2_Q6`O2Q3eQ1Kp+026p+023p+01AO3SDDO1Q2^Q2_Q1SQDDO1O2Q3eQ1OQ1PQ:ap+01BQ1Ep+01gO1O2O2SDEO1Q2^Q2_Q1SQDEO1O2Q3ep+01dO1Q9FQ3eQ1Mp+029p+01DO2SDFO1Q2^Q2_Q1SQDFO1O2Q3eQ1Mp+02:p+01jO2SDGO1Q2^Q2_Q1SQDGO1O2Q3ep+01BO1Q2^Q2_Q1Sp+01BO1O2Q3ep+01lO1Q?dQ3ep+02<O1Q2^Q2_Q1Sp+02<O1O2Q3ep+01IO1Q2^Q2_Q1Sp+01IO1O2Q3eQ1Ip+02?p+01JO2SDHO1Q2^Q2_Q1SQDHO1O2Q<UQ2_QBfO2Q<XQ1AQ2aQ2_QBfO2Q13Q2[QBgQBfO3O2Q1AQ2^QBfQ2_O2Q13Q2[QBgQ2_O3O2O2Q<JQ2_Q<KQ1Sp+01LO1Q1Sp+021O1O2SDIO2SDJQ2[Q?ZQ?[Q?\Q?]Q5AQ4MQ1Sp+01OO1O2Q5BQ2^Q2_Q1Sp+01PO1O2Q2aQ2_Q4LQ4MQ1Sp+01QO1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+01RO1f1O3pB0000pB012XQ5CQ5DQ2^Q2_QBkO2pB1000pB112XQ5AQ4MQ1Sp+026O1O2Q5BQ6iQ2aQ2_Q4LQ4MQ1Sp+028O1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+029O1f1O3pB0000pB012XQ5CQ5DQ2^Q2_QBpO2pB1000pB112XQ2[Q3vQ3wO1Q10Q3wO1Q6}Q3}Q2[O1Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[g01V4SDKQ2[Q<GQ4:O3SDLQ77QDLO4Q4;O7Q4CQ4DpB2128pB2129pB212:pB012;Q2[Q13Q2[Q=yQ4Mf0O2SDMQDMO3pB112;f0Q1SQ1OQ1PQ:ap+01TQ1Ep+029O1O2O2O1O1pB212=pB212~pB2132pB2133pB2136pB213<pB213=pB213>pB213?pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213CpB213IO4Q13Q11Q1OQ1PQC1O2QC5O3eQARf0O6pB212sQ13Q11Q1OQ1PQ@BO2Q?kQ1PQA:O2O3Q2XQ11QC5Q11Q1DQ?kf0QCDO2Q>gO2pB012[Q7>Q1DQ?kQC5QATO2SDNQ>]O2Q2^Q=yQC7QAWO2SDOQ>aO2Q2gQ11Q2[Q1DQ1SQ2^Q2{QDNQDOQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QC5QC7QC9QATQAWQA[OBQ>]Q>aQ>eO<Q2bQ13Q11QASQC5O3Q13Q2[QAVQC7O3SDPQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hQASQAVQAZQC5QC7QC9O<f0O4QDPQ2bQ1DQ?kQC2Q?kQ1PQ1HQ1Ip+01\p+01LO2SDQQ1Mp+01\p+01LO2SDRO2SDSO2SDTO2SDUQ>gO2Q2^Q=yQ1SQC2O1SDVQ=yQ4MQ2sQ1SQDQO1SDWQ1SQDRO1SDXO2SDYO2SDZO2SD[Q>hO2SD\Q2gQ11Q2[Q1DQ1SQ2^Q2{QDUQD[Q2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QC2QDVQ1;Q2[QDVO2QDTQDZQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0Q1PQ4MQ>BQDSQDYQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QDQQDWQ1;Q2[QDWO2QDRQDXQ1;Q2[QDXO2OBOBOBQ>gQ>hQ>jO<f2O4QD\Q2bQ1NfcQ?kQ1OQ1PQAlO2SD]Q;RO2SD^O2Q2aQ1SfcO1Q=yQ1SQD]O1SD_Q;UO2SD`O2SDaQ2gQ11Q2[Q1NQ1SQ2aQ2nfcQ1SfcO1Q>qQD^QD`Q2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QD]QD_Q1;Q2[QD_O2SDbQ;RQ;UQ;ZOBO<f5O4QDaQ2bQ1AQ2^Q2_QCSO2SDcQ2aQCSQ@yO2SDdO2Q1AQ2^Q2_QCTO2Q2aQCTQ@yO2O2SDeQ>9QDcQDdQ2^Q2_QCZO2Q2aQCZQ4LQ4MQ2[f0pB0127Q1Sp+01NO1O1O2SDfO2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q<NQ2_Q2_Q<OQCSQCZQC[O<Q2gQ2[Q2[Q2aQ2[f0pB0127Q2aQ>EQCSQCZQC[Q@yQDfQ1;Q2[QDfO2Q13Q2[Q@yQDfO3eO<O6f;O4QDeQ2bQ13Q2[Q:`Q1SfeO1Q4LQ4MQ1SQ:afip+01OO2SDgO1SDhO2SDiO2SDjQ1Sp+01KO1O3Q13Q2[Q:`Q1SfeO1Q4LQ4MQ<JQ2_Q<KQ1SfiO1Q1Sp+01OO1O2O2O2O2Q1Sp+01KO1O3SDkQ2gQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=5QDjQ:`Q2[f0pB0127Q1SfeO1O1SDlQ4LQ4MQ2[f0pB0127Q<RQ1SfiO1Q1Sp+01OO1O2SDmO1SDnO2SDoO2Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1SfeO1QDlQ1;Q2[QDlO2Q13Q2[Q1SfeO1QDlO3eQDiQDoQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQDhQDnQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQDgQDmQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfiQ1SfiO1Q8hp+01OQ1Sp+01OO1Q7kOBO<OBOBQ1Sp+01KO1Q2[f0pB0127Q1Sp+01KO1O1SDpQ1;Q2[QDpO2Q13Q2[Q1Sp+01KO1QDpO3eO<f;O4QDkQ2bQ1Np+01PfjO2Q2aQ1Sp+01PO1Q1SfjO1O2SDqQ2gQ11Q2[Q1NQ1SQ2aQ2np+01PQ1Sp+01PO1Q7ufjQ1SfjO1Q8nO<f@O4QDqQ2bQ19Q13Q11p+01QfkO3SDrO1Q19Q13Q2[Q1Sp+01QO1Q1SfkO1O3SDsO1SDtQ2fQDrQDsQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01QQ1Sp+01QO1Q7yfkQ1SfkO1QBBO<O3fBO4QDtQ2bQ1Dp+01RflO2Q2^Q1Sp+01RO1Q1SflO1O2SDuQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01RQ1Sp+01RO1Q82flQ1SflO1QCwO<fFO4QDuQ2bQ19Q13Q11p+01ap+01`O3SDvO1Q19Q13Q2[Q1Sp+01aO1Q1Sp+01`O1O3SDwO1SDxQ2fQDvQDwQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01aQ1Sp+01aO1Q6cp+01`Q1Sp+01`O1Q6[O<O3p+01ZO4QDxQ2bQ1NfjQ1OQ1PfnO2SDyO2Q2aQ1SfjO1Q1SQDyO1SDzO2SD{Q2gQ11Q2[Q1NQ1SQ2aQ2nfjQ1SfjO1Q8nQDyQDzQ1;Q2[QDzO2O<fNO4QD{Q2bQ1DQ1HfkQ1EQ1FO1O2SD|Q1HQ5?Q1Mp+01efoO2SD}O2SD~O2Q2^Q2sQ1SfkO1Q2tQ2uO1O2SE0Q2sQ5@Q1SQD}O1SE1O2SE2O2SE3Q2gQ11Q2[Q1DQ1SQ2^Q2{QD|QE0Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fkQ1SfkO1QBBQ1EQ1FO1Q2tQ2uO1Q31OBQD~QE2Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q5?Q5@QBCQD}QE1Q1;Q2[QE1O2OBO<fSO4QE3Q2bQ1DQCpflO2Q2^QCsQ1SflO1O2SE4Q2gQ11Q2[Q1DQ1SQ2^Q2{QCpQCsQCxflQ1SflO1QCwO<fXO4QE4Q2bQ13Q11fmQ1HQ1Ip+01gfqO2SE5Q1Kp+01gp+01dfqO3SE6O2SE7O3Q13Q2[Q1SfmO1Q2sQ1SQE5O1SE8Q1SQE6O1SE9O2SE:O3SE;Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfmQ1SfmO1Q@jQE7QE:Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QE5QE8Q1;Q2[QE8O2SE<QE6QE9Q1;Q2[QE9O2OBO<f]O4QE;Q2bQ1Dfrp+01gO2Q2^Q1SfrO1Q1Sp+01gO1O2SE=Q2gQ11Q2[Q1DQ1SQ2^Q2{frQ1SfrO1QC{p+01gQ1Sp+01gO1Q6gO<fbO4QE=Q2bQ1DQ1EQ1FO1fsO2Q2^Q2tQ2uO1Q1SfsO1O2SE>Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31fsQ1SfsO1Q1;Q2[Q1SfsO1O2O<fgO4QE>Q2bQ1Np+01VQ??O2Q2aQ1Sp+01VO1Q?AO2SE?Q2gQ11Q2[Q1NQ1SQ2aQ2np+01VQ1Sp+01VO1Q>XQ??Q?AQ1;Q2[Q?AO2O<fyO4QE?Q2bQ1DQ1Hp+01WQ1EQ1FO1O2SE@Q1HQ9<Q;zO2SEAO2Q2^Q2sQ1Sp+01WO1Q2tQ2uO1O2SEBQ2sQ9>Q;|O2SECO2SEDQ2gQ11Q2[Q1DQ1SQ2^Q2{QE@QEBQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01WQ1Sp+01WO1Q85Q1EQ1FO1Q2tQ2uO1Q31OBQEAQECQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q9<Q9>QBXQ;zQ;|Q1;Q2[Q;|O2OBO<f~O4QEDQ2bQ1DQD8p+01XO2Q2^QD;Q1Sp+01XO1O2SEEQ2gQ11Q2[Q1DQ1SQ2^Q2{QD8QD;QD?p+01XQ1Sp+01XO1Q87O<p+01DO4QEEQ2bQ13Q11p+01YQ1HQ1Ip+01mp+01]O2SEFQ8=O2SEGO3Q13Q2[Q1Sp+01YO1Q2sQ1SQEFO1SEHQ8>O2SEIO3SEJQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01YQ1Sp+01YO1Q5lQEGQEIQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QEFQEHQ1;Q2[QEHO2SEKQ8=Q8>Q1;Q2[Q8>O2OBO<p+01IO4QEJQ2bQ1Dp+01^p+01mO2Q2^Q1Sp+01^O1Q1Sp+01mO1O2SELQ2gQ11Q2[Q1DQ1SQ2^Q2{p+01^Q1Sp+01^O1Q6Mp+01mQ1Sp+01mO1Q1;Q2[Q1Sp+01mO1O2O<p+01NO4QELQ2bQ1DQ1EQ1FO1p+01_O2Q2^Q2tQ2uO1Q1Sp+01_O1O2SEMQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01_Q1Sp+01_O1Q6WO<p+01SO4QEMQ3eQ6?O1Q2^Q2_Q6CO2Q3ep+01oO1Q2^Q2_Q1Sp+01oO1O2SENQ3ep+01oO1QENQ3eQ1OQ1Pf}O2SEOO1Q2^Q2_Q1SQEOO1O2Q3eQ1OQ1PQ<9O2SEPO1Q2^Q2_Q1SQEPO1O2Q3eQ1OQ1Pp+01eO2SEQO1Q2^Q2_Q1SQEQO1O2Q3eQ1Kp+026p+024p+01fO3SERO1Q2^Q2_Q1SQERO1O2Q3eQ1Kp+027p+024p+01BO3SESO1Q2^Q2_Q1SQESO1O2Q3eQ1OQ1PQ:ap+01CQ1Ep+01hO1O2O2SETO1Q2^Q2_Q1SQETO1O2Q3ep+01eO1Q8@Q3eQ1Mp+02:p+01EO2SEUO1Q2^Q2_Q1SQEUO1O2Q3eQ1Mp+02;p+01kO2SEVO1Q2^Q2_Q1SQEVO1O2Q3ep+01CO1Q2^Q2_Q1Sp+01CO1O2Q3ep+01mO1Q<0Q3ep+02=O1Q2^Q2_Q1Sp+02=O1O2Q3ep+01JO1Q5:Q3eQ1Ip+02@p+01KO2SEWO1Q2^Q2_Q1SQEWO1O2Q<UQ2_QDIO2Q<XQ1AQ2aQ2_QDIO2Q13Q2[QDJQDIO3O2Q1AQ2^QDIQ2_O2Q13Q2[QDJQ2_O3O2O2Q<JQ2_Q<KQ1Sp+01MO1Q1Sp+022O1O2O2Q2[Q?ZQ?[Q?\Q?]QBjQBlQBmQBnQBoQBqQBrQBtp-0p-0p-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q5gQ3wg01VWSEXQ6tQ2[g01WCSEYQ2[g01WlSEZQ2[Q6xQ2[Q2tQ2uO1O2SE[O2SE\Q6tQ2[Q6wQ2[g01XUSE]Q2[Q2ug01Y6SE^Q2[Q6xQ2[Q6yQ4?Q2uO1O1O2SE_Q2uQE_O4O3Q9RO3QEYQ2[g01YWQ2[Q4MO2SE`Q6{O3SEaO3O3QEYQ2[QE`Q9RO3O3QEXQ6tQ2[Q6wQ2[QE_QEYQ2[Q9QQ6uQ2[Q1EQ1EQBwO1O1SEbO2O3O3Q6tQ2[QEYQ2[QE`QEYQ2[Q9QQ6vO3O3Q6tQ2[QEYQ2[QE`Q<nO3Q6wQ2[QE]Q2[Q<uQE^Q2[Q6xQ2[Q4MO2SEcQ2uQE^Q2[QEcQ2uQ6xQ2[Q2_O2SEdO4O4O3SEeQ9QO3O3O3O3Q6sQ6tQ2[QEYQ2[Q6tQ2[QEYQ2[QE`Q@|O3Q6wQ2[QEeQ<nO3O3Q6uQ2[Q1EQ1EQ1EQ1EQ1EQEbO1SEfO1SEgO1O1SEhO1SEiO2SEjO3Q6tQ2[Q6wQ2[QE_QEYQ2[QEZQ2[QE]Q2[Q2uQE^Q2[QE[Q2uQEdO4O3O2Q<nO3O3Q6tQ2[QEYQ2[QE`QEYQ2[QE\Q6uQ2[QEfO2SEkO3O3Q6tQ2[Q6wQ2[QE_QEYQ2[Q6uQ2[Q1EQ1EQ1EQ1EQ1EQEiO1O1O1O1O1O2Q<nO3O3Q6tQ2[QEYQ2[QE`QEYQ2[Q6uQ2[QEhO2Q6vO3O3Q6tQ2[QEYQ2[QE`QEYQ2[Q6uQ2[QEgO2Q6vO3O3Q6tQ2[QEYQ2[QE`QEYQ2[QEkQBvO3O3Q6tQ2[QEYQ2[QE`QEYQ2[Q<nQEkO3O3Q6tQ2[QEYQ2[QE`QEYQ2[Q9QQEkO3O3Q6tQ2[QEYQ2[QE`Q8BO3Q6tQ2[QEaQ6tQ2[QEYQ2[QE`QEjO3Q6wQ2[QE_Q<nO3O3O3O3O3O3O3O3O3O3O3O3O3Q6|O2O2O2Q3vQ3wO1O3Q10Q3wO1Q3xQ2[Q3xQ2[Q3xQ2[Q3yQ2[f7O2SElf4Q3yQ2[f:O2O4f2Q3{Q2[O1O4f1Q3xQ2[Q3xQ2[Q3yQ2[f8O2SEmf5Q3xQ2[Q3yQ2[f;O2f;Q3{Q2[O1O4O4f3Q3xQ2[Q3yQ2[f9O2f6Q3{Q2[O1O4O4O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q3~Q40Q2[O1Q41Q42Q42Q43Q<HQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q48Q49Q2[Q6~Q70O1O2SEnO4Q4;O7Q4=Q42O1Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q75O4Q4;O7O8O8Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q4>Q<tQ2[Q49Q2[Q4?Q9ZO1O2SEoQEnO3SEpO4Q4;O7Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q@~Q77QEpO4Q4;O7O7SEqQ4BQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QEpQ48Q47O4Q4;O7SErQ79Q40Q2[O1Q41Q42Q42Q43f=O6O7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q48Q9WO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q48Q49Q2[Q6~Q74O1O2SEsO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q48Q4@O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q48Q?iO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48QEnO4Q4;O7SEtQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q?iQ48Q4@O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q78Q2[Q4@Q73O3SEuQ48Q78Q2[Q?iQEsO3SEvO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q73Q48QEoO4Q4;O7SEwQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q:XQ40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QEnQ77QEoO4Q4;O7O6SExQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QEnQ4>QEoO4Q4;O7SEyQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q71Q4>QDKQ2[Q<vQEuO3O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QDKQ2[Q4:QDKQ2[Q<GQEvO3O3Q48Q9WO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q<vQ77QDLO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q72Q79Q40Q2[O1Q41Q42Q42Q43f>O6O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q4BQ40Q2[O1Q41Q42Q42Q43Q79Q40Q2[O1Q41Q42Q42Q43f?O6Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q4@Q4>Q75O4Q4;O7O7Q4=Q42O1Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QDKQ2[QDLQEuO3Q48Q9WO4Q4;O7O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012wpB012xi3J4__x7pB013Ji3K4__x8pB013Ki3L4__x9pB013Li3M5__x10pB013Mi3N5__x11pB013NpB012lpB0139i3O4__p3pB013Op-0p-0p-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q5BQ2^Q2_f9O2Q2aQ2_f5O2pB1000pB1000Q<XQ1AQ2aQ2_Q<Kf:f9O2SEzO2Q13Q2[f;QEzO3O2Q1AQ2^QEzQ2_O2f<O2O2Q2^Q2_f4O2Q2^Q2_f:O2Q<|Q2^Q2_f;O2Q2^Q2tQ2uO1f>O2Q2^f=f8O2Q2^Q2sf9Q2tQ2uO1O2Q2sf>f?O2O2Q2^Q2tQ2uO1fBO2Q13Q2[fBfCO3Q1VpB1000Q2afCfDO2Q2af@Q=yfAQ2sf=Q2tQ2uO1O2O2O2Q2^Q=yf=Q=yQ4MQ2sfCfDO2O2O2f?O2Q13Q2[fCQ=yQ4Mf>O2O3Q1AQ2^Q2_fCO2fKO2Q1AfMQ2afAfCO2O2Q2^Q=yQ=yQ4MfAO2Q2sfBQ2tQ2uO1O2O2fCO2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112wpB112xpB113JpB113KpB113LpB113MpB113NpB112lpB1139pB113Of0Q2^Q2_Q1Sp+026O1O2Q2aQ1Sp+01QO1Q4LQ4MQ1Sp+01UO1O2SE{O2Q<~f7Q1Sp+01UO1Q1Sp+02:O1Q1SQ1Mp+02Jp+02:O2O1Q1SQ1Ip+02Jp+02:O2O1Q1SQ1OQ1PQ:ap+01Up+02:O2O2O1Q1Sp+01QO1QBsQ1SQ1Ip+02Jp+01UO2O1Q1Sp+026O1Q1SQ1OQ1PQ:ap+01UQ1Ep+02:O1O2O2O1f2f8f9f>f@fIfJfMfNfPfXfYf\f]f^fofpOOpB212=pB212~pB2132pB2133pB2136pB213<pB213=pB213>pB213?pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213CpB213Ii3P5Hpow0pB213PO4QASf0O6Q1DQAUQ>]O2Q2bQ1DQCEQ>gO2Q2^QCGQ>hO2SE|Q2gQ11Q2[Q1DQ1SQ2^Q2{QCEQCGQCIQ>gQ>hQ>jO<f0O4QE|Q2bQ13Q11QD]Q?kQ1PQ1OQ1PQ:afgQ1Ep+01MO1O2O2SE}O2SE~O3Q13Q2[QD_Q=yQ4MQ1SQE}O1SF0O2SF1O3SF2Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hQD]QD_QDbQE~QF1Q2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0Q1PQ4MQ>BQE}QF0Q1;Q2[QF0O2OBO<f2O4QF2Q2bQ1DQ?kQ1OQ1PQ:afhQ1Ep+01NO1O2O2SF3Q?kQ1PQ=^O2SF4O2SF5Q1Ip+01^fhO2SF6O2Q2^Q=yQ1SQF3O1SF7Q=yQ4MQ=aO2SF8O2SF9Q1SQF6O1SF:O2SF;Q2gQ11Q2[Q1DQ1SQ2^Q2{QF5QF9Q2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QF3QF7Q1;Q2[QF7O2QF4QF8Q2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0Q1PQ4MQ>BQ=^Q=aQ=cOBOBQF6QF:Q1;Q2[QF:O2O<f4O4QF;Q2bQ1NfeQ?kQ1OQ1PQDgO2SF<Q1Hp+01KQ1EQ1FO1O2SF=O2SF>O2Q2aQ1SfeO1Q=yQ1SQF<O1SF?Q2sQ1Sp+01KO1Q2tQ2uO1O2SF@O2SFAO2SFBQ2gQ11Q2[Q1NQ1SQ2aQ2nfeQ1SfeO1Q7SQF>QFAQ2|Q11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=yQ@0QF<QF?Q1;Q2[QF?O2QF=QF@Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01KQ1Sp+01KO1Q7DQ1EQ1FO1Q2tQ2uO1Q31OBOBO<f7O4QFBQ2bQ1AQ2^Q2_Q:`Q1SffO1Q4LQ4MQ1SQ:afjp+01PO2SFCO1SFDO2SFEO2SFFO2SFGQ2aQFFQ4LQ4MQ1Sp+01PO1O2SFHO2SFIO2Q1AQ2^Q2_Q:`Q1SffO1Q4LQ4MQ<JQ2_Q<KQ1SfjO1Q1Sp+01PO1O2O2O2O2SFJO2Q2aQFJQFHO2O2SFKQ>9QFGQFIQ2^Q2_Q:`Q2[f0pB0127Q1SffO1O1SFLQ4LQ4MQ2[f0pB0127Q<RQ1SfjO1Q1Sp+01PO1O2SFMO1SFNO2SFOO2SFPO2Q2aQFPQ4LQ4MQ2[f0pB0127Q1Sp+01PO1O1O2SFQO2Q2gQ2[Q2[Q2^Q2[f0pB0127Q2^Q<NQ2_Q2_Q<OQFFQFPQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1SffO1QFLQ1;Q2[QFLO2Q13Q2[Q1SffO1QFLO3eQFEQFOQ2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQFDQFNQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQFCQFMQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfjQ1SfjO1Q8np+01PQ1Sp+01PO1Q7uOBO<OBOBSFRO<Q2gQ2[Q2[Q2aQ2[f0pB0127Q2aQ>EQFFQFPQFRQFHQFQQ1;Q2[QFQO2Q13Q2[QFHQFQO3eO<O6f=O4QFKQ2bQ13Q2[Q:`Q1SfgO1Q4LQ4MQ1SQ:afkp+01QO2SFSO1SFTO2SFUO2SFVQ1Sp+01MO1O3Q13Q2[Q:`Q1SfgO1Q4LQ4MQ<JQ2_Q<KQ1SfkO1Q1Sp+01QO1O2O2O2O2Q1Sp+01MO1O3SFWQ2gQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=5QFVQ:`Q2[f0pB0127Q1SfgO1O1SFXQ4LQ4MQ2[f0pB0127Q<RQ1SfkO1Q1Sp+01QO1O2SFYO1SFZO2SF[O2Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q:`Q2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:`Q>@Q1SfgO1QFXQ1;Q2[QFXO2Q13Q2[Q1SfgO1QFXO3eQFUQF[Q2|Q2[Q2[Q2[Q2[Q2[Q2[Q4LQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4LQ>AQ4MQ4MQ>BQFTQFZQ5pQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<PQFSQFYQ2|Q11Q11Q11Q2[Q2[Q2[Q<QQ1SQ1SQ1SQ<RQ<SfkQ1SfkO1QBBp+01QQ1Sp+01QO1Q7yOBO<OBOBQ1Sp+01MO1QCNQ1;Q2[QCNO2Q13Q2[Q1Sp+01MO1QCNO3eO<f=O4QFWQ2bQ1Np+01RflO2Q2aQ1Sp+01RO1Q1SflO1O2SF\Q2gQ11Q2[Q1NQ1SQ2aQ2np+01RQ1Sp+01RO1Q82flQ1SflO1QCwO<fBO4QF\Q2bQ19Q13Q11p+01SfmO3SF]O1Q19Q13Q2[Q1Sp+01SO1Q1SfmO1O3SF^O1SF_Q2fQF]QF^Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01SQ1Sp+01SO1Q3bfmQ1SfmO1Q@jO<O3fDO4QF_Q2bQ1Dp+01TfnO2Q2^Q1Sp+01TO1Q1SfnO1O2SF`Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01TQ1Sp+01TO1Q4~fnQ1SfnO1Q@mO<fHO4QF`Q2bQ19Q13Q11p+01cp+01bO3SFaO1Q19Q13Q2[Q1Sp+01cO1Q1Sp+01bO1O3SFbO1SFcQ2fQFaQFbQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01cQ1Sp+01cO1Q?7p+01bQ1Sp+01bO1Q@kO<O3p+01\O4QFcQ2bQ1NflQ=lO2Q2aQ1SflO1Q=mO2SFdQ2gQ11Q2[Q1NQ1SQ2aQ2nflQ1SflO1QCwQ=lQ=mQ1;Q2[Q=mO2O<fPO4QFdQ2bQ1DQ1HfmQ1EQ1FO1O2SFeQ1HQE5Q1Mp+01gfqO2SFfO2SFgO2Q2^Q2sQ1SfmO1Q2tQ2uO1O2SFhQ2sQE8Q1SQFfO1SFiO2SFjO2SFkQ2gQ11Q2[Q1DQ1SQ2^Q2{QFeQFhQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~fmQ1SfmO1Q@jQ1EQ1FO1Q2tQ2uO1Q31OBQFgQFjQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QE5QE8QE<QFfQFiQ1;Q2[QFiO2OBO<fUO4QFkQ2bQ1DQ1Ip+01hfrO2SFlfnO2Q2^Q1SQFlO1SFmQ1SfnO1O2SFnQ2gQ11Q2[Q1DQ1SQ2^Q2{QFlQFmQ1;Q2[QFmO2fnQ1SfnO1Q@mO<fZO4QFnQ2bQ13Q11foQ1HQ1Ip+01ifsO2SFoQ=oO2SFpO3Q13Q2[Q1SfoO1Q2sQ1SQFoO1SFqQ=pO2SFrO3SFsQ2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hfoQ1SfoO1Q1;Q2[Q1SfoO1O2QFpQFrQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QFoQFqQ1;Q2[QFqO2Q=oQ=pQ1;Q2[Q=pO2OBO<f_O4QFsQ2bQ1Dftp+01iO2Q2^Q1SftO1Q1Sp+01iO1O2SFtQ2gQ11Q2[Q1DQ1SQ2^Q2{ftQ1SftO1Q67p+01iQ1Sp+01iO1Q5wO<fdO4QFtQ2bQ1DQ1EQ1FO1fuO2Q2^Q2tQ2uO1Q1SfuO1O2SFuQ2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31fuQ1SfuO1Q6=O<fiO4QFuQ2bQ1Np+01XQ8;O2Q2aQ1Sp+01XO1Q8<O2SFvQ2gQ11Q2[Q1NQ1SQ2aQ2np+01XQ1Sp+01XO1Q87Q8;Q8<Q1;Q2[Q8<O2O<f{O4QFvQ2bQ1DQ1Hp+01YQ1EQ1FO1O2SFwQ1HQEFQ1Mp+01mp+01]O2SFxO2SFyO2Q2^Q2sQ1Sp+01YO1Q2tQ2uO1O2SFzQ2sQEHQ1SQFxO1SF{O2SF|O2SF}Q2gQ11Q2[Q1DQ1SQ2^Q2{QFwQFzQ2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~p+01YQ1Sp+01YO1Q5lQ1EQ1FO1Q2tQ2uO1Q31OBQFyQF|Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~QEFQEHQEKQFxQF{Q1;Q2[QF{O2OBO<p+01AO4QF}Q2bQ1DQ60p+01ZO2Q2^Q63Q1Sp+01ZO1O2SF~Q2gQ11Q2[Q1DQ1SQ2^Q2{Q60Q63Q68p+01ZQ1Sp+01ZO1Q5sO<p+01FO4QF~Q2bQ13Q11p+01[Q1HQ69Q9AO2SG0O3Q13Q2[Q1Sp+01[O1Q2sQ6:Q9BO2SG1O3SG2Q2gQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2hp+01[Q1Sp+01[O1Q8PQG0QG1Q2|Q11Q11Q11Q2[Q2[Q2[Q2}Q1SQ1SQ1SQ2sQ2~Q69Q6:Q6<Q9AQ9BQ1;Q2[Q9BO2OBO<p+01KO4QG2Q2bQ1Dp+01`p+01oO2Q2^Q1Sp+01`O1Q1Sp+01oO1O2SG3Q2gQ11Q2[Q1DQ1SQ2^Q2{p+01`Q1Sp+01`O1Q6[p+01oQ1Sp+01oO1Q1;Q2[Q1Sp+01oO1O2O<p+01PO4QG3Q2bQ1DQ1EQ1FO1p+01aO2Q2^Q2tQ2uO1Q1Sp+01aO1O2SG4Q2gQ11Q2[Q1DQ1SQ2^Q2{Q1EQ1FO1Q2tQ2uO1Q31p+01aQ1Sp+01aO1Q6cO<p+01UO4QG4Q3eQ1Ip+022p+01bO2SG5O1Q2^Q2_Q1SQG5O1O2Q3ep+021O1Q?QQ3ep+021O1Q?QQ3eQ3EO1Q2^Q2_Q3FO2Q3eQ1OQ1PQ<_O2SG6O1Q2^Q2_Q1SQG6O1O2Q3eQ1OQ1Pp+01gO2SG7O1Q2^Q2_Q1SQG7O1O2Q3eQ1Kp+028p+026p+01hO3SG8O1Q2^Q2_Q1SQG8O1O2Q3eQ1Kp+029p+026p+01DO3SG9O1Q2^Q2_Q1SQG9O1O2Q3eQ1OQ1PQ:ap+01EQ1Ep+01jO1O2O2SG:O1Q2^Q2_Q1SQG:O1O2Q3ep+01gO1Q9IQ3eQ1Mp+02<p+01GO2SG;O1Q2^Q2_Q1SQG;O1O2Q3eQ1Mp+02=p+01mO2SG<O1Q2^Q2_Q1SQG<O1O2Q3ep+01EO1Q?_Q3ep+01oO1QENQ3ep+02?O1Q2^Q2_Q1Sp+02?O1O2Q3ep+01LO1Q2^Q2_Q1Sp+01LO1O2Q3eQ1Ip+02Bp+01MO2SG=O1Q2^Q2_Q1SQG=O1O2Q<UQ2_Q<KQ1Sp+01NO1Q1Sp+023O1O2SG>O2Q<XQ1AQ2aQ2_QG>O2Q13Q2[Q<JQ2_QG>O2SG?QG>O3O2Q1AQ2^QG>Q2_O2Q13Q2[QG?Q2_O3O2O2Q<JQ2_Q<KQ1Sp+01OO1Q1Sp+024O1O2O2Q2[Q?ZQ?[Q?\Q?]Q5AQ4MQ1Sp+01RO1O2Q5BQ2^Q2_Q1Sp+01SO1O2Q2aQ2_Q4LQ4MQ1Sp+01TO1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+01UO1f1O3pB0000pB012XQ5CQ5DQ2^Q2_QE{O2pB1000pB112XQ5AQ4MQ1Sp+029O1O2Q5BQ2^Q2_Q1Sp+02:O1O2Q2aQ2_Q4LQ4MQ1Sp+02;O1O2O2pB1000pB1000Q5CQ5DQ5EQ4MQ1Sp+02<O1f1O3pB0000pB012XQ5CQ5DQ2^Q2_Q4LQ4MQ1Sp+02<O1O2O2pB1000pB112Xp-0p-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q5gQ3wQ6sQ6tQ2[QBvQ6tQ2[Q9SQ9TO3O3Q6|O2Q3vQ3wO1O3Q10Q3wO1Q3xQ2[Q3xQ2[Q3xQ2[Q3{Q2[O1f8Q9UO4f8Q9VO4f1Q3xQ2[Q3xQ2[Q3xQ2[QElf8Q3{Q2[O1O4f3Q3xQ2[QEmf8Q3{Q2[O1O4O4f2Q3xQ2[Q3yQ2[f5O2f8Q3{Q2[O1O4O4O4Q3}Q2[O1Q3~Q40Q2[O1Q41Q42Q42Q43Q<sQ40Q2[O1Q41Q42Q42Q43QEqQ4BQ40Q2[O1Q41Q42Q42Q43QErQ79Q40Q2[O1Q41Q42Q42Q43f:O6O7O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q47Q48Q49Q2[Q6~Q?hO1O2SG@O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43QEtQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43QEwQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q9WQ77Q78Q2[Q9[QG@O3O4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43QExQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43QEyQ4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[Q9WQ4>QDKQ2[Q71QA0O3SGAO4Q4;O7Q4=Q42O1Q3~Q40Q2[O1Q41Q42Q42Q43Q44Q40Q2[O1Q41Q42Q42Q43Q45Q2[QGAQ48Q9[O4Q4;O7Q4=Q42O1Q79Q40Q2[O1Q41Q42Q42Q43f;O6O8O8O8O8O8O8O8O8O8Q4CQ4DpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012wpB012xpB013JpB013KpB012lpB0139p-0p-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q<XQ1AQ2aQ2_Q<Kf5f4O2SGBO2Q13Q2[f7QGBO3O2Q1AQ2^QGBQ2_O2f8O2O2Q2^Q2_f7O2Q9]Q2^Q2tQ2uO1f8O2Q13Q2[f5Q2sf7f:O2O3Q13Q2[f9f:O3Q1VpB1000Q2af:f;O2Q2af8Q=yf9Q2sf7Q2tQ2uO1O2O2O2Q2^Q=yf:Q2sf8Q2tQ2uO1O2O2f;O2fBpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112wpB112xpB113JpB113KpB112lpB1139f0Q1VQ<~f7Q1SQ1Kp+02Lp+02Ip+01WO3O1Q1Sp+01WO1Q1Sp+02<O1Q1SQ1Ip+02Lp+01WO2O1Q1SQ1OQ1PQ:ap+01Wp+02<O2O2O1Q1Sp+01SO1Q1Sp+028O1f8fBfJfPfRfXfYf\f_OCpB212=pB212~pB2132pB2133pB2136pB213<pB213=pB213>pB213?pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213CpB213IpB213Pi3Q7Hchain0pB213Qi3R6HchainpB213Ri3S4HpowpB213Si3T5HmonopB213TpB213Ti3U3HubpB213UpB212spB213UpB213Ui3V4HfirpB213Vi3W2HdpB213WpB213VpB213Vi3X3HltpB213Xi3Y5HneqlpB013Yf0O1i3Z1si3[1en200113Z00021113[1112[pB213ZpB212]pB212^i3\3HZ1pB213\pB0120p+01Cf1f0O7pB0120p+01CfUfzO7i3]3Hc2pB013]pB012_f1f0O2n2001000000121000000pB012spB012`f1f0O2n2001000000121000000pB012spB012af1f0O2n2001000000121000000pB012spB012bf1f0O2n2001000000121000000pB012spB012cf1f0O2n2011000000121000000pB012spB012df1f0O2n2011000000121000000pB012spB012ef1f0O2n2011000000121000000pB012si3^2v2pB013^f1f0O2n2011000000121127000pB012spB012ff1f0O2n2011000000121127000i3_2H2pB213_i3`3Hc1pB013`i3a4Hv1bpB013af1f0O2n2001000000121000000pB012si3b5Hv1hipB013bf1f0O2n2001000000121000000pB012si3c5Hv1lopB013cf1f0O2n2001000000121000000pB012si3d4Hv1epB013df1f0O2n2001000000121000000pB012si3e3Hm1pB013ef1f0O2n2011000000121000000pB012si3f3Ha1pB013ff1f0O2n2011000000121000000pB012si3g3Hn1pB013gf1f0O2n2011000000121000000pB012si3h2v1pB013hf1f0O2n2011000000121127000pB012si3i2l1pB013if1f0O2n2011000000121127000i3j2H1pB213jO2pB0120Q13Q12Q1=Q1<O3Q1;Q12Q1<O2pB0120n0112q00020100f0O1pB2120pB212qi3k3HnepB013kpB013_pB013ji3l2HVpB013lpB0124pB0123i3m2s2pB013mi3n2s1pB013ni3o7maxBitspB013oi3p7lengthspB013po").
Qed.

(** ** 8. Declarative decoding

    [hdecode] is a linear scan: the first table entry whose codeword is a
    prefix of the stream wins.  It is DEFINED without any prefix-freeness
    hypothesis; prefix-freeness is what makes it CORRECT
    ([hdecode_complete]).

    [PrefixFreeTable] is the membership form (four binders over entries),
    not the index-quantified form: every call site spells this one out. *)

Fixpoint hdecode {A : Type} (table : list (list bool * A)) (bits : list bool)
  : option (A * list bool) :=
  match table with
  | [] => None
  | (cw, a) :: rest =>
      if is_prefix cw bits then Some (a, skipn (length cw) bits)
      else hdecode rest bits
  end.

Definition PrefixFreeTable {A : Type} (table : list (list bool * A)) : Prop :=
  forall cw1 s1 cw2 s2, In (cw1, s1) table -> In (cw2, s2) table ->
                        (cw1, s1) <> (cw2, s2) -> is_prefix cw1 cw2 = false.

Lemma hdecode_sound : forall (A : Type) (table : list (list bool * A)) bits a rem,
  hdecode table bits = Some (a, rem) ->
  exists cw, In (cw, a) table /\ is_prefix cw bits = true /\ bits = cw ++ rem.
Proof.
  intros A table; induction table as [|[cw0 a0] rest IH]; intros bits a rem H.
  - discriminate.
  - cbn [hdecode] in H. destruct (is_prefix cw0 bits) eqn:Hp.
    + inversion H; subst. exists cw0. split; [left; reflexivity|].
      split; [exact Hp|]. symmetry. apply is_prefix_skipn. exact Hp.
    + apply IH in H as [cw [Hin [Hpf Heq]]]. exists cw.
      split; [right; exact Hin|]. split; assumption.
Qed.

Lemma hdecode_none : forall (A : Type) (table : list (list bool * A)) bits,
  hdecode table bits = None ->
  forall cw a, In (cw, a) table -> is_prefix cw bits = false.
Proof.
  intros A table; induction table as [|[cw0 a0] rest IH]; intros bits H cw a Hin.
  - contradiction.
  - cbn [hdecode] in H. destruct (is_prefix cw0 bits) eqn:Hp; [discriminate|].
    destruct Hin as [Heq|Hin].
    + inversion Heq; subst. exact Hp.
    + exact (IH bits H cw a Hin).
Qed.

(** The decidability hypothesis on [A] is not avoidable and not
    incidental: a prefix-free table cannot contain [(cw,a1)] and
    [(cw,a2)] with [a1 <> a2] (that would need [is_prefix cw cw = false],
    contradicting [is_prefix_refl]) — but turning that into [a1 = a2]
    requires deciding the equality.  [nat] supplies it at every call site
    in this layer. *)
Theorem hdecode_complete :
  forall (A : Type) (Adec : forall x y : A, {x = y} + {x <> y})
         (table : list (list bool * A)) (cw : list bool) (a : A) (rest : list bool),
  PrefixFreeTable table -> In (cw, a) table ->
  hdecode table (cw ++ rest) = Some (a, rest).
Proof.
  intros A Adec table cw a rest HPF Hin.
  assert (Hpcw : is_prefix cw (cw ++ rest) = true) by apply is_prefix_app.
  destruct (hdecode table (cw ++ rest)) as [[a' rem']|] eqn:Hd.
  - apply hdecode_sound in Hd as [cw' [Hin' [Hp' Heq]]].
    assert (Hcw : cw' = cw).
    { destruct (list_eq_dec Bool.bool_dec cw' cw) as [Hy|Hne]; [exact Hy|exfalso].
      destruct (Nat.le_gt_cases (length cw') (length cw)) as [Hle|Hgt].
      - pose proof (is_prefix_common cw' cw (cw ++ rest) Hp' Hpcw Hle) as Ht.
        assert (Hf : is_prefix cw' cw = false)
          by (apply (HPF cw' a' cw a Hin' Hin); congruence).
        congruence.
      - pose proof (is_prefix_common cw cw' (cw ++ rest) Hpcw Hp'
                      (Nat.lt_le_incl _ _ Hgt)) as Ht.
        assert (Hf : is_prefix cw cw' = false)
          by (apply (HPF cw a cw' a' Hin Hin'); congruence).
        congruence. }
    subst cw'.
    assert (Ha : a' = a).
    { destruct (Adec a' a) as [Hy|Hne]; [exact Hy|exfalso].
      assert (Hf : is_prefix cw cw = false)
        by (apply (HPF cw a' cw a Hin' Hin); congruence).
      pose proof (is_prefix_refl cw). congruence. }
    subst a'. f_equal. f_equal. symmetry. exact (app_inv_head cw rest rem' Heq).
  - exfalso. pose proof (hdecode_none A table (cw ++ rest) Hd cw a Hin). congruence.
Qed.

Theorem code_table_prefix_free : forall lengths maxBits,
  ValidLengths lengths maxBits -> PrefixFreeTable (code_table lengths maxBits).
Proof.
  intros lengths maxBits HV cw1 s1 cw2 s2 H1 H2 Hne.
  apply code_table_In_iff in H1. apply code_table_In_iff in H2.
  destruct (Nat.eq_dec s1 s2) as [Heq|Hs].
  - exfalso. apply Hne. subst s2. congruence.
  - exact (canonical_prefix_free lengths maxBits s1 s2 cw1 cw2 HV H1 H2 Hs).
Qed.

(** The L0 handshake: what the encoder half writes, the decoder half
    reads back, symbol for symbol, with the rest of the stream intact. *)
Corollary hdecode_code_for : forall lengths maxBits sym cw rest,
  ValidLengths lengths maxBits ->
  code_for lengths maxBits sym = Some cw ->
  hdecode (code_table lengths maxBits) (cw ++ rest) = Some (sym, rest).
Proof.
  intros lengths maxBits sym cw rest HV H.
  apply (hdecode_complete nat Nat.eq_dec).
  - apply code_table_prefix_free. exact HV.
  - apply code_table_In_iff. exact H.
Qed.

(** ** 9. LZ77 resolution

    [LzRef len dist] copies [len] bytes starting [dist] bytes back from
    the current end of the output.  Overlapping copies (the [dist < len]
    case, which DEFLATE uses heavily for runs) are given in CLOSED FORM
    rather than as a byte-at-a-time loop: index [i] of the run reads
    [acc] at [length acc - dist + i mod dist].  [lz_overlap] and
    [lz_overlap2] pin that against worked examples.

    [LzEnd] STOPS resolution and returns what has been produced so far
    ([resolve_lz_end]); symbols after it are ignored.  A reference with
    [dist = 0] or [dist > length acc] fails ([resolve_lz_bad_dist]).

    NOT proved here: that this closed form agrees with a sequential
    byte-at-a-time copy.  No L0 client needs it, and asserting it without
    a lemma would violate this file's discipline. *)

Inductive lz_sym : Set :=
| LzLit (b : Z)
| LzRef (len dist : nat)
| LzEnd.

Definition lz_copy (acc : list Z) (len dist : nat) : list Z :=
  map (fun i => nth (length acc - dist + i mod dist) acc 0%Z) (seq 0 len).

Fixpoint resolve_lz (syms : list lz_sym) (acc : list Z) : option (list Z) :=
  match syms with
  | [] => Some acc
  | LzLit b :: tl => resolve_lz tl (acc ++ [b])
  | LzEnd :: _ => Some acc
  | LzRef len dist :: tl =>
      if (dist =? 0) || (length acc <? dist) then None
      else resolve_lz tl (acc ++ lz_copy acc len dist)
  end.

Lemma lz_copy_length : forall acc len dist, length (lz_copy acc len dist) = len.
Proof. intros; unfold lz_copy; rewrite length_map, length_seq; reflexivity. Qed.

(** One more copied byte at a time, for clients that must induct. *)
Lemma lz_copy_S : forall acc len dist,
  lz_copy acc (S len) dist
  = lz_copy acc len dist ++ [nth (length acc - dist + len mod dist) acc 0%Z].
Proof.
  intros acc len dist. unfold lz_copy.
  rewrite seq_S, map_app. cbn [map]. rewrite Nat.add_0_l. reflexivity.
Qed.

Lemma resolve_lz_nil : forall acc, resolve_lz [] acc = Some acc.
Proof. reflexivity. Qed.

Lemma resolve_lz_end : forall tl acc, resolve_lz (LzEnd :: tl) acc = Some acc.
Proof. reflexivity. Qed.

Lemma resolve_lz_bad_dist : forall len dist tl acc,
  dist = 0 \/ length acc < dist ->
  resolve_lz (LzRef len dist :: tl) acc = None.
Proof.
  intros len dist tl acc H. cbn [resolve_lz].
  replace ((dist =? 0) || (length acc <? dist)) with true; [reflexivity|].
  symmetry. apply orb_true_iff. destruct H as [->|H].
  - left. reflexivity.
  - right. apply Nat.ltb_lt. exact H.
Qed.

(** The accumulator is never rewritten, only extended.  Both halves of
    the round trip need this. *)
Theorem resolve_lz_extends : forall syms acc out,
  resolve_lz syms acc = Some out -> exists ext, out = acc ++ ext.
Proof.
  induction syms as [|s tl IH]; intros acc out H.
  - cbn [resolve_lz] in H. inversion H; subst. exists []. symmetry. apply app_nil_r.
  - destruct s as [b|len dist|]; cbn [resolve_lz] in H.
    + apply IH in H as [ext ->]. exists ([b] ++ ext). symmetry. apply app_assoc.
    + destruct ((dist =? 0) || (length acc <? dist)); [discriminate|].
      apply IH in H as [ext ->]. exists (lz_copy acc len dist ++ ext).
      symmetry. apply app_assoc.
    + inversion H; subst. exists []. symmetry. apply app_nil_r.
Qed.

Corollary resolve_lz_length : forall syms acc out,
  resolve_lz syms acc = Some out -> length acc <= length out.
Proof.
  intros syms acc out H. apply resolve_lz_extends in H as [ext ->].
  rewrite length_app. lia.
Qed.

(** ** 10. Computational pins

    These are the file's real defences.  A comment cannot catch an
    MSB/LSB inversion or an off-by-one in the [count_len]/[nc]/offset
    chain; [reflexivity] against RFC 1951's own worked example can. *)

(** *** Bit order *)

(** [6 = 0b110].  MSB first the codeword is [1;1;0]; LSB first the data
    element is [0;1;1].  They are different lists, and the file says so
    by computation. *)
Example code_bits_msb_first : code_bits 6%Z 3 = [true; true; false].
Proof. reflexivity. Qed.

Example write_bits_lsb_first : write_bits 3 6%Z = [false; true; true].
Proof. reflexivity. Qed.

Example code_bits_is_not_write_bits : code_bits 6%Z 3 <> write_bits 3 6%Z.
Proof. discriminate. Qed.

Example code_bits_rev_write_bits_6 : code_bits 6%Z 3 = rev (write_bits 3 6%Z).
Proof. reflexivity. Qed.

(** *** RFC 1951 §3.2.2, the standard's own worked example

    Lengths [[3;3;3;3;3;2;4;4]] for symbols A..H must produce
    [010 011 100 101 110 00 1110 1111].  This checks
    [count_len] -> [nc] -> [code_offset] -> [code_bits] end to end
    against the standard rather than against itself. *)

Definition rfc_lengths : list nat := [3; 3; 3; 3; 3; 2; 4; 4].

Example rfc_valid : valid_lengths_b rfc_lengths 4 = true.
Proof. reflexivity. Qed.

Example rfc_nc : map (nc rfc_lengths) [0; 1; 2; 3; 4] = [0; 0; 0; 2; 14].
Proof. reflexivity. Qed.

Example rfc_codes :
  map (code_for rfc_lengths 4) [0; 1; 2; 3; 4; 5; 6; 7]
  = [ Some [false; true;  false];
      Some [false; true;  true];
      Some [true;  false; false];
      Some [true;  false; true];
      Some [true;  true;  false];
      Some [false; false];
      Some [true;  true;  true; false];
      Some [true;  true;  true; true] ].
Proof. reflexivity. Qed.

Example rfc_out_of_range : code_for rfc_lengths 4 8 = None.
Proof. reflexivity. Qed.

(** Decoding [00 1110] finds F (symbol 5) and leaves [1110] behind. *)
Example rfc_decode_F :
  hdecode (code_table rfc_lengths 4) [false; false; true; true; true; false]
  = Some (5, [true; true; true; false]).
Proof. reflexivity. Qed.

Example rfc_decode_G :
  hdecode (code_table rfc_lengths 4) [true; true; true; false; false]
  = Some (6, [false]).
Proof. reflexivity. Qed.

(** NON-VACUITY.  [canonical_prefix_free] and [hdecode_code_for] are
    universally quantified over [ValidLengths] codes; these two discharge
    that hypothesis on the standard's own example, so the theorems are
    known to say something about at least one real code. *)
Example rfc_prefix_free : PrefixFreeTable (code_table rfc_lengths 4).
Proof. apply code_table_prefix_free, valid_lengths_b_true. reflexivity. Qed.

Example rfc_roundtrip :
  hdecode (code_table rfc_lengths 4) ([false; true; false] ++ [true; true])
  = Some (0, [true; true]).
Proof.
  apply hdecode_code_for with (maxBits := 4).
  - apply valid_lengths_b_true. reflexivity.
  - reflexivity.
Qed.

(** *** Absent symbols

    [[0;2;0;3;3;1]] has two unused symbols.  The RFC's [bl_count[0] = 0]
    fixup makes [nc 3 = 6]; feeding the raw histogram in instead would
    give [22], which — by [code_bits_mod] — yields the SAME codewords, so
    only this [nc] pin catches it. *)

Definition zero_lengths : list nat := [0; 2; 0; 3; 3; 1].

Example zero_lengths_valid : valid_lengths_b zero_lengths 3 = true.
Proof. reflexivity. Qed.

Example nc_ignores_zero_lengths : map (nc zero_lengths) [1; 2; 3] = [0; 2; 6].
Proof. reflexivity. Qed.

Example zero_lengths_codes :
  map (code_for zero_lengths 3) [0; 1; 2; 3; 4; 5]
  = [ None;
      Some [true; false];
      None;
      Some [true; true; false];
      Some [true; true; true];
      Some [false] ].
Proof. reflexivity. Qed.

(** *** [maxBits] is load bearing

    Two codes of length 8 are fine under a 9-bit (or 15-bit) budget and
    illegal under the code-length tree's 7-bit budget.  A default would
    hide this. *)

Example maxbits_matters_9 : valid_lengths_b [8; 8] 9 = true.
Proof. reflexivity. Qed.

Example maxbits_matters_7 : valid_lengths_b [8; 8] 7 = false.
Proof. reflexivity. Qed.

(** Kraft is an INEQUALITY: zlib's one-symbol distance code is valid. *)
Example valid_lengths_incomplete : valid_lengths_b [1] 7 = true.
Proof. reflexivity. Qed.

Example valid_lengths_oversubscribed : valid_lengths_b [1; 1; 1] 7 = false.
Proof. reflexivity. Qed.

(** *** LZ77 *)

(** The overlapping run [dist = 1]: one byte repeated. *)
Example lz_overlap : resolve_lz [LzLit 65%Z; LzRef 3 1] [] = Some [65; 65; 65; 65]%Z.
Proof. reflexivity. Qed.

(** [dist = 2], [len = 5]: the two-byte pattern repeats past its own end. *)
Example lz_overlap2 :
  resolve_lz [LzLit 1%Z; LzLit 2%Z; LzRef 5 2; LzEnd] [] = Some [1; 2; 1; 2; 1; 2; 1]%Z.
Proof. reflexivity. Qed.

Example lz_no_history : resolve_lz [LzRef 2 1] [] = None.
Proof. reflexivity. Qed.

Example lz_end_stops : resolve_lz [LzLit 7%Z; LzEnd; LzLit 9%Z] [] = Some [7]%Z.
Proof. reflexivity. Qed.
