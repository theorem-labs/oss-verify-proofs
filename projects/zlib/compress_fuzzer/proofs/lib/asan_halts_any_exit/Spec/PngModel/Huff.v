(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.Huff — the declarative canonical-Huffman / LZ77 layer.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.Base], [Spec.PngModel.Bits] and Stdlib.

    The sibling of [Bits.v].  This is the SPECIFICATION side of the
    Huffman layer: what a canonical DEFLATE code IS, per RFC 1951 §3.2.2,
    and what it means to decode with one.  The OPERATIONAL side — the
    [inftrees.c] table builder, [inflate.c]'s state machine, the [ZBitsIn]
    bit reader — is separate work in different files.  Nothing
    here mentions, imports, or depends on any of them; the refinement
    between the two is stated in a separate bridge module (compare
    [Spec.PngModel.ZBitsBridge], which does exactly that for the bit
    reader).  This file must never grow a dependency on
    [Inftrees]/[Inflate]/[InflateFast]/[ZBitsIn]/[Trees]/[Deflate].

    TWO BIT ORDERS COEXIST HERE, AND CONFLATING THEM IS THE CLASSIC
    DEFLATE BUG.

      - The bit STREAM ([Bits.byte_bits], [Bits.read_bits],
        [Bits.write_bits]) is LSB first: RFC 1951 §3.1.1's rule for data
        elements.
      - A Huffman CODEWORD ([code_bits] below) is MSB first: RFC 1951
        §3.1.1 says Huffman codes are packed starting from the most
        significant bit of the code.

    So a codeword is NOT [write_bits] of its value, and the two are pinned
    apart by computation at the bottom of this file
    ([code_bits_is_not_write_bits], [code_bits_msb_first],
    [write_bits_lsb_first]) rather than by this comment.  The exact
    relationship is a lemma: [code_bits_rev_write_bits].

    CONVENTIONS.  Bit widths, symbol indices, code-length histograms and
    Kraft sums are [nat]; the default scope of this file is [nat_scope]
    (unlike [Bits.v], which is [Z]-dominated and opens [Z_scope]).  Only
    codeword VALUES and payload BYTES are [Z].  Every definition is total,
    non-dependent and obligation-free: no [Program], no subtypes, no
    dependent [getElem] — out-of-range symbol lookups go through
    [nth_error] and return [None].

    [maxBits] IS ALWAYS AN EXPLICIT ARGUMENT and never has a default.
    DEFLATE uses 15 for the literal/length and distance trees but 7 for
    the code-length tree; a silent 15-for-7 would let an oversubscribed
    code-length tree validate.  [maxbits_matters_9] / [maxbits_matters_7]
    pin that the argument is load bearing.

    DISCIPLINE.  Every claim any comment in this file makes is stated as a
    lemma below it.  Where a fact is merely NOT proved here, the comment
    says so explicitly rather than asserting it in passing. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Bits.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Huff () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes3nat00I47Corelib4Init9Datatypes4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff<ValidLengthsI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff8code_forK47Corelib4Init9Datatypes6option01C47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff9is_prefixK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool02K47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff>code_for_valueI47Corelib4Init5Logic2ex00I47Corelib4Init5Logic3and00C46Stdlib5Lists4List9nth_errorI47Corelib4Init5Peano2le00K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C47Corelib4Init3Nat3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff2ncC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff;code_offsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff8bl_countC47Corelib4Init5Peano2ltC56Stdlib5Arith8PeanoNat3Nat3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff9code_bitsC56Stdlib6ZArith6BinInt1Z6of_natI47Corelib4Init5Logic5False00C47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses9not_morphC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K47Corelib7Numbers7BinNums8positive02K46Stdlib9micromega5Tauto8GFormula05C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff;two_pow_natC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff@is_prefix_lengthC47Corelib4Init9Datatypes6lengthC47Corelib4Init5Logic6eq_indC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff@code_bits_lengthC56Stdlib5Arith8PeanoNat3Nat6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4HuffBis_prefix_true_iffC46Stdlib5Lists4List:length_appK47Corelib4Init9Datatypes4list02C46Stdlib9micromega;ZifyClasses5mkappC56Stdlib6ZArith4Znat5Nat2Z8inj_succK46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula03C46Stdlib5Lists4List9app_nil_rC47Corelib4Init5Logic6eq_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff=code_bits_injC46Stdlib9micromega;ZifyClasses;rew_iff_revC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff?code_offset_injK46Stdlib9micromega5Tauto8GFormula07C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff@is_prefix_firstnC47Corelib5Lists7ListDef6firstnC56Stdlib6ZArith6BinInt1Z3divC47Corelib4Init3Nat3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff@code_bits_firstnK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z7div_posC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic8iff_reflC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1ZBdiv_lt_upper_boundC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z9pow_add_rC56Stdlib6ZArith6BinInt1Z?mul_succ_div_gtC46Stdlib9micromega;ZifyClasses9and_morphC47Corelib4Init3Nat3mulC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff?two_pow_mul_natC56Stdlib5Arith8PeanoNat3Nat3mulC56Stdlib6ZArith4Znat5Nat2Z7inj_mulC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC47Corelib7Program6Basics4flipC47Corelib7Program6Basics4implC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClassesCPreOrder_TransitiveC56Stdlib5Arith8PeanoNat3Nat;le_preorderC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes?RelationClassesBPreOrder_ReflexiveC47Corelib7Classes9Morphisms@reflexive_properC47Corelib7Classes9MorphismsJreflexive_eq_dom_reflexiveC47Corelib7Classes?RelationClasses<eq_ReflexiveC47Corelib7Classes9Morphisms?eq_proper_proxyC47Corelib7Classes?RelationClasses8symmetryC47Corelib7Classes?RelationClasses<eq_SymmetricC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff;nc_mono_powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff7nc_succK46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz03".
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
  ltac2:(KReplay.run1 (kr_t_Huff ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3g0000S10g000PS11O1Q11Q11Q11Q10g000oS12O1Q10Q12O1g001Of5f4O2g002oS13g003IS14Q10Q12O1O1S15g003kS16f6f5f4O3g005GS17Q10Q12O1f2O2S18O3Q13Q15Q16f7f6f4O3Q18O3g005iS19Q13Q11f6f5O3O1g006BS1:f5f4O2Q12g007_S1;Q12f0O2Q13Q12Q1:f6f5O2f0O3Q12Q13Q12Q1:f8f7O2f0O3Q13Q12f1g0089S1<O3i202HppB1120f1Q13Q12Q1:f7f6O2S1=g008YS1>O3g0099Q13Q12Q1>Q1<O3g009XS1?f<f;f:f8f6f5O6g00;:S1@Q11Q11Q1@Q11Q11g00;TS1AQ13Q14Q11O1g00;oS1BQ11f>f<O3Q17Q11f1O2S1CO3Q1Ag00<MS1Dg00<gS1Eg00=FS1FO1f1O2S1GQ1AQ1Df1f=O2Q1AQ13Q11f0g00=eS1Hg00><S1If>f1O2S1Jg00?RS1Kf>f<f1O3O2O3Q1AQ1DQ1Jf0O2Q1AQ1DQ1Hf0Q1EQ1FO1O2S1LQ1HQ1Jg00A1S1Mf>f1O2O2O2Q1Ag00BMS1Nf0g00BeS1OQ1EQ1EQ1FO1O1S1Pf1O2O2S1QQ13Q10Q12O1f:g00CES1Rg00DbS1Sf0O1f1O2S1TO3O2O2O2O2O2O2O2i211vpB0121O2i223lenpB0122O2Q1@Q11Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11f?f=O3Q1CO3Q1AQ1GQ1AQ1Df1f>O2Q1AQ13Q11f0Q1HQ1If?f1O2S1UQ1Kf?f=f1O3O2O3Q1AQ1DQ1Uf0O2Q1AQ1DQ1LQ1HQ1UQ1Mf?f1O2O2O2Q1AQ1QQ13Q10Q12O1f;Q1TO3O2O2O2O2O2O2O2pB0121O2pB0122g00EBS1Vf0Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fAf?O3Q1CO3Q1AQ1GQ1AQ1Df1f@O2Q1AQ13Q11f0Q1HQ1IfAf1O2S1WQ1KfAf?f1O3O2O3Q1AQ1DQ1Wf0O2Q1AQ1DQ1LQ1HQ1WQ1MfAf1O2O2O2Q1AQ1QQ13Q10Q12O1f=Q1TO3O2O2O2O2O2O2O2pB0121O2Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fBf@O3Q17Q11f2O2S1XO3Q1AQ1DQ1EQ1FO1f2O2S1YQ1AQ1Df2fAO2Q1AQ13Q11f0Q1HQ1IfBf2O2S1ZQ1KfBf@f2O3O2O3Q1AQ1DQ1Zf0O2Q1AQ1DQ1LQ1HQ1ZQ1MfBf2O2O2O2Q1AQ1Nf0Q1OQ1Pf2O2O2S1[Q13Q10Q12O1f>Q1RQ1Sf0O1f2O2S1\O3O2O2O2O2O2O2O2pB0121Q1Vf0Q11Q1AQ13Q14Q11O1Q1BQ11fDfBO3Q17Q11f4O2S1]O3Q1AQ1DQ1EQ1FO1f4O2S1^Q1AQ1Df4fCO2Q1AQ13Q11f0Q1HQ1IfDf4O2S1_Q1KfDfBf4O3O2O3Q1AQ1DQ1_f0O2Q1AQ1DQ1LQ1HQ1_Q1MfDf4O2O2O2Q1AQ1Nf0Q1OQ1Pf4O2O2S1`Q13Q10Q12O1f@Q1RQ1Sf0O1f4O2S1aO3O2O2O2O2O2O2O2Q1AQ13Q14Q11O1Q1BQ11fEfCO3Q17Q11f5O2S1bO3Q1AQ1DQ1EQ1FO1f5O2S1cQ1AQ1Df5fDO2Q1AQ13Q11f1Q1HQ1IfEf5O2S1dQ1KfEfCf5O3O2O3Q1AQ1DQ1df1O2Q1AQ1DQ1Hf1Q1EQ1FO1O2S1eQ1HQ1dQ1MfEf5O2O2O2Q1AQ1Nf1Q1OQ1Pf5O2O2S1fQ13Q10Q12O1fAQ1RQ1Sf1O1f5O2S1gO3O2O2O2O2O2O2Q1Vf0Q13Q14Q11O1Q1BQ11fGfEO3Q17Q11f7O2S1hO3Q1AQ1DQ1EQ1FO1f8O2S1iQ1AQ1Df8fGO2Q1AQ13Q11f4Q1HQ1IfHf8O2S1jQ1KfHfFf8O3O2O3Q1AQ1DQ1jf4O2Q1AQ1DQ1Hf4Q1EQ1FO1O2S1kQ1HQ1jQ1MfHf8O2O2O2Q1AQ1Nf4Q1OQ1Pf8O2O2S1lQ13Q10Q12O1fDQ1RQ1Sf4O1f8O2S1mO3O2O2O2O2O2O2Q1AQ1DQ1EQ1FO1f9O2S1nQ1AQ1Df9fHO2Q1AQ13Q11f5Q1HQ1IfIf9O2S1oQ1KfIfGf9O3O2O3Q1AQ1DQ1of5O2Q1AQ1DQ1Hf5Q1EQ1FO1O2S1pQ1HQ1oQ1MfIf9O2O2O2Q1AQ1Nf5Q1OQ1Pf9O2O2S1qQ13Q10Q12O1fEQ1RQ1Sf5O1f9O2S1rO3O2O2O2O2O2Q1Vf0Q1DQ1EQ1FO1f;O2S1sQ1AQ1Df<fKO2Q1AQ13Q11f8Q1HQ1IfLf<O2S1tQ1KfLfJf<O3O2O3Q1AQ1DQ1tf8O2Q1AQ1DQ1Hf8Q1EQ1FO1O2S1uQ1HQ1tQ1MfLf<O2O2O2Q1AQ1Nf8Q1OQ1Pf<O2O2S1vQ13Q10Q12O1fHQ1RQ1Sf8O1f<O2S1wO3O2O2O2O2O2Q1AQ1Df=fLO2Q1AQ13Q11f9Q1HQ1IfMf=O2S1xQ1KfMfKf=O3O2O3Q1AQ1DQ1xf9O2Q1AQ1DQ1Hf9Q1EQ1FO1O2S1yQ1HQ1xQ1MfMf=O2O2O2Q1AQ1Nf9Q1OQ1Pf=O2O2S1zQ13Q10Q12O1fIQ1RQ1Sf9O1f=O2S1{O3O2O2O2O2Q1Vf0Q1Df?fNO2Q1AQ13Q11f<Q1HQ1IfPf@O2S1|Q1KfPfNf@O3O2O3Q1AQ1DQ1|f<O2Q1AQ1DQ1Hf<Q1EQ1FO1O2S1}Q1HQ1|Q1MfPf@O2O2O2Q1AQ1Nf<Q1OQ1Pf@O2O2S1~Q13Q10Q12O1fLQ1RQ1Sf<O1f@O2S20O3O2O2O2O2Q1AQ13Q11f=Q1HQ1IfQfAO2S21Q1KfQfOfAO3O2O3Q1AQ1DQ21f=O2Q1AQ1DQ1Hf=Q1EQ1FO1O2S22Q1HQ21Q1MfQfAO2O2O2Q1AQ1Nf=Q1OQ1PfAO2O2S23Q13Q10Q12O1fMQ1RQ1Sf=O1fAO2S24O3O2O2O2Q1Vf0Q13Q11f?Q1HQ1IfSfCO2Q1KfSfQfCO3O2O3Q1AQ1DQ1IfTfDO2S25f@O2Q1AQ1DQ1Hf@Q1EQ1FO1O2S26Q1HQ25Q1MfTfDO2O2O2Q1AQ1Nf@Q1OQ1PfDO2O2S27Q13Q10Q12O1fPQ1RQ1Sf@O1fDO2S28O3O2O2O2Q1AQ1DQ1IfUfEO2S29fAO2Q1AQ1DQ1HfAQ1EQ1FO1O2S2:Q1HQ29Q1MfUfEO2O2O2Q1AQ1NfAQ1OQ1PfEO2O2S2;Q13Q10Q12O1fQQ1RQ1SfAO1fEO2S2<O3O2O2Q1Vf0Q1DQ1IfWfGO2fCO2Q1AQ1DQ1HfDQ1EQ1FO1O2S2=Q1HQ1IfXfHO2Q1MfXfHO2O2O2Q1AQ1NfDQ1OQ1PfHO2O2S2>Q13Q10Q12O1fTQ1RQ1SfDO1fHO2S2?O3O2O2Q1AQ1DQ1HfEQ1EQ1FO1O2S2@Q1HQ1IfYfIO2Q1MfYfIO2O2O2Q1AQ1NfEQ1OQ1PfIO2O2S2AQ13Q10Q12O1fUQ1RQ1SfEO1fIO2S2BO3O2Q1Vf0Q1DQ1HfGQ1EQ1FO1O2S2CQ1HQ1If[fKO2Q1Mf[fKO2O2O2Q1AQ1NfHQ1OQ1PfLO2O2S2DQ13Q10Q12O1fXQ1RQ1SfHO1fLO2S2EO3O2Q1AQ1NfIQ1OQ1PfMO2O2S2FQ13Q10Q12O1fYQ1RQ1SfIO1fMO2S2GO3Q1Vf0Q1NfKQ1OQ1PfOO2O2S2HQ13Q10Q12O1f\Q1RQ1SfLO1fPO2S2IO3Q1?faf`f^f\f[fYO6Q1@Q11Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fcf`O3Q1CO3Q1AQ1GQ1AQ1Df1fbO2Q1AQ13Q11f0Q1HQ1Ifcf1O2S2JQ1Kfcf`f1O3O2O3Q1AQ1DQ2Jf0O2Q1AQ1DQ1LQ1HQ2JQ1Mfcf1O2O2O2Q1AQ1QQ13Q10Q12O1f^Q1TO3O2O2O2O2O2O2O2pB0121O2pB0122O2Q1@Q11Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fdfaO3Q1CO3Q1AQ1GQ1AQ1Df1fcO2Q1AQ13Q11f0Q1HQ1Ifdf1O2S2KQ1Kfdfaf1O3O2O3Q1AQ1DQ2Kf0O2Q1AQ1DQ1LQ1HQ2KQ1Mfdf1O2O2O2Q1AQ1QQ13Q10Q12O1f_Q1TO3O2O2O2O2O2O2O2pB0121O2pB0122Q1Vf0Q11Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fffcO3Q1CO3Q1AQ1GQ1AQ1Df1feO2Q1AQ13Q11f0Q1HQ1Ifff1O2S2LQ1Kfffcf1O3O2O3Q1AQ1DQ2Lf0O2Q1AQ1DQ1LQ1HQ2LQ1Mfff1O2O2O2Q1AQ1QQ13Q10Q12O1faQ1TO3O2O2O2O2O2O2O2pB0121O2Q1@Q11Q11Q1AQ13Q14Q11O1Q1BQ11fgfdO3Q1XO3Q1AQ1YQ1AQ1Df2ffO2Q1AQ13Q11f0Q1HQ1Ifgf2O2S2MQ1Kfgfdf2O3O2O3Q1AQ1DQ2Mf0O2Q1AQ1DQ1LQ1HQ2MQ1Mfgf2O2O2O2Q1AQ1[Q13Q10Q12O1fbQ1\O3O2O2O2O2O2O2O2pB0121Q1Vf0Q11Q1AQ13Q14Q11O1Q1BQ11fiffO3Q1]O3Q1AQ1^Q1AQ1Df4fhO2Q1AQ13Q11f0Q1HQ1Ifif4O2S2NQ1Kfifff4O3O2O3Q1AQ1DQ2Nf0O2Q1AQ1DQ1LQ1HQ2NQ1Mfif4O2O2O2Q1AQ1`Q13Q10Q12O1fdQ1aO3O2O2O2O2O2O2O2Q1AQ13Q14Q11O1Q1BQ11fjfgO3Q1bO3Q1AQ1cQ1AQ1Df5fiO2Q1AQ13Q11f1Q1HQ1Ifjf5O2S2OQ1Kfjfgf5O3O2O3Q1AQ1DQ2Of1O2Q1AQ1DQ1eQ1HQ2OQ1Mfjf5O2O2O2Q1AQ1fQ13Q10Q12O1feQ1gO3O2O2O2O2O2O2Q1Vf0Q13Q14Q11O1Q1BQ11flfiO3Q1hO3Q1AQ1iQ1AQ1Df8flO2Q1AQ13Q11f4Q1HQ1Ifmf8O2S2PQ1Kfmfjf8O3O2O3Q1AQ1DQ2Pf4O2Q1AQ1DQ1kQ1HQ2PQ1Mfmf8O2O2O2Q1AQ1lQ13Q10Q12O1fhQ1mO3O2O2O2O2O2O2Q1AQ1nQ1AQ1Df9fmO2Q1AQ13Q11f5Q1HQ1Ifnf9O2S2QQ1Kfnfkf9O3O2O3Q1AQ1DQ2Qf5O2Q1AQ1DQ1pQ1HQ2QQ1Mfnf9O2O2O2Q1AQ1qQ13Q10Q12O1fiQ1rO3O2O2O2O2O2Q1Vf0Q1sQ1AQ1Df<fpO2Q1AQ13Q11f8Q1HQ1Ifqf<O2S2RQ1Kfqfnf<O3O2O3Q1AQ1DQ2Rf8O2Q1AQ1DQ1uQ1HQ2RQ1Mfqf<O2O2O2Q1AQ1vQ13Q10Q12O1flQ1wO3O2O2O2O2O2Q1AQ1Df=fqO2Q1AQ13Q11f9Q1HQ1Ifrf=O2S2SQ1Kfrfof=O3O2O3Q1AQ1DQ2Sf9O2Q1AQ1DQ1yQ1HQ2SQ1Mfrf=O2O2O2Q1AQ1zQ13Q10Q12O1fmQ1{O3O2O2O2O2Q1Vf0Q1Df?fsO2Q1AQ13Q11f<Q1HQ1Ifuf@O2S2TQ1Kfufrf@O3O2O3Q1AQ1DQ2Tf<O2Q1AQ1DQ1}Q1HQ2TQ1Mfuf@O2O2O2Q1AQ1~Q13Q10Q12O1fpQ20O3O2O2O2O2Q1AQ13Q11f=Q1HQ1IfvfAO2S2UQ1KfvfsfAO3O2O3Q1AQ1DQ2Uf=O2Q1AQ1DQ22Q1HQ2UQ1MfvfAO2O2O2Q1AQ23Q13Q10Q12O1fqQ24O3O2O2O2Q1Vf0Q13Q11f?Q1HQ1IfxfCO2Q1KfxfufCO3O2O3Q1AQ1DQ1IfyfDO2S2Vf@O2Q1AQ1DQ26Q1HQ2VQ1MfyfDO2O2O2Q1AQ27Q13Q10Q12O1ftQ28O3O2O2O2Q1AQ1DQ1IfzfEO2S2WfAO2Q1AQ1DQ2:Q1HQ2WQ1MfzfEO2O2O2Q1AQ2;Q13Q10Q12O1fuQ2<O3O2O2Q1Vf0Q1DQ1If|fGO2fCO2Q1AQ1DQ2=Q1HQ1If}fHO2Q1Mf}fHO2O2O2Q1AQ2>Q13Q10Q12O1fxQ2?O3O2O2Q1AQ1DQ2@Q1HQ1If~fIO2Q1Mf~fIO2O2O2Q1AQ2AQ13Q10Q12O1fyQ2BO3O2Q1Vf0Q1DQ2CQ1HQ1Ip+01AfKO2Q1Mp+01AfKO2O2O2Q1AQ2DQ13Q10Q12O1f|Q2EO3O2Q1AQ2FQ13Q10Q12O1f}Q2GO3Q1Vf0Q2HQ13Q10Q12O1p+01AQ2IO3g00E_S2XQ10Q12O1Q1RQ1SfrO1fvO2S2YQ10Q12O1Q13Q12Q1:f0p+01CO2Q1>O3Q1VpB1120i233cw1pB0123Q13Q12Q1:Q2Yp+01BO2Q1>O3Q2XQ10Q12O1Q1RQ1SfNO1fRO2S2ZQ10Q12O1Q13Q12Q1:Q1RQ1SftO1fxO2f0O2Q1>O3Q1VpB1120i243cw2pB0124Q13Q12Q1:Q1RQ1SfsO1fwO2Q2ZO2Q1>O3Q2Xg00F=S2[Q1SQ1OQ1PfxO2O1Q2[Q1Ag00F[S2\g00G7S2]Q1SfuO1O2g00GUS2^Q1SfuO1f0O2O2i251zpB0125g00H1S2_Q19Q13Q11p+01Gp+01FO3S2`O1Q19Q13Q2[Q1Sp+01GO1Q1Sp+01FO1O3S2aO1S2bg00HXS2cQ2`Q2ag00IAS2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q11Q11g00IfQ13Q2[Q1Sf1O1Q1Sf0O1O3Q13Q11f1f0O3g00JCf1f0O2O3i261ypB0126i271xpB0127S2ep+01GQ1Sp+01GO1Q1;Q2[Q1Sp+01GO1O2S2fp+01FQ1Sp+01FO1Q1;Q2[Q1Sp+01FO1O2S2gO<O3p+01@O4Q2bQ2_Q1NfPQ1OQ1PfTO2S2hO2Q2^Q1SfPO1Q1SQ2hO1S2iO2S2jQ2dQ11Q2[Q1NQ1SQ2^g00JfS2kfPQ1SfPO1Q1;Q2[Q1SfPO1O2Q2hQ2iQ1;Q2[Q2iO2O<f4O4Q2jQ2_Q1DQ1HfQQ1EQ1FO1O2S2lQ1HQ1Ip+01KfUO2S2mQ1Mp+01KfUO2S2nO2S2oO2Q2\g00KHS2pQ1SfQO1g00KeS2qg00LCS2rO1O2S2sQ2pQ1SQ2mO1S2tQ1SQ2nO1S2uO2S2vO2S2wQ2dQ11Q2[Q1DQ1SQ2\g00LhS2xQ2lQ2sg00MJS2yQ11Q11Q11Q2[Q2[Q2[g00N0S2zQ1SQ1SQ1SQ2pg00NPS2{fQQ1SfQO1Q1;Q2[Q1SfQO1O2S2|Q1EQ1FO1Q2qQ2rO1Q1;Q2[Q2qQ2rO1O2S2}OBQ2oQ2vQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q2mQ2tQ1;Q2[Q2tO2Q2nQ2uQ1;Q2[Q2uO2OBO<f9O4Q2wQ2_Q1DQ1Ip+01LfVO2S2~fRO2Q2\Q1SQ2~O1S30Q1SfRO1O2S31Q2dQ11Q2[Q1DQ1SQ2\Q2xQ2~Q30Q1;Q2[Q30O2S32fRQ1SfRO1Q1;Q2[Q1SfRO1O2S33O<f>O4Q31Q2_Q13Q11fSQ1HQ1Ip+01MfWO2S34Q1Kp+01Mp+01JfWO3S35O2S36O3Q13Q2[Q1SfSO1Q2pQ1SQ34O1S37Q1SQ35O1S38O2S39O3S3:Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efSQ1SfSO1Q1;Q2[Q1SfSO1O2S3;Q36Q39Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q34Q37Q1;Q2[Q37O2S3<Q35Q38Q1;Q2[Q38O2OBO<fCO4Q3:Q2_Q1DfXp+01MO2Q2\Q1SfXO1Q1Sp+01MO1O2S3=Q2dQ11Q2[Q1DQ1SQ2\Q2xfXQ1SfXO1Q1;Q2[Q1SfXO1O2S3>p+01MQ1Sp+01MO1Q1;Q2[Q1Sp+01MO1O2S3?O<fHO4Q3=Q2_Q1DQ1EQ1FO1fYO2Q2\Q2qQ2rO1Q1SfYO1O2S3@Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}fYQ1SfYO1Q1;Q2[Q1SfYO1O2S3AO<fMO4Q3@Q2_Q1Nf{Q1OQ1Pp+01@O2S3BO2Q2^Q1Sf{O1Q1SQ3BO1S3CO2S3DQ2dQ11Q2[Q1NQ1SQ2^Q2kf{Q1Sf{O1Q1;Q2[Q1Sf{O1O2Q3BQ3CQ1;Q2[Q3CO2O<f_O4Q3DQ2_Q1DQ1Hf|Q1EQ1FO1O2S3EQ1HQ1Ip+01Qp+01AO2S3FQ1Mp+01Qp+01AO2S3GO2S3HO2Q2\Q2pQ1Sf|O1Q2qQ2rO1O2S3IQ2pQ1SQ3FO1S3JQ1SQ3GO1S3KO2S3LO2S3MQ2dQ11Q2[Q1DQ1SQ2\Q2xQ3EQ3IQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{f|Q1Sf|O1Q1;Q2[Q1Sf|O1O2S3NQ1EQ1FO1Q2qQ2rO1Q2}OBQ3HQ3LQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q3FQ3JQ1;Q2[Q3JO2Q3GQ3KQ1;Q2[Q3KO2OBO<fdO4Q3MQ2_Q1DQ1Ip+01Rp+01BO2S3Of}O2Q2\Q1SQ3OO1S3PQ1Sf}O1O2S3QQ2dQ11Q2[Q1DQ1SQ2\Q2xQ3OQ3PQ1;Q2[Q3PO2S3Rf}Q1Sf}O1Q1;Q2[Q1Sf}O1O2S3SO<fiO4Q3QQ2_Q13Q11f~Q1HQ1Ip+01Sp+01CO2S3TQ1Kp+01Sp+01Qp+01CO3S3UO2S3VO3Q13Q2[Q1Sf~O1Q2pQ1SQ3TO1S3WQ1SQ3UO1S3XO2S3YO3S3ZQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ef~Q1Sf~O1Q1;Q2[Q1Sf~O1O2S3[Q3VQ3YQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q3TQ3WQ1;Q2[Q3WO2S3\Q3UQ3XQ1;Q2[Q3XO2OBO<fnO4Q3ZQ2_Q1Dp+01Dp+01SO2Q2\Q1Sp+01DO1Q1Sp+01SO1O2S3]Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01DQ1Sp+01DO1Q1;Q2[Q1Sp+01DO1O2S3^p+01SQ1Sp+01SO1Q1;Q2[Q1Sp+01SO1O2S3_O<fsO4Q3]Q2_Q1DQ1EQ1FO1p+01EO2Q2\Q2qQ2rO1Q1Sp+01EO1O2S3`Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01EQ1Sp+01EO1Q1;Q2[Q1Sp+01EO1O2S3aO<fxO4Q3`g00O3S3bQ1Ip+01Vp+01FO2S3cO1Q2\Q2]Q1SQ3cO1O2Q3bp+01UO1Q2\Q2]Q1Sp+01UO1O2S3dQ3bp+01UO1Q3dQ3bQ1Kp+01Yp+01Wp+01IO3S3eO1S3fQ2\Q2]Q1SQ3eO1O2S3gQ3bQ1Kp+01Zp+01WfdO3S3hO1S3iQ2\Q2]Q1SQ3hO1S3jO2S3kQ3bp+01GO1Q2\Q2]Q1Sp+01GO1O2Q3bQ1Mp+01\ffO2S3lO1Q2\Q2]Q1SQ3lO1O2Q3bQ1Mp+01]p+01MO2S3mO1Q2\Q2]Q1SQ3mO1S3nO2Q3bfdO1Q2\Q2]Q1SfdO1O2Q3bp+01OO1Q2\Q2]Q1Sp+01OO1O2Q3bQ1OQ1PfjO2S3oO1Q2\Q2]Q1SQ3oO1O2Q3bp+01`O1Q2\Q2]Q1Sp+01`O1O2S3pQ3bQ1OQ1Pp+01RO2S3qO1Q2\Q2]Q1SQ3qO1S3rO2Q3bfmO1Q2\Q2]Q1SfmO1O2Q3bQ1Ip+01dfnO2S3sO1Q2\Q2]Q1SQ3sO1S3tO2Q2[Q2[g00OXS3ug00P8S3vO1Q10Q3vO1g00PdS3wQ2[g00QBS3xQ2[f2O2S3yf1g00Q`S3zQ2[O1O4S3{g00R>S3|Q2[O1g00R\S3}g00S@S3~Q2[O1g00SkS40g00TJS41Q41g00TjS42g00UJS43Q3~Q2[O1Q40Q41Q41Q42g00UnS44Q2[g00VYS45Q2[Q2]O2S46g00W<S47g00WcS48Q2[Q2rO2S49O4g00XFS4:O7S4;g00XfS4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49g00YHS4=Q48Q2[g00YoS4>Q2rO1O2S4?O4Q4:O7S4@Q4<Q41O1g00ZTS4AQ3~Q2[O1Q40Q41Q41Q42Q4;Q4@O7O8O8g00[8Q3~Q2[O1Q42O2S4Bg00[Zf0f2Q1;Q12Q1>O2Q13Q12g00\Lf0f2O2Q1>O3dg00]8Q2[Q2]f1O3O4S4Ci284__ffpB2128i298__varmappB2129i2:5__witpB212:i2;4__x1pB012;i2<4__x2pB012<S4DQ2[Q2[Q2\Q2]f0O2S4EQ2^f1f2O2S4FQ1AQ2\Q2]f2O2Q2^f2f3O2S4GO2pB1000pB1000pB112;pB112<S4Hf0Q1SQ1OQ1Pp+01VO2O1Q1Sp+01RO1f:fEO4i2=7__arithpB212=i2>6cstr13pB212>i2?6cstr12pB212?i2@6cstr11pB212@i2A6cstr10pB212Ai2B5cstr9pB212Bi2C5cstr8pB212Ci2D5cstr7pB212Di2E5cstr6pB212Ei2F5cstr5pB212Fi2G5cstr4pB212Gi2H5cstr3pB212Hi2I5cstr2pB212Ii2J5cstr1pB212Ji2K5cstr0pB212Ki2L4cstrpB212Li2M3Ha0pB212Mi2N3Hm0pB212Ni2O5Hv1e0pB212Oi2P6Hv1lo0pB212Pi2Q6Hv1hi0pB212Qi2R5Hv1b0pB212RpB212MpB212Ni2S5Hv2e0pB212Si2T6Hv2lo0pB212Ti2U6Hv2hi0pB212Ui2V5Hv2b0pB212Vi2W4Hne0pB212Wg00]WS4IQ2qQ4>Q2rO1O1S4JQ1SfxO1O2S4Kg00^4S4LfxO1O6Q1AQ2\Q2]Q1SftO1O2S4MQ2^Q1SftO1Q4KO2O2Q2XQ2[Q2iQ2[Q1AQ2\Q2]Q1SfQO1O2Q2^Q1SfQO1f0O2O2pB0125Q2_Q19Q13Q11p+01Hp+01GO3S4NO1Q19Q13Q2[Q1Sp+01HO1Q1Sp+01GO1O3S4OO1S4PQ2cQ4NQ4OQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01HQ1Sp+01HO1Q1;Q2[Q1Sp+01HO1O2S4Qp+01GQ1Sp+01GO1Q2fO<O3p+01AO4Q4PQ2_Q1NfQQ1OQ1PfUO2S4RO2Q2^Q1SfQO1Q1SQ4RO1S4SO2S4TQ2dQ11Q2[Q1NQ1SQ2^Q2kfQQ1SfQO1Q2|Q4RQ4SQ1;Q2[Q4SO2O<f5O4Q4TQ2_Q1DQ1HfRQ1EQ1FO1O2S4UQ1HQ2~Q1Mp+01LfVO2S4VO2S4WO2Q2\Q2pQ1SfRO1Q2qQ2rO1O2S4XQ2pQ30Q1SQ4VO1S4YO2S4ZO2S4[Q2dQ11Q2[Q1DQ1SQ2\Q2xQ4UQ4XQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fRQ1SfRO1Q33Q1EQ1FO1Q2qQ2rO1Q2}OBQ4WQ4ZQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q2~Q30Q32Q4VQ4YQ1;Q2[Q4YO2OBO<f:O4Q4[Q2_Q1DQ34fSO2Q2\Q37Q1SfSO1O2S4\Q2dQ11Q2[Q1DQ1SQ2\Q2xQ34Q37Q3<fSQ1SfSO1Q3;O<f?O4Q4\Q2_Q13Q11fTQ1HQ1Ip+01NfXO2S4]Q1Kp+01Np+01KfXO3S4^O2S4_O3Q13Q2[Q1SfTO1Q2pQ1SQ4]O1S4`Q1SQ4^O1S4aO2S4bO3S4cQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efTQ1SfTO1Q1;Q2[Q1SfTO1O2Q4_Q4bQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q4]Q4`Q1;Q2[Q4`O2Q4^Q4aQ1;Q2[Q4aO2OBO<fDO4Q4cQ2_Q1DfYp+01NO2Q2\Q1SfYO1Q1Sp+01NO1O2S4dQ2dQ11Q2[Q1DQ1SQ2\Q2xfYQ1SfYO1Q3Ap+01NQ1Sp+01NO1Q1;Q2[Q1Sp+01NO1O2S4eO<fIO4Q4dQ2_Q1DQ1EQ1FO1fZO2Q2\Q2qQ2rO1Q1SfZO1O2S4fQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}fZQ1SfZO1Q1;Q2[Q1SfZO1O2S4gO<fNO4Q4fQ2_Q1Nf|Q1OQ1Pp+01AO2S4hO2Q2^Q1Sf|O1Q1SQ4hO1S4iO2S4jQ2dQ11Q2[Q1NQ1SQ2^Q2kf|Q1Sf|O1Q3NQ4hQ4iQ1;Q2[Q4iO2O<f`O4Q4jQ2_Q1DQ1Hf}Q1EQ1FO1O2S4kQ1HQ3OQ1Mp+01Rp+01BO2S4lO2S4mO2Q2\Q2pQ1Sf}O1Q2qQ2rO1O2S4nQ2pQ3PQ1SQ4lO1S4oO2S4pO2S4qQ2dQ11Q2[Q1DQ1SQ2\Q2xQ4kQ4nQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{f}Q1Sf}O1Q3SQ1EQ1FO1Q2qQ2rO1Q2}OBQ4mQ4pQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q3OQ3PQ3RQ4lQ4oQ1;Q2[Q4oO2OBO<feO4Q4qQ2_Q1DQ3Tf~O2Q2\Q3WQ1Sf~O1O2S4rQ2dQ11Q2[Q1DQ1SQ2\Q2xQ3TQ3WQ3\f~Q1Sf~O1Q3[O<fjO4Q4rQ2_Q13Q11p+01@Q1HQ1Ip+01Tp+01DO2S4sQ1Kp+01Tp+01Rp+01DO3S4tO2S4uO3Q13Q2[Q1Sp+01@O1Q2pQ1SQ4sO1S4vQ1SQ4tO1S4wO2S4xO3S4yQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01@Q1Sp+01@O1Q1;Q2[Q1Sp+01@O1O2S4zQ4uQ4xQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q4sQ4vQ1;Q2[Q4vO2Q4tQ4wQ1;Q2[Q4wO2OBO<foO4Q4yQ2_Q1Dp+01Ep+01TO2Q2\Q1Sp+01EO1Q1Sp+01TO1O2S4{Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01EQ1Sp+01EO1Q3ap+01TQ1Sp+01TO1Q1;Q2[Q1Sp+01TO1O2S4|O<ftO4Q4{Q2_Q1DQ1EQ1FO1p+01FO2Q2\Q2qQ2rO1Q1Sp+01FO1O2S4}Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01FQ1Sp+01FO1Q2gO<fyO4Q4}Q3bp+01UO1Q3dQ3bp+01UO1Q3dQ3fQ3gQ3iQ3kQ3bQ1Mp+01[feO2S4~O1Q2\Q2]Q1SQ4~O1S50O2Q3bQ1Mp+01\p+01LO2S51O1Q2\Q2]Q1SQ51O1S52O2Q3bQ1OQ1PfgO2S53O1Q2\Q2]Q1SQ53O1O2Q3bQ1OQ1Pp+01NO2S54O1Q2\Q2]Q1SQ54O1O2Q3bQ1Ip+01_fiO2S55O1Q2\Q2]Q1SQ55O1O2Q3bQ1Ip+01`p+01PO2S56O1Q2\Q2]Q1SQ56O1S57O2Q3bp+01MO1Q2\Q2]Q1Sp+01MO1O2S58Q3bfhO1Q2\Q2]Q1SfhO1O2Q3bp+01SO1Q2\Q2]Q1Sp+01SO1O2S59Q3bp+01cO1Q2\Q2]Q1Sp+01cO1O2Q3bfoO1Q2\Q2]Q1SfoO1O2S5:g00_SS5;Q4JQ1Sp+01VO1O2Q2^Q2]Q4JO2S5<Q2\Q2]Q1Sp+01WO1O2Q2^Q2]Q4IQ4JQ1Sp+01XO1O2O2pB1000pB1000Q2\Q2]Q4JO2S5=g00`;S5>g00`WS5?Q4JQ1Sp+01YO1f1O3pB0000i2X2HapB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01YO1O2O2pB1000pB112XQ4DQ4Hf0Q1SQ1OQ1PfsO2S5@O1S5AQ1SfoO1f6fMO4pB212=i2Y7__sat14pB212Yi2Z7__sat15pB212ZpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WQ4IQ4JQ1SfTO1O2S5BQ4LfTO1O6Q1AQ2\Q2]Q1SfPO1O2Q2^Q1SfPO1Q5BO2O2g00a;Q1RQ1SfvO1fzO2S5CQ1RQ1SfQO1fUO2S5Df2O3Q1Dg00b_S5EQ12Q5CO2Q5EQ12Q5DO2O2g00c?S5FQ11Q5EQ12Q1RQ1SfwO1f{O2O2Q11Q1Df0Q5EQ12Q1RQ1SfSO1fWO2O2S5GO2i2[1npB012[f0f{g00c[S5HQ1SfwO1f{O2O6Q1Df{Q5EQ12Q1RQ1SfRO1fVO2O2O2Q5FQ11Q5GQ11Q1Df}f0O2pB012[f0fWQ5HQ1SfSO1fWO2O6Q1Df|fWO2f0i2\2HLpB212\pB212\pB212\Q1DfzfUO2g00e?f{fVO2g00ebS5IQ13Q11f{fVO3S5JQ19Q5JO1O2Q5IQ13Q11f|fWO3S5KQ19Q5KO1Q1Vf0Q13Q11f}fXO3S5LQ5FQ11f~Q11Q13Q14Q11O1Q1BQ11p+01Pp+01MO3Q17Q11f0O2O3Q1GQ1Df2p+01QO2Q13Q11fYQ1HQ1Ip+01Sf3O2Q1Kp+01Sp+01Pf3O3O2O3Q1DQ1Ip+01Tf4O2fZO2Q1DQ1Hf[Q1EQ1FO1O2Q1HQ1Ip+01Uf5O2Q1Mp+01Uf5O2O2O2Q1Nf\Q1OQ1Pf6O2O2Q13Q12Q1:Q1RQ1Sp+01CO1p+01GO2Q1RQ1Sf]O1f7O2O2Q1>O3Q1AQ2\Q2]Q1Sf^O1O2Q2^Q1Sf^O1Q4IQ4JQ1Sf8O1O2O2O2Q1Dp+01If9O2Q1Vi2]3HlepB112]i2^3HZ2pB112^pB1120i2_4Hv2bpB112_i2`5Hv2hipB112`i2a5Hv2lopB112ai2b4Hv2epB112bi2c3Hm2pB112ci2d3Ha2pB112di2e3Hn2pB112ei2f2l2pB012fQ13Q14Q11O1Q1BQ11p+01Op+01LO3Q17Q11f~O2O3Q1DQ1EQ1FO1p+01@O2Q1Dp+01Ap+01PO2Q13Q11fXQ1HQ3OQ1Kp+01Rp+01Op+01BO3O2O3Q1DQ3TfYO2Q1DQ1HfZQ1EQ1FO1O2Q1HQ4sQ1Mp+01Tp+01DO2O2O2Q1Nf[Q1OQ1Pp+01EO2O2Q13Q12Q1:Q1RQ1Sp+01BO1p+01FO2Q1RQ1Sf\O1p+01FO2O2Q1>O3Q1AQ2\Q2]Q1Sf]O1O2Q2^Q1Sf]O1Q4IQ4JQ1Sp+01GO1O2S5MO2O2Q1Dp+01Hp+01HO2p+01PQ10Q12O1Q10Q12O1Q1AQ13Q12Q1:f1f0O2Q1>O3Q1@Q10Q12O1Q10Q12O1Q13Q10Q12O1f2g00fBS5NQ12f3f0O3O3i2g1rpB012gO2pB1000S5OQ1@Q10Q12O1Q10Q12O1Q13Q10Q12O1f1Q5NQ12f2f0O3O3pB012gO2Q13Q12Q1:f2f1O2Q1>O3S5PpB1000Q5PQ1@Q10Q12O1Q10Q12O1Q13Q10Q12O1f3Q5NQ12f4f0O3O3pB012gO2pB1000g00f_f1f0O2f1n2001000000120000000i2h1qpB012hi2i1ppB012iQ10Q12O1Q10Q12O1Q5OpB112hpB112if0Q1RQ1Sp+01FO1p+01JO2Q1RQ1Sf`O1p+01JO2f3O3Q1@Q10Q12O1Q10Q12O1Q13Q10Q12O1Q1RQ1SfaO1p+01KO2Q5NQ12Q1RQ1Sp+01GO1p+01KO2f0O3O3pB012gO2Q1@Q10Q12O1Q10Q12O1Q13Q10Q12O1Q1RQ1SfbO1p+01LO2S5QQ5NQ12Q1RQ1Sp+01HO1p+01LO2S5Rf0O3O3pB012gQ13Q10Q12O1Q5RQ5QO3f0Q10Q12O1Q13Q10Q12O1Q1RQ1SfdO1p+01NO2Q5NQ12Q1RQ1Sp+01JO1p+01NO2f0O3O3Q5FQ10Q12O1Q1RQ1SfeO1p+01OO2S5SQ10Q12O1Q13Q11Q5EQ12Q1RQ1SffO1p+01PO2S5TO2S5UQ5EQ12f0O2O3i2j1lpB012jQ1;Q11Q5EQ12Q5SO2S5VO2Q5NQ12Q1RQ1Sp+01KO1p+01OO2f1O3S5Wf0O6Q13Q11Q5VQ5EQ12Q5WO2O3Q5FQ11Q5EQ12Q5NQ12Q1RQ1Sp+01LO1p+01PO2S5Xf2O3O2Q11Q13Q11Q5EQ12Q1RQ1SfgO1p+01QO2S5YO2S5Zf0O3pB012[f0Q1HQ5EQ12Q5XO2Q5EQ12f2O2S5[O2S5\g00hEQ12Q5Xf2O3O6Q13Q11Q5UQ5\O3Q5FQ11Q5ZQ11Q13Q11f0Q1HQ5EQ12Q1RQ1Sp+01NO1p+01RO2S5]O2S5^Q5EQ12f4O2S5_O2O3pB012[f0p+01QQ5HQ1SfgO1p+01QO2O6Q13Q11p+01QQ1HQ5EQ12Q1RQ1Sp+01MO1p+01QO2S5`O2Q5EQ12f3O2O2O3Q5FQ11Q5^Q11Q13Q11p+01SQ1Hf0Q5EQ12f5O2O2O3pB012[f0p+01RQ5HQ1Sp+01NO1p+01RO2O6Q13Q11p+01RQ1Hp+01RQ5_O2O3Q10Q12Q13Q10Q12O1Q1RQ1SfjO1p+01TO2Q5NQ12Q1RQ1Sp+01PO1p+01TO2f0O3O3Q13Q11p+01UQ1Hp+01UQ5EQ12f1O2O2O3Q13Q10Q12O1f2Q3uQ12O1O3pB112\i2k2HrpB112kf5Q13Q10Q12O1Q1RQ1SfiO1p+01SO2Q5NQ12Q1RQ1Sp+01OO1p+01SO2Q3uQ12O1O3O3Q13Q11p+01TQ1Hp+01TQ5EQ12Q3uQ12O1O2O2O3Q1;Q10Q12O1Q3uQ12O1O2pB012\pB012kQ12Q10Q12O1Q13Q10Q12O1Q1RQ1SfmO1p+01WO2Q5NQ12Q1RQ1Sp+01SO1p+01WO2g00hdS5aQ12f1f0O3O3O3Q13Q11p+01XQ1Hp+01XQ5EQ12Q5aQ12f2f1O3O2O2O3Q2_Q13Q11p+01YQ1Hp+01YQ1EQ5[O1S5bO2S5cO3Q13Q2[Q1Sp+01YO1Q2pQ1Sp+01YO1Q2pQ1SQ5[O1S5dQ2qQ2rO1O2O2O3S5eQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01YQ1Sp+01YO1Q1;Q2[Q1Sp+01YO1O2S5fQ5cQ2pQ1Sp+01YO1Q2[Q2pf0Q2qQ2rO1O2S5gpB0127S5hQ5dO1S5iO2Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01YQ1Sp+01YO1Q5fQ5bQ5ig00iDS5jQ11Q11Q2[Q2[Q1EQ1SQ1SQ5hg00iiS5kQ5[Q5dQ1;Q2[Q5dO2O<OBO<f0O4Q5eQ2_Q1Dp+01Zp+01ZO2Q2\Q1Sp+01ZO1Q1Sp+01ZO1O2S5lQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01ZQ1Sp+01ZO1Q1;Q2[Q1Sp+01ZO1O2S5mp+01ZQ1Sp+01ZO1Q5mO<fAO4Q5lQ2_Q19Q13Q11p+01ip+01hO3S5nO1Q19Q13Q2[Q1Sp+01iO1Q1Sp+01hO1O3S5oO1S5pQ2cQ5nQ5oQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01iQ1Sp+01iO1Q1;Q2[Q1Sp+01iO1O2S5qp+01hQ1Sp+01hO1Q1;Q2[Q1Sp+01hO1O2S5rO<O3p+01bO4Q5pQ2_Q1DQ1EQ1FO1p+01\O2Q2\Q2qQ2rO1Q1Sp+01\O1O2S5sQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01\Q1Sp+01\O1Q1;Q2[Q1Sp+01\O1O2S5tO<fKO4Q5sQ2_Q1Dp+01]p+01lO2S5uQ2\Q1Sp+01]O1Q1Sp+01lO1O2S5vQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01]Q1Sp+01]O1Q1;Q2[Q1Sp+01]O1O2S5wp+01lQ1Sp+01lO1Q1;Q2[Q1Sp+01lO1O2O<S5xfKO4Q5vQ2_Q13Q11ftQ1HQ1Ip+01np+01^O2S5yQ1Kp+01np+01kp+01^O3S5zO2S5{O3Q13Q2[Q1SftO1Q2pQ1SQ5yO1S5|Q1SQ5zO1S5}O2S5~O3S60Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eftQ1SftO1Q1;Q2[Q1SftO1O2S61Q5{Q5~Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q5yQ5|Q1;Q2[Q5|O2S62Q5zQ5}Q1;Q2[Q5}O2OBO<fKO4Q60Q2_Q1DQ1Ip+01op+01_O2S63fuO2Q2\Q1SQ63O1S64Q1SfuO1O2S65Q2dQ11Q2[Q1DQ1SQ2\Q2xQ63Q64Q1;Q2[Q64O2S66fuQ1SfuO1Q1;Q2[Q1SfuO1O2S67O<fKO4Q65Q2_Q1DQ1HfvQ1EQ1FO1O2S68Q1HQ1Ip+020p+01`O2S69Q1Mp+020p+01`O2S6:O2S6;O2Q2\Q2pQ1SfvO1Q2qQ2rO1O2S6<Q2pQ1SQ69O1S6=Q1SQ6:O1S6>O2S6?O2S6@Q2dQ11Q2[Q1DQ1SQ2\Q2xQ68Q6<Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fvQ1SfvO1Q1;Q2[Q1SfvO1O2Q1EQ1FO1Q2qQ2rO1Q2}OBQ6;Q6?Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q69Q6=Q1;Q2[Q6=O2Q6:Q6>Q1;Q2[Q6>O2OBO<fKO4Q6@Q2_Q1NfwQ1OQ1Pp+01aO2S6AO2Q2^Q1SfwO1Q1SQ6AO1S6BO2S6CQ2dQ11Q2[Q1NQ1SQ2^Q2kfwQ1SfwO1Q1;Q2[Q1SfwO1O2Q6AQ6BQ1;Q2[Q6BO2O<fKO4Q6CQ2_Q1Np+01^Q1OQ1Pp+01bO2S6DO2Q2^Q1Sp+01^O1Q1SQ6DO1S6EO2S6FQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01^Q1Sp+01^O1Q1;Q2[Q1Sp+01^O1O2S6GQ6DQ6EQ1;Q2[Q6EO2O<p+01BO4Q6FQ2_Q1DQ1Hp+01_Q1EQ1FO1O2S6HQ1HQ1Ip+023p+01cO2S6IQ1Mp+023p+01cO2S6JO2S6KO2Q2\Q2pQ1Sp+01_O1Q2qQ2rO1O2S6LQ2pQ1SQ6IO1S6MQ1SQ6JO1S6NO2S6OO2S6PQ2dQ11Q2[Q1DQ1SQ2\Q2xQ6HQ6LQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01_Q1Sp+01_O1Q1;Q2[Q1Sp+01_O1O2S6QQ1EQ1FO1Q2qQ2rO1Q2}OBQ6KQ6OQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q6IQ6MQ1;Q2[Q6MO2Q6JQ6NQ1;Q2[Q6NO2OBO<p+01GO4Q6PQ2_Q1DQ1Ip+024p+01dO2S6Rp+01`O2Q2\Q1SQ6RO1S6SQ1Sp+01`O1O2S6TQ2dQ11Q2[Q1DQ1SQ2\Q2xQ6RQ6SQ1;Q2[Q6SO2p+01`Q1Sp+01`O1Q1;Q2[Q1Sp+01`O1O2S6UO<p+01LO4Q6TQ2_Q13Q11p+01aQ1HQ1Ip+025p+01eO2S6VQ1Kp+025p+023p+01eO3S6WO2S6XO3Q13Q2[Q1Sp+01aO1Q2pQ1SQ6VO1S6YQ1SQ6WO1S6ZO2S6[O3S6\Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01aQ1Sp+01aO1Q1;Q2[Q1Sp+01aO1O2S6]Q6XQ6[Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q6VQ6YQ1;Q2[Q6YO2Q6WQ6ZQ1;Q2[Q6ZO2OBO<p+01QO4Q6\Q2_Q1Dp+01fp+025O2Q2\Q1Sp+01fO1Q1Sp+025O1O2S6^Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01fQ1Sp+01fO1Q1;Q2[Q1Sp+01fO1O2S6_p+025Q1Sp+025O1Q1;Q2[Q1Sp+025O1O2O<p+01VO4Q6^Q2_Q1DQ1EQ1FO1p+01gO2Q2\Q2qQ2rO1Q1Sp+01gO1O2S6`Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01gQ1Sp+01gO1Q1;Q2[Q1Sp+01gO1O2S6aO<p+01[O4Q6`Q3bp+026O1Q2\Q2]Q1Sp+026O1O2S6bQ3bp+026O1Q6bQ3bQ1Kp+02:p+028p+01jO3S6cO1Q2\Q2]Q1SQ6cO1O2Q3bQ1Kp+02;p+028p+01kO3S6dO1Q2\Q2]Q1SQ6dO1O2Q3bQ1Mp+02<p+01lO2S6eO1Q2\Q2]Q1SQ6eO1O2Q3bQ1OQ1Pp+01mO2S6fO1Q2\Q2]Q1SQ6fO1O2Q3bQ5EQ12fGO2S6gO1Q2\Q2]Q1SQ6gO1O2Q3bQ1Ip+02?p+01oO2S6hO1Q2\Q2]Q1SQ6hO1O2Q3bp+01lO1Q2\Q2]Q1Sp+01lO1O2S6iQ3bp+01HO1Q2\Q2]Q1Sp+01HO1O2Q3bp+022O1Q2\Q2]Q1Sp+022O1O2S6jQ3bp+02BO1Q2\Q2]Q1Sp+02BO1O2Q5;Q4JQ1Sp+024O1O2Q5<Q2\Q2]Q1Sp+025O1O2Q2^Q2]Q4IQ4JQ1Sp+026O1O2S6kO2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+027O1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+027O1O2O2pB1000pB112Xp-0Q2[Q2[Q5aQ3vg00jMS6lg00k9S6mQ2[g00kbS6nQ2[Q1PO2S6og00lKS6pQ2[g00m4S6qQ2[g00mUS6rQ2rO1O2S6sQ6nQ2[Q1FO2S6tO3O3g00n3S6uO2Q3uQ3vO1O3Q10Q3vO1Q3wQ2[Q3wQ2[Q3xQ2[f1O2S6vf2Q3zQ2[O1O4f2Q3wQ2[Q3yf2Q3zQ2[O1O4O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q48Q2[g00n_S6wQ4>Q2rO1O1S6xO2S6yO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q45Q2[Q2qQ2rO1O2S6zQ47Q48Q2[Q4>Q4>Q2rO1O1S6{O2S6|O4Q4:O7S6}Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6|g00oDS6~g00okS70Q2[Q6|Q70Q2[Q6yQ6zO3O3O4Q4:O7Q4<Q41O1g010NS71Q3~Q2[O1Q40Q41Q41Q42f4O6S72O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<i2l4__p1pB012lp-0Q2[Q2[Q2\Q2]f1O2S73Q2\Q2qQ2rO1f1O2Q13Q2[f2Q2pf2Q2pf3Q2qQ2rO1O2O2O3f5pB1000pB1000pB1000pB112;pB112<pB112lf0Q13Q10Q12O1Q5aQ12fQfPO3Q3uQ12O1O3Q1SQ5EQ12fPO2O1Q1Sp+027O1f8fJfMO6pB212=i2m7__sat11pB212mi2n7__sat12pB212npB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212VpB212UpB212TpB212SpB212NpB212MpB212Wi2o4Hle0pB212oi2p3HL0pB212ppB012\pB012kpB012gpB0127f1f0O2i2q1bn10112j0002002112q12jf4f0O2pB212\pB212\pB212\pB212\Q13Q10Q12O1f1Q3uQ12O1O3Q2XQ10Q12O1Q3uQ12O1Q10Q12O1Q13Q10Q12O1Q5YQ5NQ12Q5`f0O3O3Q13Q10Q12O1Q5]Q1RQ1SfhO1p+01RO2S74O3pB112kpB012gQ13Q10Q12O1Q5TQ5NQ12Q5XQ3uQ12O1O3O3Q5FQ10Q12O1Q5NQ12Q5`Q3uQ12O1O3Q10Q12O1Q13Q10Q12O1Q74f0O3pB012jf0Q5`g0112Q12Q5`O2O6Q13Q10Q12O1Q5YQ5`O3g011PQ10Q12O1Q74Q5]f0O4pB212kpB012kf2f0f1O7i2r3HlrpB212rpB012kpB012gf1f0O2n2001000000121127000pB2120i2s1HpB212sQ13Q10Q12O1Q1RQ1Sp+01EO1p+01IO2Q1RQ1Sf_O1p+01IO2O3g011lS75p+01JQ1Sp+01FO1Q1Sf`O1f@f2f0O6Q13Q2[Q1Sp+01FO1Q1Sf`O1O3g013MS76Q13Q11p+01GfaO3S77Q13Q2[Q1Sp+01GO1Q1SfaO1O3S78Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01GQ1Sp+01GO1Q2ffaQ1SfaO1Q1;Q2[Q1SfaO1O2S79O<S7:Q2_Q1Dp+01Kp+01KO2Q2\Q1Sp+01KO1Q1Sp+01KO1O2S7;Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01KQ1Sp+01KO1Q1;Q2[Q1Sp+01KO1O2S7<p+01KQ1Sp+01KO1Q7<O<f2O4Q7;Q2_Q19Q13Q11p+01Zp+01YO3S7=O1Q19Q13Q2[Q1Sp+01ZO1Q1Sp+01YO1O3S7>O1S7?Q2cQ7=Q7>Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01ZQ1Sp+01ZO1Q5mp+01YQ1Sp+01YO1Q5fO<O3p+01SO4Q7?Q2_Q1DQ1EQ1FO1p+01MO2S7@Q2\Q2qQ2rO1Q1Sp+01MO1O2S7AQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01MQ1Sp+01MO1Q3?O<S7Bf<O4Q7AQ2_Q1Dp+01Np+01]O2Q2\Q1Sp+01NO1Q1Sp+01]O1O2S7CQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01NQ1Sp+01NO1Q4ep+01]Q1Sp+01]O1Q5wO<f<O4Q7CQ2_Q13Q11feQ1HQ1Ip+01_p+01OO2S7DQ1Kp+01_p+01\p+01OO3S7EO2S7FO3Q13Q2[Q1SfeO1Q2pQ1SQ7DO1S7GQ1SQ7EO1S7HO2S7IO3S7JQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efeQ1SfeO1Q1;Q2[Q1SfeO1O2S7KQ7FQ7IQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q7DQ7GQ1;Q2[Q7GO2S7LQ7EQ7HQ1;Q2[Q7HO2OBO<f<O4Q7JQ2_Q1DQ56ffO2Q2\Q57Q1SffO1O2S7MQ2dQ11Q2[Q1DQ1SQ2\Q2xQ56Q57Q1;Q2[Q57O2S7NffQ1SffO1Q1;Q2[Q1SffO1O2S7OO<f<O4Q7MQ2_Q1DQ1HfgQ1EQ1FO1O2S7PQ1HQ1Ip+01ap+01QO2S7QQ1Mp+01ap+01QO2S7RO2S7SO2Q2\Q2pQ1SfgO1Q2qQ2rO1O2S7TQ2pQ1SQ7QO1S7UQ1SQ7RO1S7VO2S7WO2S7XQ2dQ11Q2[Q1DQ1SQ2\Q2xQ7PQ7TQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fgQ1SfgO1Q1;Q2[Q1SfgO1O2S7YQ1EQ1FO1Q2qQ2rO1Q2}OBQ7SQ7WQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q7QQ7UQ1;Q2[Q7UO2S7ZQ7RQ7VQ1;Q2[Q7VO2OBS7[O<f<O4Q7XQ2_Q1NfhQ3qO2Q2^Q1SfhO1Q3rO2S7\Q2dQ11Q2[Q1NQ1SQ2^Q2kfhQ1SfhO1Q1;Q2[Q1SfhO1O2S7]Q3qQ3rQ1;Q2[Q3rO2O<f<O4Q7\Q2_Q1Np+01OQ1OQ1Pp+01SO2S7^O2Q2^Q1Sp+01OO1Q1SQ7^O1S7_O2S7`Q2dQ11Q2[Q1NQ1SQ2^Q2kp+01OQ1Sp+01OO1Q1;Q2[Q1Sp+01OO1O2S7aQ7^Q7_Q1;Q2[Q7_O2O<frO4Q7`Q2_Q1DQ1Hp+01PQ1EQ1FO1O2S7bQ1HQ1Ip+01dp+01TO2S7cQ1Mp+01dp+01TO2S7dO2S7eO2Q2\Q2pQ1Sp+01PO1Q2qQ2rO1O2S7fQ2pQ1SQ7cO1S7gQ1SQ7dO1S7hO2S7iO2S7jQ2dQ11Q2[Q1DQ1SQ2\Q2xQ7bQ7fQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01PQ1Sp+01PO1Q1;Q2[Q1Sp+01PO1O2S7kQ1EQ1FO1Q2qQ2rO1Q2}OBQ7eQ7iQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q7cQ7gQ1;Q2[Q7gO2Q7dQ7hQ1;Q2[Q7hO2OBO<fwO4Q7jQ2_Q1DQ1Ip+01ep+01UO2S7lp+01QO2Q2\Q1SQ7lO1S7mQ1Sp+01QO1O2S7nQ2dQ11Q2[Q1DQ1SQ2\Q2xQ7lQ7mQ1;Q2[Q7mO2p+01QQ1Sp+01QO1Q1;Q2[Q1Sp+01QO1O2S7oO<f|O4Q7nQ2_Q13Q11p+01RQ1HQ1Ip+01fp+01VO2S7pQ1Kp+01fp+01dp+01VO3S7qO2S7rO3Q13Q2[Q1Sp+01RO1Q2pQ1SQ7pO1S7sQ1SQ7qO1S7tO2S7uO3S7vQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01RQ1Sp+01RO1Q1;Q2[Q1Sp+01RO1O2S7wQ7rQ7uQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q7pQ7sQ1;Q2[Q7sO2S7xQ7qQ7tQ1;Q2[Q7tO2OBO<p+01BO4Q7vQ2_Q1Dp+01Wp+01fO2Q2\Q1Sp+01WO1Q1Sp+01fO1O2S7yQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01WQ1Sp+01WO1Q1;Q2[Q1Sp+01WO1O2S7zp+01fQ1Sp+01fO1Q6_O<p+01GO4Q7yQ2_Q1DQ1EQ1FO1p+01XO2Q2\Q2qQ2rO1Q1Sp+01XO1O2S7{Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01XQ1Sp+01XO1Q1;Q2[Q1Sp+01XO1O2S7|O<p+01LO4Q7{Q3bp+01gO1Q2\Q2]Q1Sp+01gO1O2S7}Q3bp+01gO1Q7}Q3bQ1Kp+01kp+01ip+01[O3S7~O1Q2\Q2]Q1SQ7~O1S80O2Q3bQ1Kp+01lp+01ip+01\O3S81O1Q2\Q2]Q1SQ81O1O2Q3bQ1Mp+01mp+01]O2S82O1Q2\Q2]Q1SQ82O1S83O2Q3bQ1OQ1Pp+01^O2S84O1Q2\Q2]Q1SQ84O1O2Q3bQ63O1S85Q2\Q2]Q64O2S86Q3bp+01\O1Q2\Q2]Q1Sp+01\O1O2S87Q3bfwO1Q2\Q2]Q1SfwO1O2S88Q3bp+01bO1Q2\Q2]Q1Sp+01bO1O2S89Q3bp+022O1Q6jQ5;Q4JQ1Sp+01dO1O2Q5<Q2\Q2]Q1Sp+01eO1O2Q2^Q2]Q4IQ4JQ1Sp+01fO1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+01gO1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01gO1O2S8:O2pB1000pB112XQ2[Q2[Q2[Q5aQ3vQ6lQ6mQ2[Q6pQ2[Q6sQ6nQ2[Q1EQ1FO1O2S8;O3Q6tO3S8<Q6uO2Q3uQ3vO1O3Q10Q3vO1Q3wQ2[Q3wQ2[Q3xQ2[f3O2S8=f2Q3zQ2[O1O4f1Q3zQ2[O1O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q6}Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~Q4?O4Q4:O7S8>Q4<Q41O1Q8>O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<i2t4__x3pB012tQ2[Q2[Q2[Q2\Q2qQ2rO1f2O2S8?Q13Q2[f1f2O3S8@Q13Q2[f2f3O3pB1000pB1000pB112;pB112<pB112tf0Q1Sp+01gO1Q1Sf}O1Q1Sp+01cO1fIfLO5pB212=i2u7__sat10pB212upB212mpB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212VpB212UpB212TpB212SpB212NpB212MpB212WpB212oO4Q77g0148p+01\p+01Zp+01Yp+01Lp+01Df<Q76Q13Q11Q1Kp+01\p+01Zp+01LO3S8AQ1Kp+01\p+01Yp+01LO3S8BO3Q13Q2[Q1SQ8AO1S8CQ1SQ8BO1S8DO3Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eQ8AQ8CQ1;Q2[Q8CO2Q8BQ8DQ1;Q2[Q8DO2O<Q2_Q13Q11p+01HfbO3Q13Q2[Q1Sp+01HO1Q1SfbO1O3S8EQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01HQ1Sp+01HO1Q4QfbQ1SfbO1Q1;Q2[Q1SfbO1O2S8FO<f0O4Q8EQ2_Q1Dp+01Mp+01MO2Q2\Q1Sp+01MO1Q1Sp+01MO1O2S8GQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01MQ1Sp+01MO1Q3?p+01MQ1Sp+01MO1Q3?O<f4O4Q8GQ2_Q19Q13Q11p+01\p+01[O3S8HO1Q19Q13Q2[Q1Sp+01\O1Q1Sp+01[O1O3S8IO1S8JQ2cQ8HQ8IQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01\Q1Sp+01\O1Q5tp+01[Q1Sp+01[O1Q1;Q2[Q1Sp+01[O1O2S8KO<O3p+01UO4S8LQ8JQ2_Q1DQ1EQ1FO1p+01OO2Q2\Q2qQ2rO1Q1Sp+01OO1O2S8MQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01OQ1Sp+01OO1Q7aO<f>O4Q8MQ2_Q1Dp+01Pp+01_O2S8NQ2\Q1Sp+01PO1Q1Sp+01_O1O2S8OQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01PQ1Sp+01PO1Q7kp+01_Q1Sp+01_O1Q6QO<S8Pf>O4Q8OQ2_Q13Q11fgQ1HQ7QQ1Kp+01ap+01^p+01QO3S8QO2S8RO3Q13Q2[Q1SfgO1Q2pQ7UQ1SQ8QO1S8SO2S8TO3S8UQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efgQ1SfgO1Q7YQ8RQ8TQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q7QQ7UQ7ZQ8QQ8SQ1;Q2[Q8SO2OBO<f>O4Q8UQ2_Q1DQ1Ip+01bp+01RO2S8VfhO2Q2\Q1SQ8VO1S8WQ1SfhO1O2S8XQ2dQ11Q2[Q1DQ1SQ2\Q2xQ8VQ8WQ1;Q2[Q8WO2S8YfhQ1SfhO1Q7]O<f>O4Q8XQ2_Q1DQ1HfiQ1EQ1FO1O2S8ZQ1HQ1Ip+01cp+01SO2S8[Q1Mp+01cp+01SO2S8\O2S8]O2Q2\Q2pQ1SfiO1Q2qQ2rO1O2S8^Q2pQ1SQ8[O1S8_Q1SQ8\O1S8`O2S8aO2S8bQ2dQ11Q2[Q1DQ1SQ2\Q2xQ8ZQ8^Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fiQ1SfiO1Q1;Q2[Q1SfiO1O2S8cQ1EQ1FO1Q2qQ2rO1Q2}OBS8dQ8]Q8aQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q8[Q8_Q1;Q2[Q8_O2S8eQ8\Q8`Q1;Q2[Q8`O2OBO<f>O4Q8bQ2_Q1NfjQ1OQ1Pp+01TO2S8fO2Q2^Q1SfjO1Q1SQ8fO1S8gO2S8hQ2dQ11Q2[Q1NQ1SQ2^Q2kfjQ1SfjO1Q1;Q2[Q1SfjO1O2S8iQ8fQ8gQ1;Q2[Q8gO2O<f>O4Q8hQ2_Q1Np+01QQ1OQ1Pp+01UO2S8jO2Q2^Q1Sp+01QO1Q1SQ8jO1S8kO2S8lQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01QQ1Sp+01QO1Q7oQ8jQ8kQ1;Q2[Q8kO2O<ftO4S8mQ8lQ2_Q1DQ1Hp+01RQ1EQ1FO1O2S8nQ1HQ7pQ1Mp+01fp+01VO2S8oO2S8pO2Q2\Q2pQ1Sp+01RO1Q2qQ2rO1O2S8qQ2pQ7sQ1SQ8oO1S8rO2S8sO2S8tQ2dQ11Q2[Q1DQ1SQ2\Q2xQ8nQ8qQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01RQ1Sp+01RO1Q7wQ1EQ1FO1Q2qQ2rO1Q2}OBQ8pQ8sQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q7pQ7sQ7xQ8oQ8rQ1;Q2[Q8rO2OBO<fyO4S8uQ8tQ2_Q1DQ1Ip+01gp+01WO2S8vp+01SO2Q2\Q1SQ8vO1S8wQ1Sp+01SO1O2S8xQ2dQ11Q2[Q1DQ1SQ2\Q2xQ8vQ8wQ1;Q2[Q8wO2p+01SQ1Sp+01SO1Q3_O<f~O4S8yQ8xQ2_Q13Q11p+01TQ1HQ1Ip+01hp+01XO2S8zQ1Kp+01hp+01fp+01XO3S8{O2S8|O3Q13Q2[Q1Sp+01TO1Q2pQ1SQ8zO1S8}Q1SQ8{O1S8~O2S90O3S91Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01TQ1Sp+01TO1Q4|Q8|Q90Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q8zQ8}Q1;Q2[Q8}O2Q8{Q8~Q1;Q2[Q8~O2OBO<p+01DO4S92Q91Q2_Q1Dp+01Yp+01hO2Q2\Q1Sp+01YO1Q1Sp+01hO1O2S93Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01YQ1Sp+01YO1Q5fp+01hQ1Sp+01hO1Q5rO<p+01IO4S94Q93Q2_Q1DQ1EQ1FO1p+01ZO2Q2\Q2qQ2rO1Q1Sp+01ZO1O2S95Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01ZQ1Sp+01ZO1Q5mO<p+01NO4S96Q95Q3bp+01iO1Q2\Q2]Q1Sp+01iO1O2S97Q3bp+01iO1Q97Q3bQ1Kp+01mp+01kp+01]O3S98O1S99Q2\Q2]Q1SQ98O1S9:O2S9;Q3bQ5zO1Q2\Q2]Q5}O2Q3bQ1Mp+01op+01_O2S9<O1Q2\Q2]Q1SQ9<O1O2Q3bQ1OQ1Pp+01`O2S9=O1Q2\Q2]Q1SQ9=O1O2Q3bQ1Ip+021p+01aO2S9>O1Q2\Q2]Q1SQ9>O1O2Q3bp+01^O1Q2\Q2]Q1Sp+01^O1O2S9?Q3bfyO1Q2\Q2]Q1SfyO1O2Q3bp+01dO1Q2\Q2]Q1Sp+01dO1O2S9@Q3bp+024O1Q2\Q2]Q1Sp+024O1O2S9AQ5;Q4JQ1Sp+01fO1O2S9BQ5<Q7}Q2^Q2]Q4IQ4JQ1Sp+01hO1O2S9CO2pB1000pB1000S9DQ5=Q5>Q5?Q4JQ1Sp+01iO1f1O3pB0000pB012XS9EQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01iO1O2S9FO2pB1000pB112XS9GQ2[Q2[Q2[Q2[Q2[Q2[Q5aQ3vQ6lQ6mQ2[Q6nQ2[Q1EQ1EQ1PO1S9HO1S9IO2S9JQ6mQ2[Q6pQ2[Q6sQ6nQ2[Q9HO2S9KO3Q8<O3O3Q6uO2Q5aQ3vQ6lQ6mQ2[Q6pQ2[Q6sQ9JO3S9LQ6mQ2[Q9KQ6mQ2[Q8;Q6tO3S9MO3O3Q6uO2Q3uQ3vO1O3O3Q10Q3vO1Q3wQ2[Q3wQ2[Q3zQ2[O1f2Q3wQ2[Q3xQ2[f6O2S9Nf5Q3zQ2[O1O4O4f1Q3wQ2[Q3xQ2[f4O2S9Of3Q3zQ2[O1O4O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q48Q2[Q6wQ2rO1O2S9PQ6~Q70Q2[Q48Q2[Q4>Q6xO1S9QO2S9RQ49O3O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6yQ6~Q70Q2[Q9RQ4?O3O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47Q48Q2[Q4>Q6wQ2rO1O1S9SO2S9TO4Q4:O7S9UQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q9PQ6~Q6yO4Q4:O7Q4<Q41O1Q8>O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012ti2v4__x4pB012vi2w4__x5pB012wi2x4__x6pB012xQ2[Q2[Q2[Q2[Q2[Q2[Q13Q2[f2Q2pf5f0O2O3Q13Q2[f4Q2pf6f2O2O3Q2\Q2qQ2rO1f6O2S9VQ13Q2[f5f6O3Q13Q2[f4f5O3S9WpB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112wpB112xf0Q1SQ1Ip+029p+01iO2S9XO1S9YQ1Sp+01iO1Q1Sp+01@O1Q1Sp+01eO1Q1SQ1Kp+029p+026p+01iO3O1Q1SQ1Kp+029p+027p+01iO3O1f@fGfIfLO:pB212=pB212upB212mpB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212VpB212UpB212TpB212SpB212NpB212MpB212WpB212oi2y3Hv0pB212yO4O7i2z2HvpB212zi2{3HcwpB212{pB212{O1pB012]pB012^pB0120pB012_pB012`pB012apB012bpB012cpB012dpB012efYf0fQfMfIfEfAf=f9f6f4f3O@i2|4HeqlpB012|f0O1Q19Q5LO1Q76Q1Nf~fYO2S9ZQ2^Q1Sf~O1Q1SfYO1O2Q2dQ11Q2[Q1NQ1SQ2^Q2kf~Q1Sf~O1Q3[fYQ1SfYO1Q3AO<Q2_Q19Q13Q11f~fYO3S9[O1Q19Q13Q2[Q1Sf~O1Q1SfYO1O3S9\O1S9]Q2cQ9[Q9\Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ef~Q1Sf~O1Q3[fYQ1SfYO1Q3AO<O3f0O4Q9]Q2_Q1Dp+01@fZO2Q2\Q1Sp+01@O1Q1SfZO1O2S9^Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01@Q1Sp+01@O1Q4zfZQ1SfZO1Q4gO<f4O4Q9^Q2_Q19Q13Q11p+01Op+01NO3S9_O1Q19Q13Q2[Q1Sp+01OO1Q1Sp+01NO1O3S9`O1S9aQ2cQ9_Q9`Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01OQ1Sp+01OO1Q7ap+01NQ1Sp+01NO1Q4eO<O3p+01HO4Q9aQ2_Q1NfXQ1OQ1Pf\O2S9bO2Q2^Q1SfXO1Q1SQ9bO1S9cO2S9dQ2dQ11Q2[Q1NQ1SQ2^Q2kfXQ1SfXO1Q3>Q9bQ9cQ1;Q2[Q9cO2O<f<O4Q9dQ2_Q1DQ1HfYQ1EQ1FO1O2S9eQ1HQ1Ip+01Sf]O2S9fQ1Mp+01Sf]O2S9gO2S9hO2Q2\Q2pQ1SfYO1Q2qQ2rO1O2S9iQ2pQ1SQ9fO1S9jQ1SQ9gO1S9kO2S9lO2S9mQ2dQ11Q2[Q1DQ1SQ2\Q2xQ9eQ9iQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fYQ1SfYO1Q3AQ1EQ1FO1Q2qQ2rO1Q2}OBQ9hQ9lQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q9fQ9jQ1;Q2[Q9jO2Q9gQ9kQ1;Q2[Q9kO2OBO<fAO4Q9mQ2_Q1DQ1Ip+01Tf^O2S9nfZO2Q2\Q1SQ9nO1S9oQ1SfZO1O2S9pQ2dQ11Q2[Q1DQ1SQ2\Q2xQ9nQ9oQ1;Q2[Q9oO2fZQ1SfZO1Q4gO<fFO4Q9pQ2_Q13Q11f[Q1HQ1Ip+01Uf_O2S9qQ1Kp+01Up+01Rf_O3S9rO2S9sO3Q13Q2[Q1Sf[O1Q2pQ1SQ9qO1S9tQ1SQ9rO1S9uO2S9vO3S9wQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ef[Q1Sf[O1Q1;Q2[Q1Sf[O1O2Q9sQ9vQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q9qQ9tQ1;Q2[Q9tO2Q9rQ9uQ1;Q2[Q9uO2OBO<fKO4Q9wQ2_Q1Df`p+01UO2Q2\Q1Sf`O1Q1Sp+01UO1O2S9xQ2dQ11Q2[Q1DQ1SQ2\Q2xf`Q1Sf`O1Q1;Q2[Q1Sf`O1O2S9yp+01UQ1Sp+01UO1Q1;Q2[Q1Sp+01UO1O2S9zO<fPO4Q9xQ2_Q1DQ1EQ1FO1faO2Q2\Q2qQ2rO1Q1SfaO1O2S9{Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}faQ1SfaO1Q79O<fUO4Q9{Q2_Q1Np+01DQ1OQ1Pp+01HO2S9|O2Q2^Q1Sp+01DO1Q1SQ9|O1S9}O2S9~Q2dQ11Q2[Q1NQ1SQ2^Q2kp+01DQ1Sp+01DO1Q3^Q9|Q9}Q1;Q2[Q9}O2O<fgO4Q9~Q2_Q1DQ1Hp+01EQ1EQ1FO1O2S:0Q1HQ1Ip+01Yp+01IO2S:1Q1Mp+01Yp+01IO2S:2O2S:3O2Q2\Q2pQ1Sp+01EO1Q2qQ2rO1O2S:4Q2pQ1SQ:1O1S:5Q1SQ:2O1S:6O2S:7O2S:8Q2dQ11Q2[Q1DQ1SQ2\Q2xQ:0Q:4Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01EQ1Sp+01EO1Q3aQ1EQ1FO1Q2qQ2rO1Q2}OBQ:3Q:7Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q:1Q:5Q1;Q2[Q:5O2Q:2Q:6Q1;Q2[Q:6O2OBO<flO4Q:8Q2_Q1DQ1Ip+01Zp+01JO2S:9p+01FO2Q2\Q1SQ:9O1S::Q1Sp+01FO1O2S:;Q2dQ11Q2[Q1DQ1SQ2\Q2xQ:9Q::Q1;Q2[Q::O2S:<p+01FQ1Sp+01FO1Q2gO<fqO4Q:;Q2_Q13Q11p+01GQ1HQ1Ip+01[p+01KO2S:=Q1Kp+01[p+01Yp+01KO3S:>O2S:?O3Q13Q2[Q1Sp+01GO1Q2pQ1SQ:=O1S:@Q1SQ:>O1S:AO2S:BO3S:CQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01GQ1Sp+01GO1Q2fQ:?Q:BQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q:=Q:@Q1;Q2[Q:@O2S:DQ:>Q:AQ1;Q2[Q:AO2OBO<fvO4Q:CQ2_Q1Dp+01Lp+01[O2Q2\Q1Sp+01LO1Q1Sp+01[O1O2S:EQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01LQ1Sp+01LO1Q1;Q2[Q1Sp+01LO1O2S:Fp+01[Q1Sp+01[O1Q8KO<f{O4Q:EQ2_Q7@Q7AQ7Bp+01AO4Q7AQ3bp+01\O1Q87Q3bp+01\O1Q87Q3bQ1Kp+01`p+01^p+01PO3S:GO1Q2\Q2]Q1SQ:GO1S:HO2Q3bQ1Kp+01ap+01^fkO3S:IO1Q2\Q2]Q1SQ:IO1O2Q3bQ1Mp+01bflO2S:JO1Q2\Q2]Q1SQ:JO1O2Q3bQ8\O1Q2\Q2]Q8`O2Q3bQ1OQ1PfnO2S:KO1Q2\Q2]Q1SQ:KO1S:LO2Q3bQ8jO1Q2\Q2]Q8kO2Q3bQ1Ip+01ffpO2S:MO1Q2\Q2]Q1SQ:MO1S:NO2Q3bQ8vO1Q2\Q2]Q8wO2Q3bp+01TO1Q2\Q2]Q1Sp+01TO1O2Q3bfoO1Q5:Q3bp+01ZO1Q2\Q2]Q1Sp+01ZO1O2Q3bp+01jO1Q2\Q2]Q1Sp+01jO1O2S:OQ3bfvO1Q2\Q2]Q1SfvO1O2Q5;Q4JQ1SfwO1O2Q5<Q2\Q2]Q1SfxO1O2Q2^Q2]Q4IQ4JQ1SfyO1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1SfzO1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1SfzO1O2O2pB1000pB112XQ5;Q4JQ1Sp+01_O1O2Q5<Q3pQ2^Q2]Q4IQ4JQ1Sp+01aO1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+01bO1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01bO1O2O2pB1000pB112XQ2[Q2[Q3uQ3vO1Q10Q3vO1Q3{Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q47Q4?O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42g015[S:PQ3~Q2[O1Q40Q41Q41Q42Q8>O6Q4<Q41O1Q4@O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<Q2[Q2[Q2\f0f1O2Q8@Q1VpB1000S:QQ4GpB1000pB1000pB112;pB112<f0Q1Sf|O1Q1Sp+01bO1fQfRO4pB212=pB212YpB212Zi2}7__sat16pB212}i2~7__sat17pB212~pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212oi306Hneql0pB2130O4Q9Zg016?Q1RQ1Sf{O1p+01@O2S:RQ1RQ1SfVO1fZO2S:Sf7O3Q13Q10Q12O1g017cS:TQ12Q5EQ12Q:RO2Q:SO3Q:RO3Q5FQ11Q5EQ12Q1RQ1Sf|O1p+01AO2S:UO2Q11Q13Q10Q12O1Q:TQ12f0Q1RQ1SfXO1f\O2O3Q1RQ1Sf}O1p+01BO2S:VO3pB012[f0p+01AQ5HQ1Sf|O1p+01AO2O6Q13Q10Q12O1Q:TQ12p+01AQ1RQ1SfWO1f[O2O3S:WQ:UO3f0i312HFpB2131pB2131Q13Q10Q12O1Q:TQ12p+01@Q:SO3Q:RO3Q5FQ10Q12O1Q:WQ10Q12O1Q13Q10Q12O1f0Q:VO3pB012jf0Q1Rg018BS:XQ1SfWO1Q4IQ4JQ1Sg018_S:Yf[p+01AO2O1O2O2p+01AO2S:Zg0196f[p+01AQ1SfWO1f5O4O6Q13Q10Q12O1Q:ZQ:UO3g01:ZQ2\Q2]Q:XQ1SfXO1Q4IQ4JQ1SQ:Yf\p+01BO2S:[O1S:\O2S:]O2S:^O2S:_Q2^Q:^Q4IQ4JQ1Sp+01BO1O2S:`O2S:ag01;5Q1SfXO1Q:]Q2_Q1Np+01Bf\O2Q2^Q1Sp+01BO1Q1Sf\O1O2S:bQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01BQ1Sp+01BO1Q1;Q2[Q1Sp+01BO1O2S:cf\Q1Sf\O1Q1;Q2[Q1Sf\O1O2S:dO<f2O4S:eQ:bQ2_Q19Q13Q11p+01Cf]O3S:fO1Q19Q13Q2[Q1Sp+01CO1Q1Sf]O1O3S:gO1S:hQ2cQ:fQ:gQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01CQ1Sp+01CO1Q1;Q2[Q1Sp+01CO1O2S:if]Q1Sf]O1Q1;Q2[Q1Sf]O1O2S:jO<O3f4O4S:kQ:hQ2_Q1Dp+01Df^O2Q2\Q1Sp+01DO1Q1Sf^O1O2S:lQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01DQ1Sp+01DO1Q3^f^Q1Sf^O1Q1;Q2[Q1Sf^O1O2S:mO<f8O4S:nQ:lQ2_Q19Q13Q11p+01Sp+01RO3S:oO1Q19Q13Q2[Q1Sp+01SO1Q1Sp+01RO1O3S:pO1S:qQ2cQ:oQ:pQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01SQ1Sp+01SO1Q3_p+01RQ1Sp+01RO1Q7wO<O3p+01LO4S:rQ:qQ2_Q1Nf\Q1OQ1Pf`O2S:sO2Q2^Q1Sf\O1Q1SQ:sO1S:tO2S:uQ2dQ11Q2[Q1NQ1SQ2^Q2kf\Q1Sf\O1Q:dQ:sQ:tQ1;Q2[Q:tO2O<f@O4S:vQ:uQ2_Q1DQ1Hf]Q1EQ1FO1O2S:wQ1HQ1Ip+01WfaO2S:xQ1Mp+01WfaO2S:yO2S:zO2Q2\Q2pQ1Sf]O1Q2qQ2rO1O2S:{Q2pQ1SQ:xO1S:|Q1SQ:yO1S:}O2S:~O2S;0Q2dQ11Q2[Q1DQ1SQ2\Q2xQ:wQ:{Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{f]Q1Sf]O1Q:jQ1EQ1FO1Q2qQ2rO1Q2}OBQ:zQ:~Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q:xQ:|Q1;Q2[Q:|O2Q:yQ:}Q1;Q2[Q:}O2OBO<fEO4S;1Q;0Q2_Q1DQ1Ip+01XfbO2S;2f^O2Q2\Q1SQ;2O1S;3Q1Sf^O1O2S;4Q2dQ11Q2[Q1DQ1SQ2\Q2xQ;2Q;3Q1;Q2[Q;3O2S;5f^Q1Sf^O1Q:mO<fJO4S;6Q;4Q2_Q13Q11f_Q1HQ1Ip+01YfcO2S;7Q1Kp+01Yp+01VfcO3S;8O2S;9O3Q13Q2[Q1Sf_O1Q2pQ1SQ;7O1S;:Q1SQ;8O1S;;O2S;<O3S;=Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ef_Q1Sf_O1Q1;Q2[Q1Sf_O1O2S;>Q;9Q;<Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q;7Q;:Q1;Q2[Q;:O2S;?Q;8Q;;Q1;Q2[Q;;O2OBO<fOO4S;@Q;=Q2_Q1Dfdp+01YO2Q2\Q1SfdO1Q1Sp+01YO1O2S;AQ2dQ11Q2[Q1DQ1SQ2\Q2xfdQ1SfdO1Q1;Q2[Q1SfdO1O2S;Bp+01YQ1Sp+01YO1Q5fO<fTO4S;CQ;AQ2_Q1DQ1EQ1FO1feO2Q2\Q2qQ2rO1Q1SfeO1O2S;DQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}feQ1SfeO1Q7KO<fYO4S;EQ;DQ2_Q1Np+01HQ1OQ1Pp+01LO2S;FO2Q2^Q1Sp+01HO1Q1SQ;FO1S;GO2S;HQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01HQ1Sp+01HO1Q4QQ;FQ;GQ1;Q2[Q;GO2O<fkO4S;IQ;HQ2_Q1DQ1Hp+01IQ1EQ1FO1O2S;JQ1HQ1Ip+01]p+01MO2S;KQ3mO2S;LO2Q2\Q2pQ1Sp+01IO1Q2qQ2rO1O2S;MQ2pQ1SQ;KO1S;NQ3nO2S;OO2S;PQ2dQ11Q2[Q1DQ1SQ2\Q2xQ;JQ;MQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01IQ1Sp+01IO1Q1;Q2[Q1Sp+01IO1O2S;QQ1EQ1FO1Q2qQ2rO1Q2}OBS;RQ;LQ;OQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q;KQ;NQ1;Q2[Q;NO2Q3mQ3nQ1;Q2[Q3nO2OBO<fpO4S;SQ;PQ2_Q1DQ1Ip+01^p+01NO2S;Tp+01JO2Q2\Q1SQ;TO1S;UQ1Sp+01JO1O2S;VQ2dQ11Q2[Q1DQ1SQ2\Q2xQ;TQ;UQ1;Q2[Q;UO2S;Wp+01JQ1Sp+01JO1Q1;Q2[Q1Sp+01JO1O2S;XO<fuO4S;YQ;VQ2_Q13Q11p+01KQ1HQ7DQ1Kp+01_p+01]p+01OO3S;ZO2S;[O3Q13Q2[Q1Sp+01KO1Q2pQ7GQ1SQ;ZO1S;\O2S;]O3S;^Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01KQ1Sp+01KO1Q7<Q;[Q;]Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q7DQ7GQ7LQ;ZQ;\Q1;Q2[Q;\O2OBO<fzO4S;_Q;^Q2_Q8NQ8OQ8Pp+01@O4S;`Q8OQ2_Q1DQ1EQ1FO1p+01QO2Q2\Q2qQ2rO1Q1Sp+01QO1O2S;aQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01QQ1Sp+01QO1Q7oO<p+01EO4S;bQ;aQ3bp+01`O1Q3pQ3bp+01`O1Q3pQ3bQ1Kp+01dp+01bp+01TO3S;cO1S;dQ2\Q2]Q1SQ;cO1O2S;eQ3bQ1Kp+01ep+01bfoO3S;fO1S;gQ2\Q2]Q1SQ;fO1S;hO2S;iQ3bQ1Mp+01ffpO2S;jO1S;kQ2\Q2]Q1SQ;jO1O2S;lQ3bQ1Mp+01gp+01WO2S;mO1S;nQ2\Q2]Q1SQ;mO1O2S;oQ3bQ1OQ1PfrO2S;pO1S;qQ2\Q2]Q1SQ;pO1O2S;rQ3bQ1OQ1Pp+01YO2S;sO1S;tQ2\Q2]Q1SQ;sO1S;uO2S;vQ3bQ1Ip+01jftO2S;wO1S;xQ2\Q2]Q1SQ;wO1O2S;yQ3bQ1Ip+01kp+01[O2S;zO1S;{Q2\Q2]Q1SQ;zO1S;|O2S;}Q3bp+01XO1Q2\Q2]Q1Sp+01XO1O2S;~Q3bfsO1Q2\Q2]Q1SfsO1O2S<0Q3bp+01^O1Q9?Q3bp+01nO1Q2\Q2]Q1Sp+01nO1O2S<1Q3bfzO1Q2\Q2]Q1SfzO1O2S<2Q5;Q4JQ1SQ:Yf{p+01aO2O1O2S<3Q5<Q2\Q2]Q1SQ:Yf|p+01bO2S<4O1O2Q2^Q2]Q4IQ4JQ1SQ:Yf}p+01cO2O1S<5O2O2pB1000pB1000S<6Q5=Q5>Q5?Q4JQ1SQ:Yf~p+01dO2O1S<7f1O3pB0000pB012XS<8Q5=Q5>Q2\Q2]Q4IQ4JQ<7O2O2pB1000pB112XS<9Q5;Q4JQ1Sf}O1O2S<:Q5<Q2\Q2]Q1Sf~O1O2S<;Q2^Q2]Q4IQ4JQ1Sp+01@O1O2S<<O2pB1000pB1000S<=Q5=Q5>Q5?Q4JQ1Sp+01AO1f1O3pB0000pB012XS<>Q5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01AO1O2O2pB1000pB112XS<?Q5;Q4JQ1Sp+01eO1O2S<@Q5<Q2\Q2]Q1Sp+01fO1O2S<AQ2^Q2]Q8:O2pB1000pB1000S<BQ5=Q5>Q5?Q4JQ1Sp+01hO1f1O3pB0000pB012XS<CQ5=Q5>Q2\Q2]Q9CO2pB1000pB112XS<Dp-0Q2[Q3uQ3vO1Q10Q3vO1Q6vQ3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q4;Q71Q3~Q2[O1Q40Q41Q41Q42f3O6O7Q4<Q41O1Q4;O8Q4BQ4CpB2128pB2129pB212:pB012;pB012lp-0Q2[Q1AQ4Ef1O2Q73pB1000pB112;pB112lf0Q2^Q1Sf~O1Q4IQ4JQ1Sp+01CO1O2S<EO2Q1Sf~O1f]O3pB212=pB212YpB212ZpB212}pB212~i327__sat18pB2132i337__sat19pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130i344Hlt0pB2134Q5;Q4JQ:\Q:eQ:bQ:kQ:hQ:nQ:lQ:rQ:qQ:vQ:uQ;1Q;0Q;6Q;4Q;@Q;=Q;CQ;AQ;EQ;DQ;IQ;HQ;SQ;PQ;YQ;VQ;_Q;^Q;`Q8OQ;bQ;aQ3bp+01`O1Q3pQ3bp+01`O1Q3pQ;dQ;eQ;gQ;iQ;kQ;lQ;nQ;oQ;qQ;rQ;tQ;vQ;xQ;yQ;{Q;}Q3bp+01XO1Q;~Q3bfsO1Q<0Q3bp+01^O1Q9?Q3bp+01nO1Q<1Q3bfzO1Q<2Q<3Q<6Q<8Q<9Q<:Q<=Q<>Q<?Q<@Q<BQ<CQ<DQ3uQ3vO1Q10Q3vO1Q3zQ2[O1Q3|Q2[O1Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q45Q2[Q4JO2S<FO4Q4:O7S<GQ4BQ4CpB2128pB2129pB212:Q5<f0pB212=S<HpB212YpB212ZpB212}pB212~pB2132pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134Q76Q2\Q2]Q:\O2Q2\Q2]g01;VS<IQ2]g01<3S<JQ1Sf\O1Q1Sp+01BO1O2O2S<KO2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q2[Q2[g01<PS<LQ2\f1f0O2O1pB0126pB0127S<MQ2]Q2]Q1;Q2[Q2]O2S<NQ:\Q<KQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q11Q1;Q2[Q1Sf0O1O2pB0127S<OQ:[Q<KQ2yQ11Q11Q11Q2[Q2[Q2[g01<nS<PQ1SQ1SQ1SQ2[Q2[Q<IQ2]Q<Jf1f0O2O2i351mpB0135pB012[S<Qg01=NS<Rf\Q1Sf\O1Q:dp+01BQ1Sp+01BO1Q:cOBO<S<SO<Q:eQ:bQ:kQ:hQ:nQ:lQ:rQ:qQ:vQ:uQ;1Q;0Q;6Q;4Q;@Q;=Q;CQ;AQ;EQ;DQ;IQ;HQ;SQ;PQ;YQ;VQ;_Q;^Q;`Q8OQ;bQ;aQ3bp+01`O1Q3pQ3bp+01`O1Q3pQ;dQ;eQ;gQ;iQ;kQ;lQ;nQ;oQ;qQ;rQ;tQ;vQ;xQ;yQ;{Q;}Q3bp+01XO1Q;~Q3bfsO1Q<0Q3bp+01^O1Q9?Q3bp+01nO1Q<1Q3bfzO1Q<2g01>5S<TQ2]Q<JQ1Sf{O1Q1Sp+01aO1O2S<UO2S<Vg01>WS<WQ1AQ2^Q2]Q<UO2Q13Q2[Q<IQ2]Q<UO2S<XQ<UO3O2Q1AQ2\Q<UQ2]O2Q13Q2[Q<XQ2]O3O2O2S<YQ<IQ2]Q<JQ1Sf|O1Q1Sp+01bO1O2O2S<ZQ2[Q5;Q4JQ<5O2S<[Q5<Q2\Q2]Q<7O2Q2^Q2]Q4IQ4JQ1SQ:Yp+01@p+01eO2S<\O1S<]O2O2pB1000pB1000S<^Q5=Q5>Q5?Q4JQ1SQ:Yp+01Ap+01fO2S<_O1S<`f1O3pB0000pB012XS<aQ5=Q5>Q2\Q2]Q4IQ4JQ<`O2S<bO2pB1000pB112XS<cQ5;Q4JQ1Sp+01@O1O2S<dQ5<Q2\Q2]Q1Sp+01AO1O2Q2^Q2]Q:`O2pB1000pB1000S<eQ5=Q5>Q5?Q4JQ1Sp+01CO1f1O3pB0000pB012XS<fQ5=Q5>Q2\Q2]Q<EO2pB1000pB112XS<gQ5;Q4JQ1Sp+01gO1O2S<hQ5<Q2\Q2]Q1Sp+01hO1O2S<iQ2^Q2]Q9FO2pB1000pB1000S<jQ5=Q5>Q5?Q4JQ1Sp+01jO1f1O3pB0000pB012XS<kQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01jO1O2O2pB1000pB112XS<lp-0Q2[Q2[Q2[Q5aQ3vQ6lQ6mQ2[Q8;Q6mQ2[Q6pQ2[Q6sQ6nQ2[Q1EQ9IO1S<mO2S<nO3Q6tO3S<oO3S<pQ6uO2Q3uQ3vO1O3S<qQ10Q3vO1Q3wQ2[Q3wQ2[Q3zQ2[O1f3Q3yO4S<rf1Q3wQ2[Q3zQ2[O1f3Q8=O4O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42g01?1S<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=g01?US<tQ2[Q48Q2[Q6wQ6wQ2rO1O1S<uO2S<vQ9TO3S<wO4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~Q<wO4Q4:O7O7Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q<wQ47Q46O4Q4:O7Q71Q3~Q2[O1Q40Q41Q41Q42f5O6S<xO7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q9UQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47Q<vO4Q4:O7S<yQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q:PQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q9TQ6~Q<vO4Q4:O7O6Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q9TQ4=Q<vO4Q4:O7Q4<Q41O1Q4;O8O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012tpB012lp-0Q2[Q2[Q2[Q<WQ1AQ2^Q2]Q<Jf2f1O2S<zO2Q13Q2[f0Q<zO3O2Q1AQ2\Q<zQ2]O2f3O2O2Q8?Q2\Q2qQ2rO1f4O2S<{Q9WQ1VpB1000Q2^f5f6O2Q2\Q2]f5O2pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112lS<|f0Q13Q2[f7Q2]O3S<}Q1Sp+01EO1Q1Sp+01jO1f7f8fHfNfVfWO9pB212=pB212ZpB212}pB212~pB2132pB2133i367__sat20pB2136i373z14pB2137i383H14pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134O4S<~O4S=0O4g01@8Q1SfXO1Q:]Q:`Q=0Q5FQ2[Q4IQ4JQ2pQ:\Q1Sp+01BO1O2S=1O2Q2[Q2^Q1SfYO1f0O2pB0125Q76Q13Q2[Q1Sf\O1Q=1O3S=2Q13Q2[Q1Sf\O1Q2pQ<KQ1Sp+01BO1O2S=3O3Q2dQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q2[Q2[Q<LQ13Q2[f1f0O3O1pB0126pB0127S=4Q1Sf\O1Q1Sf\O1Q:dQ=1Q=3Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q2pQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q2pQ2[Q2[Q1;Q2[g01@dS=5Q2[Q2[g01AGS=6Q2pf1f0O2O4O2pB0135pB012[Q:\Q<KQ<SQ1Sp+01BO1Q1Sp+01BO1Q:cOBO<Q:eQ:bQ:kQ:hQ:nQ:lQ:rQ:qQ:vQ:uQ;1Q;0Q;6Q;4Q;@Q;=Q;CQ;AQ;EQ;DQ;IQ;HQ;SQ;PQ;YQ;VQ;_Q;^Q;`Q8OQ;bQ;aQ3bp+01`O1Q3pQ3bp+01`O1Q3pQ;dQ;eQ;gQ;iQ;kQ;lQ;nQ;oQ;qQ;rQ;tQ;vQ;xQ;yQ;{Q;}Q3bp+01XO1Q;~Q3bfsO1Q<0Q3bp+01^O1Q9?Q3bp+01nO1Q<1Q3bfzO1Q<2Q<VQ<YQ<ZQ2[Q<[Q<^Q<aQ<cQ<dQ<eQ<fQ<gQ<hQ<jQ<kQ<lp-0p-0Q2[Q2[Q2[Q5aQ3vQ6lQ<oQ6uO2S=7Q3uQ3vO1O3Q10Q3vO1Q3wQ2[Q3yf1Q8=O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q<xQ43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q4?Q6~Q<tQ2[Q49Q9PO3S=8O4Q4:O7O7Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q=8Q47Q46O4Q4:O7Q71Q3~Q2[O1Q40Q41Q41Q42f6O6S=9O7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47Q9PO4Q4:O7S=:Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47Q49O4Q4:O7S=;Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q:PQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q9PQ6~Q49O4Q4:O7O6Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q9PQ4=Q49O4Q4:O7Q4<Q41O1Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~Q70Q2[Q4?Q9PO3O4Q4:O7O8O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012tpB012li394__p2pB0139p-0p-0Q2[Q2[Q2[Q<WQ1Af3Q13Q2[f1Q<Jf0f2O2S=<O3O2Q1AQ2\Q=<Q2]O2f4O2O2Q2\Q2qQ2rO1f3O2Q8?Q13Q2[f5f3O3Q1VpB1000Q2^f6f4O2Q13Q2[f5Q2pf6f7O2O3pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112lpB1139f0Q<}Q2^Q2]Q<JQ1Sp+01EO1Q1Sp+01jO1O2O2Q1Sp+01jO1f7Q1Sp+01EO1f8fHfNfVfWO:pB212=pB212ZpB212}pB212~pB2132pB2133pB2136pB2137pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134O4Q=2Q5FQ2[Q1Sf]O1Q2[Q2^Q1SfZO1Q4IQ4Jf0O2O2pB0125Q2_Q1Np+01Cf]O2Q2^Q1Sp+01CO1Q1Sf]O1O2S==Q2dQ11Q2[Q1NQ1SQ2^Q2kp+01CQ1Sp+01CO1Q:if]Q1Sf]O1Q:jO<f3O4Q==Q2_Q19Q13Q11p+01Df^O3S=>O1Q19Q13Q2[Q1Sp+01DO1Q1Sf^O1O3S=?O1S=@Q2cQ=>Q=?Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01DQ1Sp+01DO1Q3^f^Q1Sf^O1Q:mO<O3f5O4Q=@Q2_Q1Dp+01Ef_O2Q2\Q1Sp+01EO1Q1Sf_O1O2S=AQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01EQ1Sp+01EO1Q3af_Q1Sf_O1Q;>O<f9O4Q=AQ2_Q19Q13Q11p+01Tp+01SO3S=BO1Q19Q13Q2[Q1Sp+01TO1Q1Sp+01SO1O3S=CO1S=DQ2cQ=BQ=CQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01TQ1Sp+01TO1Q4|p+01SQ1Sp+01SO1Q3_O<O3p+01MO4Q=DQ2_Q1Nf]Q1OQ1PfaO2S=EO2Q2^Q1Sf]O1Q1SQ=EO1S=FO2S=GQ2dQ11Q2[Q1NQ1SQ2^Q2kf]Q1Sf]O1Q:jQ=EQ=FQ1;Q2[Q=FO2O<fAO4Q=GQ2_Q1DQ1Hf^Q1EQ1FO1O2S=HQ1HQ;2Q1Mp+01XfbO2S=IO2S=JO2Q2\Q2pQ1Sf^O1Q2qQ2rO1O2S=KQ2pQ;3Q1SQ=IO1S=LO2S=MO2S=NQ2dQ11Q2[Q1DQ1SQ2\Q2xQ=HQ=KQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{f^Q1Sf^O1Q:mQ1EQ1FO1Q2qQ2rO1Q2}OBQ=JQ=MQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q;2Q;3Q;5Q=IQ=LQ1;Q2[Q=LO2OBO<fFO4Q=NQ2_Q1DQ;7f_O2Q2\Q;:Q1Sf_O1O2S=OQ2dQ11Q2[Q1DQ1SQ2\Q2xQ;7Q;:Q;?f_Q1Sf_O1Q;>O<fKO4Q=OQ2_Q13Q11f`Q1HQ1Ip+01ZfdO2S=PQ3hO2S=QO3Q13Q2[Q1Sf`O1Q2pQ1SQ=PO1S=RQ3jO2S=SO3S=TQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ef`Q1Sf`O1Q9yQ=QQ=SQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q=PQ=RQ1;Q2[Q=RO2S=UQ3hQ3jQ1;Q2[Q3jO2OBO<fPO4Q=TQ2_Q1Dfep+01ZO2Q2\Q1SfeO1Q1Sp+01ZO1O2S=VQ2dQ11Q2[Q1DQ1SQ2\Q2xfeQ1SfeO1Q7Kp+01ZQ1Sp+01ZO1Q5mO<fUO4Q=VQ2_Q1DQ1EQ1FO1ffO2Q2\Q2qQ2rO1Q1SffO1O2S=WQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}ffQ1SffO1Q7OO<fZO4Q=WQ2_Q1Np+01IQ1OQ1Pp+01MO2S=XO2Q2^Q1Sp+01IO1Q1SQ=XO1S=YO2S=ZQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01IQ1Sp+01IO1Q;QQ=XQ=YQ1;Q2[Q=YO2O<flO4Q=ZQ2_Q1DQ1Hp+01JQ1EQ1FO1O2S=[Q1HQ;TQ1Mp+01^p+01NO2S=\O2S=]O2Q2\Q2pQ1Sp+01JO1Q2qQ2rO1O2S=^Q2pQ;UQ1SQ=\O1S=_O2S=`O2S=aQ2dQ11Q2[Q1DQ1SQ2\Q2xQ=[Q=^Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01JQ1Sp+01JO1Q;XQ1EQ1FO1Q2qQ2rO1Q2}OBQ=]Q=`Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q;TQ;UQ;WQ=\Q=_Q1;Q2[Q=_O2OBS=bO<fqO4Q=aQ2_Q1DQ7Dp+01KO2Q2\Q7GQ1Sp+01KO1O2S=cQ2dQ11Q2[Q1DQ1SQ2\Q2xQ7DQ7GQ7Lp+01KQ1Sp+01KO1Q7<O<fvO4Q=cQ2_Q13Q11p+01LQ1HQ56Q:GO2S=dO3Q13Q2[Q1Sp+01LO1Q2pQ57Q:HO2S=eO3S=fQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01LQ1Sp+01LO1Q:FQ=dQ=eQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q56Q57Q7NQ:GQ:HQ1;Q2[Q:HO2OBO<f{O4Q=fQ2_Q1Dp+01Qp+01`O2Q2\Q1Sp+01QO1Q1Sp+01`O1O2S=gQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01QQ1Sp+01QO1Q7op+01`Q1Sp+01`O1Q6UO<p+01AO4Q=gQ2_Q1DQ1EQ1FO1p+01RO2Q2\Q2qQ2rO1Q1Sp+01RO1O2S=hQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01RQ1Sp+01RO1Q7wO<p+01FO4Q=hQ3bp+01aO1Q2\Q2]Q1Sp+01aO1O2S=iQ3bp+01aO1Q=iQ3bQ1Kp+01ep+01cp+01UO3S=jO1Q2\Q2]Q1SQ=jO1O2Q3bQ1Kp+01fp+01cfpO3S=kO1Q2\Q2]Q1SQ=kO1S=lO2Q3bQ1Mp+01gfqO2S=mO1Q2\Q2]Q1SQ=mO1S=nO2Q3bQ1Mp+01hp+01XO2S=oO1Q2\Q2]Q1SQ=oO1O2Q3bQ5@O1Q2\Q2]Q5AO2Q3bQ1OQ1Pp+01ZO2S=pO1Q2\Q2]Q1SQ=pO1S=qO2Q3bQ1Ip+01kfuO2S=rO1Q2\Q2]Q1SQ=rO1O2Q3bQ1Ip+01lp+01\O2S=sO1Q2\Q2]Q1SQ=sO1S=tO2Q3bp+01YO1Q2\Q2]Q1Sp+01YO1O2Q3bftO1Q4MQ3bp+01_O1Q2\Q2]Q1Sp+01_O1O2Q3bp+01oO1Q2\Q2]Q1Sp+01oO1O2Q3bf{O1Q2\Q2]Q1Sf{O1O2Q5;Q4JQ1Sf|O1O2Q5<Q2\Q2]Q1Sf}O1O2S=uQ2^Q2]Q4IQ4JQ1Sf~O1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+01@O1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q<<O2pB1000pB112XQ5;Q4JQ<7O2Q5<Q2\Q2]Q<]O2Q2^Q2]Q<bO2pB1000pB1000Q5=Q5>Q5?Q4JQ1SQ:Yp+01Bp+01gO2S=vO1S=wf1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ=wO2O2pB1000pB112XQ9BQ9DQ9EQ9Gp-0Q2[Q2[Q3uQ3vO1Q10Q3vO1Q3{Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q72Q4@O7Q4<Q41O1Q4@O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012lp-0Q2[Q2[Q1Af2Q2^f0f1O2O2Q4FpB1000pB112;pB112<pB112lf0Q2\Q2]Q1Sp+01@O1O2Q4IQ4JQ1Sp+01DO1O2S=xQ1Sp+01@O1f^O4pB212=pB212YpB212ZpB212}pB212~pB2132pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134Q2pQ1SQ:Yf]p+01CO2O1S=yQ1Sp+01CO1O2f0O6pB212sg01AkS=zQ:]Q:`O2g01BHQ4JQ:\Q1Sp+01BO1Q<~Q:eQ:bQ:kQ:hQ:nQ:lQ:rQ:qQ:vQ:uQ;1Q;0Q;6Q;4Q;@Q;=Q;CQ;AQ;EQ;DQ;IQ;HQ;SQ;PQ;YQ;VQ;_Q;^Q;`Q8OQ;bQ;aQ3bp+01`O1Q3pQ3bp+01`O1Q3pQ;dQ;eQ;gQ;iQ;kQ;lQ;nQ;oQ;qQ;rQ;tQ;vQ;xQ;yQ;{Q;}Q3bp+01XO1Q;~Q3bfsO1Q<0Q3bp+01^O1Q9?Q3bp+01nO1Q<1Q3bfzO1Q<2Q<3Q<6Q<8Q<9Q<:Q<=Q<>Q<?Q<@Q<BQ<CQ<DQ2[Q2[Q3uQ3vO1Q10Q3vO1Q3wQ2[Q3wQ2[Q3zQ2[O1f2Q3yO4f1Q3zQ2[O1O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q=;Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q:PQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~Q9TO4Q4:O7O6Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q4=Q9TO4Q4:O7Q4<Q41O1Q4;O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<Q2[Q2[Q2\Q2qQ2rO1f0O2Q:QQ4GQ2\Q2]f3O2S={pB1000pB1000pB1000pB112;pB112<f0Q1Sp+01CO1Q1Sp+01hO1fFfTfUO5pB212=pB212YpB212ZpB212}pB212~pB2132pB2133pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134O5O6O5O4Q1AQ:_Q:aO2Q75p+01CQ:XQ1SfYO1Q4IQ4JQ=yO2O2S=|Q1Sf~O1f0f9f1O6Q13Q2[Q=|Q1Sf~O1O3Q5FQ2[Q:XQ1SfZO1Q4IQ4JQ1SQ:Yf^p+01DO2S=}O1S=~O2S>0O2S>1Q2[Q2^Q1Sf[O1Q=zQ4IQ4JQ1SQ:Yf_p+01EO2S>2O1S>3O2S>4Q5gO2O2pB0125g01BkQ1SfZO1Q>0Q5;Q4JQ=~Q2_Q1AQ2\Q2]Q>1O2S>5Q2^Q>1Q=xO2S>6O2Q1AQ2\Q2]Q:XQ1SfZO1Q4IQ4JQ<IQ2]Q<JQ1Sf^O1Q1Sp+01DO1O2O2S>7O2O2S>8O2Q2^Q>8Q=xO2O2S>9g01CTS>:Q>5Q>6Q2\Q2]Q:XQ2[f0pB0127Q1SfZO1O1S>;Q4IQ4JQ2[f0pB0127Q<QQ1Sf^O1Q1Sp+01DO1O2S><O1S>=O2S>>O2S>?O2Q2^Q>?Q4IQ4JQ2[f0pB0127Q1Sp+01DO1O1O2S>@O2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q<MQ2]Q2]Q<NQ>1Q>?Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ2[Q2[Q1;Q2[Q=5Q2[Q2[Q=6Q:Xf1f0O2O4O2pB0135pB012[S>AQ1SfZO1Q>;Q1;Q2[Q>;O2Q13Q2[Q1SfZO1Q>;O3eQ>0Q>>Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ2[Q2[Q1;Q2[Q=5Q2[Q2[Q=6Q4If1f0O2O4O2pB0135pB012[S>BQ4JQ4JQ1;Q2[Q4JO2S>CQ=~Q>=Q5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQ=}Q><Q2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<Rf^Q1Sf^O1Q:mp+01DQ1Sp+01DO1Q3^OBS>DO<OBOBS>EO<Q2dQ2[Q2[Q2^Q2[f0pB0127Q2^Q2[Q2[Q<LQ2^f1f0O2O1pB0126pB0127S>FQ>1Q>?Q>EQ=xQ>@Q1;Q2[Q>@O2Q13Q2[Q=xQ>@O3eO<O6f1O4S>GQ>9Q2_Q13Q2[Q:XQ1Sf[O1Q>4O2S>HQ1Sp+01AO1O3Q13Q2[Q:XQ1Sf[O1Q4IQ4JQ<IQ2]Q<JQ1Sf_O1Q1Sp+01EO1O2O2O2O2Q1Sp+01AO1O3S>IQ2dQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=4Q>HQ:XQ2[f0pB0127Q1Sf[O1O1S>JQ4IQ4JQ2[f0pB0127Q<QQ1Sf_O1Q1Sp+01EO1O2S>KO1S>LO2S>MO2Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1Sf[O1Q>JQ1;Q2[Q>JO2Q13Q2[Q1Sf[O1Q>JO3eQ>4Q>MQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQ>3Q>LQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQ>2Q>KQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<Rf_Q1Sf_O1Q;>p+01EQ1Sp+01EO1Q3aOBO<OBOBQ1Sp+01AO1Q2[f0pB0127Q1Sp+01AO1O1S>NQ1;Q2[Q>NO2Q13Q2[Q1Sp+01AO1Q>NO3eO<f1O4S>OQ>IQ2_Q1Np+01Ff`O2Q2^Q1Sp+01FO1Q1Sf`O1O2S>PQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01FQ1Sp+01FO1Q2gf`Q1Sf`O1Q9yO<f6O4S>QQ>PQ2_Q19Q77O1Q19Q78O1S>RQ2cQ77Q78Q7:O3f8O4S>SQ>RQ2_Q1Dp+01HfbO2Q2\Q1Sp+01HO1Q1SfbO1O2S>TQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01HQ1Sp+01HO1Q4QfbQ1SfbO1Q8FO<f<O4S>UQ>TQ2_Q19Q13Q11p+01Wp+01VO3S>VO1Q19Q13Q2[Q1Sp+01WO1Q1Sp+01VO1O3S>WO1S>XQ2cQ>VQ>WQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01WQ1Sp+01WO1Q7zp+01VQ1Sp+01VO1Q1;Q2[Q1Sp+01VO1O2S>YO<O3p+01PO4S>ZQ>XQ2_Q1Nf`Q1OQ1PfdO2S>[O2Q2^Q1Sf`O1Q1SQ>[O1S>\O2S>]Q2dQ11Q2[Q1NQ1SQ2^Q2kf`Q1Sf`O1Q9yQ>[Q>\Q1;Q2[Q>\O2O<fDO4S>^Q>]Q2_Q1DQ1HfaQ1EQ1FO1O2S>_Q1HQ1Ip+01[feO2S>`Q4~O2S>aO2Q2\Q2pQ1SfaO1Q2qQ2rO1O2S>bQ2pQ1SQ>`O1S>cQ50O2S>dO2S>eQ2dQ11Q2[Q1DQ1SQ2\Q2xQ>_Q>bQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{faQ1SfaO1Q79Q1EQ1FO1Q2qQ2rO1Q2}OBQ>aQ>dQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q>`Q>cQ1;Q2[Q>cO2S>fQ4~Q50Q1;Q2[Q50O2OBO<fIO4S>gQ>eQ2_Q1DQ1Ip+01\ffO2S>hfbO2Q2\Q1SQ>hO1S>iQ1SfbO1O2S>jQ2dQ11Q2[Q1DQ1SQ2\Q2xQ>hQ>iQ1;Q2[Q>iO2S>kfbQ1SfbO1Q8FO<fNO4S>lQ>jQ2_Q13Q11fcQ1HQ1Ip+01]fgO2S>mQ1Kp+01]p+01ZfgO3S>nO2S>oO3Q13Q2[Q1SfcO1Q2pQ1SQ>mO1S>pQ1SQ>nO1S>qO2S>rO3S>sQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efcQ1SfcO1Q1;Q2[Q1SfcO1O2S>tQ>oQ>rQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q>mQ>pQ1;Q2[Q>pO2Q>nQ>qQ1;Q2[Q>qO2OBO<fSO4S>uQ>sQ2_Q1Dfhp+01]O2Q2\Q1SfhO1Q1Sp+01]O1O2S>vQ2dQ11Q2[Q1DQ1SQ2\Q2xfhQ1SfhO1Q7]p+01]Q1Sp+01]O1Q5wO<fXO4S>wQ>vQ2_Q1DQ1EQ1FO1fiO2Q2\Q2qQ2rO1Q1SfiO1O2S>xQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}fiQ1SfiO1Q8cO<f]O4S>yQ>xQ2_Q1Np+01LQ1OQ1Pp+01PO2S>zO2Q2^Q1Sp+01LO1Q1SQ>zO1S>{O2S>|Q2dQ11Q2[Q1NQ1SQ2^Q2kp+01LQ1Sp+01LO1Q:FQ>zQ>{Q1;Q2[Q>{O2O<foO4S>}Q>|Q2_Q1DQ1Hp+01MQ1EQ1FO1O2S>~Q7SO2Q2\Q2pQ1Sp+01MO1Q2qQ2rO1O2S?0Q7WO2S?1Q2dQ11Q2[Q1DQ1SQ2\Q2xQ>~Q?0Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01MQ1Sp+01MO1Q3?Q1EQ1FO1Q2qQ2rO1Q2}OBQ7SQ7WQ7[O<ftO4S?2Q?1Q2_Q1DQ8Vp+01NO2Q2\Q8WQ1Sp+01NO1O2S?3Q2dQ11Q2[Q1DQ1SQ2\Q2xQ8VQ8WQ8Yp+01NQ1Sp+01NO1Q4eO<fyO4S?4Q?3Q2_Q13Q11p+01OQ1HQ8[Q1Kp+01cp+01ap+01SO3S?5O2S?6O3Q13Q2[Q1Sp+01OO1Q2pQ8_Q1SQ?5O1S?7O2S?8O3S?9Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01OQ1Sp+01OO1Q7aQ?6Q?8Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q8[Q8_Q8eQ?5Q?7Q1;Q2[Q?7O2OBO<f~O4S?:Q?9Q2_Q1Dp+01Tp+01cO2Q2\Q1Sp+01TO1Q1Sp+01cO1O2S?;Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01TQ1Sp+01TO1Q4|p+01cQ1Sp+01cO1Q1;Q2[Q1Sp+01cO1O2S?<O<p+01DO4S?=Q?;Q2_Q1DQ1EQ1FO1p+01UO2Q2\Q2qQ2rO1Q1Sp+01UO1O2S?>Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01UQ1Sp+01UO1Q9zO<p+01IO4S??Q?>Q3bp+01dO1Q9@Q3bp+01dO1Q9@Q3bQ8{O1S?@Q2\Q2]Q8~O2S?AQ3bQ1Kp+01ip+01ffsO3S?BO1S?CQ2\Q2]Q1SQ?BO1S?DO2S?EQ3bQ1Mp+01jftO2S?FO1S?GQ2\Q2]Q1SQ?FO1O2S?HQ3bQ1Mp+01kp+01[O2S?IO1S?JQ2\Q2]Q1SQ?IO1S?KO2S?LQ3bQ1OQ1PfvO2S?MO1S?NQ2\Q2]Q1SQ?MO1O2S?OQ3bQ1OQ1Pp+01]O2S?PO1S?QQ2\Q2]Q1SQ?PO1O2S?RQ3bQ1Ip+01nfxO2S?SO1S?TQ2\Q2]Q1SQ?SO1O2S?UQ85Q86Q3bp+01\O1Q87Q3bfwO1Q88Q3bp+01bO1Q89Q3bp+022O1Q6jQ3bf~O1Q<;Q<TQ2]Q<JQ1Sp+01@O1Q1Sp+01eO1O2S?VO2S?WQ<WQ1AQ2^Q2]Q?VO2Q13Q2[Q<IQ2]Q?VO2S?XQ?VO3O2Q1AQ2\Q?VQ2]O2Q13Q2[Q?XQ2]O3O2O2S?YQ<IQ2]Q<JQ1Sp+01AO1Q1Sp+01fO1O2O2S?ZQ2[Q5;Q4Jf0O2S?[Q5<Q73Q2^Q2]Q4IQ4Jf2O2O2pB1000pB1000S?\Q5=Q5>Q5?Q4Jf3f1O3pB0000pB012XS?]Q5=Q5>Q2\Q2]Q4IQ4Jf3O2O2pB1000pB112XS?^Q5;Q4JQ1Sp+01DO1O2S?_Q5<Q2\Q2]Q1Sp+01EO1O2S?`Q2^Q2]Q4IQ4JQ1Sp+01FO1O2O2pB1000pB1000S?aQ5=Q5>Q5?Q4JQ1Sp+01GO1f1O3pB0000pB012XS?bQ5=Q5>Q2\Q2]Q5MO2pB1000pB112XS?cQ5;Q4JQ1Sp+01kO1O2S?dQ5<Q6iQ2^Q2]Q4IQ4JQ1Sp+01mO1O2O2pB1000pB1000S?eQ5=Q5>Q5?Q4JQ1Sp+01nO1f1O3pB0000pB012XS?fQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01nO1O2O2pB1000pB112XS?gQ<HpB212ZpB212}pB212~pB2132pB2133pB2136pB2137pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134i3:5Hfir0pB213:i3;3Hd0pB213;Q76Q2\Q2]Q=~O2Q2\Q2]Q>7O2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q<MQ2]Q2]Q<NQ=~Q>7Q5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQ=}Q>7Q>DO<O<Q>GQ>9Q>OQ>IQ>QQ>PQ>SQ>RQ>UQ>TQ>ZQ>XQ>^Q>]Q>gQ>eQ>lQ>jQ>uQ>sQ>wQ>vQ>yQ>xQ>}Q>|Q?2Q?1Q?4Q?3Q?:Q?9Q?=Q?;Q??Q?>Q3bp+01dO1Q9@Q3bp+01dO1Q9@Q?@Q?AQ?CQ?EQ?GQ?HQ?JQ?LQ?NQ?OQ?QQ?RQ?TQ?UQ85Q86Q3bp+01\O1Q87Q3bfwO1Q88Q3bp+01bO1Q89Q3bp+022O1Q6jQ3bf~O1Q<;Q?WQ?YQ?ZQ2[Q?[Q?\Q?]Q?^Q?_Q?aQ?bQ?cQ?dQ?eQ?fQ?gp-0Q2[Q2[Q2[Q<qQ10Q3vO1Q3wQ2[Q3wQ2[Q3wQ2[Q8=f3Q3zQ2[O1O4f3Q3zQ2[O1O4f1Q<rO4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q<tQ2[Q48Q2[Q4>Q6{O1S?hO2S?iQ<vO3S?jO4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~Q?jO4Q4:O7O7Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q?jQ47Q46O4Q4:O7Q<xO7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<yQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47Q?iO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q:PQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q<vQ6~Q?iO4Q4:O7O6Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q<vQ4=Q?iO4Q4:O7Q4<Q41O1Q4;O8O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012tpB012lQ<|f0Q<}Q1Sp+01IO1Q1Sp+01nO1f7f8fHfNfVfWO9pB212=pB212ZpB212}pB212~pB2132pB2133pB2136pB2137pB2138pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;O4O4O3Q1Sp+01@O1f0O6Q2^Q1SfZO1Q=zQ>0Q2pQ1Sp+01@O1Q2qQ2rO1O2O2O2Q5FQ2[Q=zQ>4Q2pQ1Sp+01AO1Q2qQ2rO1O2O2Q2[Q2^Q1Sf\O1f0O2pB0125f0Q1Sg01D=S?kQ1OQ1PQ>2O2Q1Hp+01AQ1EQ1FO1O2O2O1S?lg01DTQ>2p+01AO2O6Q2^Q1Sf[O1Q?lO2Q11Q11Q1AQ1Nf1f0O2Q2^Q1Sf2O1Q1Sf1O1O2S?mpB1000Q2^Q1Sf1O1Q1Sf0O1O2Q1Nf2f1O2pB1000S?nQ?mQ1Nf3f2O2pB1000Q2kf1f0O2f0n2001000000120000000pB0135pB012[Q11Q11Q?npB1135pB112[f0f]Q?kQ1OQ1PQ:Yfap+01GO2O2Q1Hp+01CQ1EQ1FO1O2O2S?of1O3Q1Nf]Q?oO2Q76Q13Q11Q1HQ1Ep+01HO1Q:YfbQ1Ep+01HO1O2S?pO2S?qfbO3S?rQ13Q2[Q2pQ2pQ1Sp+01HO1Q2qQ2rO1O2S?sQ<IQ2]Q<JQ1SfbO1Q?sO2O2S?tO2S?uQ1SfbO1O3Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eQ?qQ?uQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q1Ep+01HO1Q?sQ5jQ11Q11Q2[Q2[Q1EQ1SQ1SQ5hQ5kp+01HQ1Sp+01HO1Q4QO<S?vQ?pQ?tQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfbQ1SfbO1Q8FQ1Ep+01HO1Q?sQ?vOBOBfbQ1SfbO1Q8FO<Q2_Q1Nf^Q?kQ1OQ1PQ:Yfbp+01HO2O2S?wQ1Hp+01DQ1EQ1FO1O2S?xO2S?yO2Q2^Q1Sf^O1Q=zQ1SQ?wO1S?zQ2pQ1Sp+01DO1Q2qQ2rO1O2S?{O2S?|O2S?}Q2dQ11Q2[Q1NQ1SQ2^Q2kf^Q1Sf^O1Q:mQ?yQ?|Q2yQ11Q11Q11Q2[Q2[Q2[g01F7S?~Q1SQ1SQ1SQ=zg01FWS@0Q?wQ?zQ1;Q2[Q?zO2Q?xQ?{Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01DQ1Sp+01DO1Q3^Q1EQ1FO1Q2qQ2rO1Q2}OBOBO<f0O4Q?}Q2_Q1AQ2\Q2]Q:XQ1Sf_O1Q4IQ4JQ1SQ:Yfcp+01IO2S@1O1S@2O2S@3O2S@4O2S@5Q2^Q@4Q4IQ4JQ1Sp+01IO1O2S@6O2S@7O2Q1AQ2\Q2]Q:XQ1Sf_O1Q4IQ4JQ<IQ2]Q<JQ1SfcO1Q1Sp+01IO1O2O2O2O2S@8O2Q2^Q@8Q@6O2O2S@9Q>:Q@5Q@7Q2\Q2]Q:XQ2[f0pB0127Q1Sf_O1O1S@:Q4IQ4JQ2[f0pB0127Q<QQ1SfcO1Q1Sp+01IO1O2S@;O1S@<O2S@=O2S@>O2Q2^Q@>Q4IQ4JQ2[f0pB0127Q1Sp+01IO1O1S@?O2S@@O2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q<MQ2]Q2]Q<NQ@4Q@>Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1Sf_O1Q@:Q1;Q2[Q@:O2Q13Q2[Q1Sf_O1Q@:O3eQ@3Q@=Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQ@2Q@<Q5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQ@1Q@;Q2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfcQ1SfcO1Q>tp+01IQ1Sp+01IO1Q;QOBO<OBOBS@AO<Q2dQ2[Q2[Q2^Q2[f0pB0127Q2^Q>FQ@4Q@>Q@AQ@6Q@@Q1;Q2[Q@@O2Q13Q2[Q@6Q@@O3eO<O6f6O4Q@9Q2_Q13Q2[Q:XQ1Sf`O1Q4IQ4JQ1SQ:Yfdp+01JO2S@BO1S@CO2S@DO2S@EQ1Sp+01FO1O3Q13Q2[Q:XQ1Sf`O1Q4IQ4JQ<IQ2]Q<JQ1SfdO1Q1Sp+01JO1O2O2S@FO2O2Q1Sp+01FO1O3S@GQ2dQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=4Q@EQ:XQ2[f0pB0127Q1Sf`O1O1S@HQ4IQ4JQ2[f0pB0127Q<QQ1SfdO1Q1Sp+01JO1O2S@IO1S@JO2S@KO2Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1Sf`O1Q@HQ1;Q2[Q@HO2Q13Q2[Q1Sf`O1Q@HO3eQ@DQ@KQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQ@CQ@JQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQ@BQ@IQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfdQ1SfdO1Q;Bp+01JQ1Sp+01JO1Q;XOBS@LO<OBOBQ1Sp+01FO1Q2[f0pB0127Q1Sp+01FO1O1S@MQ1;Q2[Q@MO2Q13Q2[Q1Sp+01FO1Q@MO3eO<f6O4Q@GQ2_Q1Np+01KfeO2Q2^Q1Sp+01KO1Q1SfeO1O2S@NQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01KQ1Sp+01KO1Q7<feQ1SfeO1Q7KO<f;O4Q@NQ2_Q19Q13Q11p+01LffO3S@OO1Q19Q13Q2[Q1Sp+01LO1Q1SffO1O3S@PO1S@QQ2cQ@OQ@PQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01LQ1Sp+01LO1Q:FffQ1SffO1Q7OO<O3f=O4Q@QQ2_Q1Dp+01MfgO2Q2\Q1Sp+01MO1Q1SfgO1O2S@RQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01MQ1Sp+01MO1Q3?fgQ1SfgO1Q7YO<fAO4Q@RQ8LQ8JQ2_Q1NfeQ1OQ1PfiO2S@SO2Q2^Q1SfeO1Q1SQ@SO1S@TO2S@UQ2dQ11Q2[Q1NQ1SQ2^Q2kfeQ1SfeO1Q7KQ@SQ@TQ1;Q2[Q@TO2O<fIO4Q@UQ2_Q1DQ1HffQ1EQ1FO1O2S@VQ1HQ1Ip+01`fjO2S@WQ1Mp+01`fjO2S@XO2S@YO2Q2\Q2pQ1SffO1Q2qQ2rO1O2S@ZQ2pQ1SQ@WO1S@[Q1SQ@XO1S@\O2S@]O2S@^Q2dQ11Q2[Q1DQ1SQ2\Q2xQ@VQ@ZQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{ffQ1SffO1Q7OQ1EQ1FO1Q2qQ2rO1Q2}OBQ@YQ@]Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q@WQ@[Q1;Q2[Q@[O2Q@XQ@\Q1;Q2[Q@\O2OBO<fNO4Q@^Q2_Q1DQ1Ip+01afkO2S@_fgO2Q2\Q1SQ@_O1S@`Q1SfgO1O2S@aQ2dQ11Q2[Q1DQ1SQ2\Q2xQ@_Q@`Q1;Q2[Q@`O2fgQ1SfgO1Q7YO<fSO4Q@aQ2_Q13Q11fhQ1HQ1Ip+01bflO2S@bQ1Kp+01bp+01_flO3S@cO2S@dO3Q13Q2[Q1SfhO1Q2pQ1SQ@bO1S@eQ1SQ@cO1S@fO2S@gO3S@hQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efhQ1SfhO1Q7]Q@dQ@gQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q@bQ@eQ1;Q2[Q@eO2Q@cQ@fQ1;Q2[Q@fO2OBO<fXO4Q@hQ2_Q1Dfmp+01bO2Q2\Q1SfmO1Q1Sp+01bO1O2S@iQ2dQ11Q2[Q1DQ1SQ2\Q2xfmQ1SfmO1Q1;Q2[Q1SfmO1O2S@jp+01bQ1Sp+01bO1Q1;Q2[Q1Sp+01bO1O2S@kO<f]O4Q@iQ2_Q1DQ1EQ1FO1fnO2Q2\Q2qQ2rO1Q1SfnO1O2S@lQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}fnQ1SfnO1Q1;Q2[Q1SfnO1O2S@mO<fbO4Q@lQ8mQ8lQ8uQ8tQ8yQ8xQ92Q91Q94Q93Q96Q95Q3bp+01iO1Q97Q3bp+01iO1Q97Q99Q9;Q3bQ1Kp+01np+01kfxO3S@nO1Q2\Q2]Q1SQ@nO1O2Q3bQ1Mp+01ofyO2S@oO1Q2\Q2]Q1SQ@oO1O2Q3bQ6:O1Q2\Q2]Q6>O2Q3bQ1OQ1Pf{O2S@pO1Q2\Q2]Q1SQ@pO1O2Q3bQ1OQ1PQ<4O2S@qO1Q2\Q2]Q1SQ@qO1O2Q3bQ1OQ1Pp+01cO2S@rO1Q2\Q2]Q1SQ@rO1O2Q3bQ1Ip+024f~O2S@sO1Q2\Q2]Q1SQ@sO1O2Q3bQ6VO1Q2\Q2]Q6YO2Q3bp+01bO1Q89Q3bf}O1Q=uQ3bp+01hO1Q<iQ3bp+028O1Q2\Q2]Q1Sp+028O1O2S@tQ3bp+01EO1Q?`Q<TQ2]Q<JQ1Sp+01FO1Q2pQ1Sp+01kO1Q2qQ2rO1O2O2S@uO2Q<WQ1AQ2^Q2]Q@uO2Q13Q2[Q<IQ2]Q@uO2S@vQ@uO3O2Q1AQ2\Q@uQ2]O2Q13Q2[Q@vQ2]O3O2O2Q<IQ2]Q<JQ1Sp+01GO1Q2pQ1Sp+01lO1Q2qQ2rO1O2O2O2Q2[Q<TQ2]Q<JQ1Sp+01HO1Q1Sp+01mO1O2S@wO2Q<WQ1AQ2^Q2]Q@wO2Q13Q2[Q<IQ2]Q@wO2S@xQ@wO3O2Q1AQ2\Q@wQ2]O2Q13Q2[Q@xQ2]O3O2O2Q<IQ2]Q<JQ1Sp+01IO1Q1Sp+01nO1O2O2Q2[Q?[Q?\Q?]Q?^Q5;Q4JQ1Sp+01LO1O2Q5<Q58Q2^Q2]Q4IQ4JQ1Sp+01NO1O2S@yO2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+01OO1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01OO1O2O2pB1000pB112XQ5;Q4JQ1Sp+023O1O2Q5<Q9AQ2^Q2]Q4IQ4JQ1Sp+025O1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+026O1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q6kO2pB1000pB112Xp-0Q2[Q2[Q2[Q2[Q5aQ3vQ=7Q5aQ3vQ6lQ6mQ2[Q8;Q6mQ2[Q<nQ6tO3S@zO3Q6uO2Q5aQ3vQ6lQ6mQ2[Q6nQ2[Q1EQ<mO1S@{O2S@|Q<oO3Q6uO2Q3uQ3vO1O3O3O3Q10Q3vO1Q3wQ2[Q3yf1Q3wQ2[Q3wQ2[Q3zQ2[O1f4Q3wQ2[Q9Of4Q3zQ2[O1O4O4f3Q3zQ2[O1O4O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q<tQ2[Q9PQ49O3S@}O4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q48Q2[Q6wQ9QO1O2S@~Q6~Q@}O4Q4:O7O7Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q@}Q47Q46O4Q4:O7Q=9O7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q<tQ2[Q9PQ70Q2[Q49Q6zO3SA0O3SA1O4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q4?Q6~QA1O4Q4:O7O7Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QA1Q47Q46O4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q4?Q6~Q46O4Q4:O7O7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q=;Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q=:Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q:PQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~Q9PO4Q4:O7O6Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q4=Q9PO4Q4:O7Q4<Q41O1Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q70Q2[QA0Q4?O3Q6~Q9PO4Q4:O7O8O8O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012lp-0Q2[Q2[Q2[Q2[Q<WQ1AQ2^Q2]Q<Jf2f0O2SA2O2Q13Q2[f3QA2O3O2Q1AQ2\QA2Q2]O2f4O2O2Q<WQ1AQ2^Q2]Q<Jf3Q2pf1Q2qQ2rO1O2O2SA3O2Q13Q2[f2QA3O3O2Q1AQ2\QA3Q2]O2Q13Q2[f2Q2]O3O2O2Q8?Q2\Q2qQ2rO1f5O2Q13Q2[f4f6O3Q1VpB1000Q2^f5f7O2Q13Q2[Q2pQ2pf6Q2qQ2rO1O2SA4f7O2f8O3pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112lf0Q<}f7Q1Sp+01QO1f9Q1Sp+026O1f8f:fKfQfYfZO;pB212=pB212~pB2132pB2133pB2136i3<7__sat21pB213<i3=7__sat22pB213=i3>3z16pB213>i3?3H16pB213?i3@3z15pB213@i3A3H15pB213Ai3B6cstr14pB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;i3C4Hub0pB213CO4Q?rQ13Q11Q1HQ1Ep+01IO1Q:YfcQ1Ep+01IO1O2SA5O2fcO3g01G:SA6Q11Q11p-0pB1000Q1Dg01H5SA7Q11p-0Q13Q11O1g01H\p-0p-0p-0g01I:O4O4Q1Dg01IXQ11Q1Dg01JRQ11Q1Dg01KHSA8O3O3Q?kQ1OQ1PQ:YfdQ1Ep+01JO1O2SA9O2SA:Q1Ip+01ZQ1Ep+01JO1O2O2SA;g01L0Q11Q1Dg01LcSA<Q11Q1Dg01MYQ11Q1DQA8O3O3QA;O4Q=PQ1Ip+01ZQ1HQ1Ep+01JO1QA9O2SA=O2QA6Q10Q11O1Q11Q11pB112qQ13Q10Q11O1O1SA>QA7Q11Q11Q13Q11O1Q13Q11O1O4SA?Q1Ig01NNQ10Q11O1Q11Q11pB112qpB1000SA@QA7Q10Q11O1Q11Q11pB112qQA>QA?O4SAAQA<QA@QAAg01O;SABQ10Q11O1Q11Q11pB112qQA?QABQ11Q11Q13Q11O1g01P2Q11O1O4O4O3Q1IO4p+01Zg01PaQ10Q11O1p+01ZO2fdQA=g01QMQ11Q13Q11O1g01R8Q11O1QA=fdf0O6O;O;i3D5lemmapB013Df0g01Rgp+01YQ1Ep+01IO1QA5O3O2pB212sQ1DQ?kQ1OQ1PQ?pO2Q1Ip+01XQ1Ep+01HO1O2O2Q;2O2Q5FQ11Q1Ip+01YQ1Ep+01IO1O2Q11Q1DQ?kQA:f0O2Q=PO2pB012[f0Q?kQ1PQ:3O2SACg01TFp+01Yp+01IO2O6Q1DQ?kQ1OQ1PQA5O2QACO2Q;7O2Q76Q13Q11Q1EQA9O1SADQ@BO3SAEQ13Q2[Q2pQ<IQ2]Q<JQ1SfdO1Q=^O2O2SAFQ2qQ2rO1O2SAGQ@FO3Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eQADQAGQ5jQ11Q11Q2[Q2[Q1EQ1SQ1SQ5hQ5kQA9QAFQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfdQ1SfdO1Q;BQ1Ep+01JO1Q=^Q5jQ11Q11Q2[Q2[Q1EQ1SQ1SQ5hQ5kp+01JQ1Sp+01JO1Q;XO<OBO<Q@BQ@FQ@LO<Q2_Q1DQ?kQA:Q?kQ1PQ1HQ:9Q1Mp+01Zp+01JO2SAHO2SAIO2SAJO2SAKQ=PO2Q2\Q=zQ1SQA:O1SALQ=zQ4JQ2pQ::Q1SQAHO1SAMO2SANO2SAOO2SAPQ=RO2SAQQ2dQ11Q2[Q1DQ1SQ2\Q2xQAKQAPQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QA:QALQ1;Q2[QALO2QAJQAOQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0Q1PQ4JQ>CQAIQANQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q:9Q::Q:<QAHQAMQ1;Q2[QAMO2OBOBOBQ=PQ=RQ=UO<f0O4QAQQ2_Q1NfaQ?kQ1OQ1PQ:Yfep+01KO2SARO2SASQ1Hp+01GQ1EQ1FO1O2SATO2SAUO2Q2^Q1SfaO1Q=zQ1SQASO1SAVQ2pQ1Sp+01GO1Q2qQ2rO1O2SAWO2SAXO2SAYQ2dQ11Q2[Q1NQ1SQ2^Q2kfaQ1SfaO1Q79QAUQAXQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QASQAVQ1;Q2[QAVO2SAZQATQAWQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01GQ1Sp+01GO1Q2fQ1EQ1FO1Q2qQ2rO1Q2}OBSA[OBO<f3O4QAYQ2_Q1AQ2\Q2]Q:XQ1SfbO1Q4IQ4JQ1SQ:Yffp+01LO2SA\O1SA]O2SA^O2SA_O2SA`Q2^QA_Q4IQ4JQ1Sp+01LO1O2SAaO2SAbO2Q1AQ2\Q2]Q:XQ1SfbO1Q4IQ4JQ<IQ2]Q<JQ1SffO1Q1Sp+01LO1O2O2O2O2SAcO2Q2^QAcQAaO2O2SAdQ>:QA`QAbQ2\Q2]Q:XQ2[f0pB0127Q1SfbO1O1SAeQ4IQ4JQ2[f0pB0127Q<QQ1SffO1Q1Sp+01LO1O2SAfO1SAgO2SAhO2SAiO2Q2^QAiQ4IQ4JQ2[f0pB0127Q1Sp+01LO1O1O2SAjO2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q<MQ2]Q2]Q<NQA_QAiQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1SfbO1QAeQ1;Q2[QAeO2Q13Q2[Q1SfbO1QAeO3eQA^QAhQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQA]QAgQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQA\QAfQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RffQ1SffO1Q7Op+01LQ1Sp+01LO1Q:FOBO<OBOBSAkO<Q2dQ2[Q2[Q2^Q2[f0pB0127Q2^Q>FQA_QAiQAkQAaQAjQ1;Q2[QAjO2Q13Q2[QAaQAjO3eO<O6f9O4QAdQ2_Q13Q2[Q:XQ1SfcO1Q4IQ4JQ1SQ:Yfgp+01MO2SAlO1SAmO2SAnO2SAoQ1Sp+01IO1O3Q13Q2[Q:XQ1SfcO1Q4IQ4JQ<IQ2]Q<JQ1SfgO1Q1Sp+01MO1O2O2O2O2SApQ1Sp+01IO1O3SAqQ2dQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=4QAoQ:XQ2[f0pB0127Q1SfcO1O1SArQ4IQ4JQ2[f0pB0127Q<QQ1SfgO1Q1Sp+01MO1O2SAsO1SAtO2SAuO2SAvQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1SfcO1QArQ1;Q2[QArO2Q13Q2[Q1SfcO1QArO3eQAnQAuQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQAmQAtQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQAlQAsQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfgQ1SfgO1Q7Yp+01MQ1Sp+01MO1Q3?OBO<OBOBSAwQ1Sp+01IO1Q@?Q1;Q2[Q@?O2Q13Q2[Q1Sp+01IO1Q@?O3eO<f9O4QAqQ2_Q1Np+01NfhO2Q2^Q1Sp+01NO1Q1SfhO1O2SAxQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01NQ1Sp+01NO1Q4efhQ1SfhO1Q7]O<f>O4QAxQ2_Q19Q13Q11p+01OfiO3SAyO1Q19Q13Q2[Q1Sp+01OO1Q1SfiO1O3SAzO1SA{Q2cQAyQAzQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01OQ1Sp+01OO1Q7afiQ1SfiO1Q8cO<O3f@O4QA{Q2_Q1Dp+01PfjO2Q2\Q1Sp+01PO1Q1SfjO1O2SA|Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01PQ1Sp+01PO1Q7kfjQ1SfjO1Q8iO<fDO4QA|Q2_Q19Q13Q11p+01_p+01^O3SA}O1Q19Q13Q2[Q1Sp+01_O1Q1Sp+01^O1O3SA~O1SB0Q2cQA}QA~Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01_Q1Sp+01_O1Q6Qp+01^Q1Sp+01^O1Q6GO<O3p+01XO4QB0Q2_Q1NfhQ1OQ1PflO2SB1O2Q2^Q1SfhO1Q1SQB1O1SB2O2SB3Q2dQ11Q2[Q1NQ1SQ2^Q2kfhQ1SfhO1Q7]QB1QB2Q1;Q2[QB2O2O<fLO4QB3Q2_Q1DQ8ZQ1HQ1Ip+01cfmO2SB4Q1Mp+01cfmO2SB5O2SB6O2Q2\Q8^Q2pQ1SQB4O1SB7Q1SQB5O1SB8O2SB9O2SB:Q2dQ11Q2[Q1DQ1SQ2\Q2xQ8ZQ8^Q8dQB6QB9Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QB4QB7Q1;Q2[QB7O2QB5QB8Q1;Q2[QB8O2OBO<fQO4QB:Q2_Q1DQ3sfjO2Q2\Q3tQ1SfjO1O2SB;Q2dQ11Q2[Q1DQ1SQ2\Q2xQ3sQ3tQ1;Q2[Q3tO2SB<fjQ1SfjO1Q8iO<fVO4QB;Q2_Q13Q11fkQ1HQ1Ip+01efoO2SB=Q;fO2SB>O3Q13Q2[Q1SfkO1Q2pQ1SQB=O1SB?Q;hO2SB@O3SBAQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efkQ1SfkO1Q1;Q2[Q1SfkO1O2SBBQB>QB@Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QB=QB?Q1;Q2[QB?O2SBCQ;fQ;hQ1;Q2[Q;hO2OBO<f[O4QBAQ2_Q1Dfpp+01eO2Q2\Q1SfpO1Q1Sp+01eO1O2SBDQ2dQ11Q2[Q1DQ1SQ2\Q2xfpQ1SfpO1Q1;Q2[Q1SfpO1O2p+01eQ1Sp+01eO1Q1;Q2[Q1Sp+01eO1O2O<f`O4QBDQ2_Q1DQ1EQ1FO1fqO2Q2\Q2qQ2rO1Q1SfqO1O2SBEQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}fqQ1SfqO1Q1;Q2[Q1SfqO1O2SBFO<feO4QBEQ2_Q1Np+01TQ1OQ1Pp+01XO2SBGO2Q2^Q1Sp+01TO1Q1SQBGO1SBHO2SBIQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01TQ1Sp+01TO1Q4|QBGQBHQ1;Q2[QBHO2O<fwO4QBIQ2_Q1DQ1Hp+01UQ1EQ1FO1O2SBJQ1HQ1Ip+01ip+01YO2SBKQ1Mp+01ip+01YO2SBLO2SBMO2Q2\Q2pQ1Sp+01UO1Q2qQ2rO1O2SBNQ2pQ1SQBKO1SBOQ1SQBLO1SBPO2SBQO2SBRQ2dQ11Q2[Q1DQ1SQ2\Q2xQBJQBNQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01UQ1Sp+01UO1Q9zQ1EQ1FO1Q2qQ2rO1Q2}OBQBMQBQQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QBKQBOQ1;Q2[QBOO2QBLQBPQ1;Q2[QBPO2OBO<f|O4QBRQ2_Q1DQ1Ip+01jp+01ZO2SBSp+01VO2Q2\Q1SQBSO1SBTQ1Sp+01VO1O2SBUQ2dQ11Q2[Q1DQ1SQ2\Q2xQBSQBTQ1;Q2[QBTO2SBVp+01VQ1Sp+01VO1Q>YO<p+01BO4QBUQ2_Q13Q11p+01WQ1HQ;zQ7~O2SBWO3Q13Q2[Q1Sp+01WO1Q2pQ;|Q80O2SBXO3SBYQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01WQ1Sp+01WO1Q7zQBWQBXQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q;zQ;|Q1;Q2[Q;|O2SBZQ7~Q80Q1;Q2[Q80O2OBO<p+01GO4QBYQ2_Q1Dp+01\p+01kO2Q2\Q1Sp+01\O1Q1Sp+01kO1O2SB[Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01\Q1Sp+01\O1Q5tp+01kQ1Sp+01kO1Q1;Q2[Q1Sp+01kO1O2O<p+01LO4QB[Q2_Q1DQ1EQ1FO1p+01]O2Q2\Q2qQ2rO1Q1Sp+01]O1O2SB\Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01]Q1Sp+01]O1Q5wO<p+01QO4QB\Q3bp+01lO1Q6iQ3bp+01lO1Q6iQ3bQ1Kp+020p+01np+01`O3SB]O1Q2\Q2]Q1SQB]O1O2Q3bQ1Kp+021p+01nf{O3SB^O1Q2\Q2]Q1SQB^O1O2Q3bQ1Mp+022f|O2SB_O1Q2\Q2]Q1SQB_O1O2Q3bQ6JO1Q2\Q2]Q6NO2Q3bQ1OQ1Pf~O2SB`O1Q2\Q2]Q1SQB`O1O2Q3bQ1OQ1PQ<\O2SBaO1Q2\Q2]Q1SQBaO1O2Q3bQ1OQ1Pp+01fO2SBbO1Q2\Q2]Q1SQBbO1O2Q3bQ1Ip+027p+01BO2SBcO1Q2\Q2]Q1SQBcO1O2Q3bQ1Ip+028p+01hO2SBdO1Q2\Q2]Q1SQBdO1O2Q3bQ1OQ1PQ:Yp+01DQ1Ep+01iO1O2O2SBeO1Q2\Q2]Q1SQBeO1O2Q3bp+01fO1Q<AQ3bp+01BO1Q2\Q2]Q1Sp+01BO1O2Q3bp+01lO1Q6iQ3bp+02<O1Q2\Q2]Q1Sp+02<O1O2Q3bp+01IO1Q2\Q2]Q1Sp+01IO1O2Q<TQ2]Q<JQ1Sp+01JO1Q1Sp+01oO1O2SBfO2Q<WQ1AQ2^Q2]QBfO2Q13Q2[Q<IQ2]QBfO2SBgQBfO3O2Q1AQ2\QBfQ2]O2Q13Q2[QBgQ2]O3O2O2Q<IQ2]Q<JQ1Sp+01KO1Q1Sp+020O1O2SBhO2SBiQ2[Q<TQ2]Q<JQ1Sp+01LO1Q2pQ1Sp+021O1Q2qQ2rO1O2O2SBjO2Q<WQ1AQ2^Q2]QBjO2Q13Q2[Q<IQ2]QBjO2SBkQBjO3O2Q1AQ2\QBjQ2]O2Q13Q2[QBkQ2]O3O2O2Q<IQ2]Q<JQ1Sp+01MO1Q2pQ1Sp+022O1Q2qQ2rO1O2O2O2Q2[Q5;Q4Jf2O2Q5<Q={Q2^Q2]Q4IQ4Jf4O2O2pB1000pB1000Q5=Q5>Q5?Q4Jf5f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4Jf5O2O2pB1000pB112XQ5;Q4JQ1Sp+01PO1O2SBlQ5<Q2\Q2]Q1Sp+01QO1O2Q2^Q2]Q4IQ4JQ1Sp+01RO1O2SBmO2pB1000pB1000SBnQ5=Q5>Q5?Q4JQ1Sp+01SO1f1O3pB0000pB012XSBoQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01SO1O2O2pB1000pB112XSBpQ5;Q4JQ1Sp+027O1O2SBqQ5<Q@tQ2^Q2]Q4IQ4JQ1Sp+029O1O2SBrO2pB1000pB1000SBsQ5=Q5>Q5?Q4JQ1Sp+02:O1f1O3pB0000pB012XSBtQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+02:O1O2SBuO2pB1000pB112XSBvp-0Q2[Q2[Q2[Q2[Q5aQ3vQ6lQ6mQ2[Q6nQ2[Q1EQ@{O1SBwO2SBxQ<pO3Q6uO2Q5aQ3vQ6lQ6mQ2[Q6nQ2[Q1EQBwO1SByO2Q6mQ2[Q6pQ2[Q6sQBxO3Q@zO3SBzO3Q6uO2Q5aQ3vQ6lQBzQ6uO2Q5aQ3vQ6lQ6mQ2[QBxQ<oO3Q6uO2Q3uQ3vO1O3O3O3O3Q10Q3vO1Q3wQ2[Q3wQ2[Q3zQ2[O1f2Q3wQ2[Q3zQ2[O1f4Q9OO4O4f1Q3wQ2[Q3wQ2[Q3zQ2[O1f4Q8=O4f4Q3zQ2[O1O4O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q<tQ2[Q48Q2[Q4>Q<uO1O2SB{Q70Q2[Q48Q2[Q6wQ9SO1O2SB|Q6zO3O3SB}O4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~QB}O4Q4:O7O7Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QB}Q47Q46O4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q49Q6~Q46O4Q4:O7O7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q<tQ2[QB{QB|O3SB~O4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q4?Q6~QB~O4Q4:O7O7Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QB~Q47Q46O4Q4:O7Q=9O7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47QB|O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47QB{O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q:PQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QB|Q6~QB{O4Q4:O7O6Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QB|Q4=QB{O4Q4:O7Q4<Q41O1Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QA0Q6~Q4?O4Q4:O7O8O8O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012lp-0Q2[Q2[Q2[Q2[Q<WQ1AQ2^Q2]Q<Jf3Q2pf2Q2qQ2rO1O2O2SC0O2Q13Q2[f0QC0O3O2Q1AQ2\QC0Q2]O2Q13Q2[f0Q2]O3O2O2Q<WQ1AQ2^Q2]Q<Jf4f3O2SC1O2Q13Q2[f2QC1O3O2Q1AQ2\QC1Q2]O2f5O2O2Q<{Q9VQ13Q2[f6f7O3Q1VpB1000Q2^f7f8O2Q13Q2[QA4f7O3pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112lf0Q13Q2[f9Q2]O3Q1Sp+01UO1Q1Sp+02:O1f9f7f8f:fLfRfZf[O;pB212=pB2132pB2133pB2136pB213<pB213=i3E7__sat23pB213Ei3F3z17pB213Fi3G3H17pB213GpB213>pB213?i3H6cstr15pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213Ci3I6Hmono0pB213IO4QAEQ5FQ11Q1EQ:YfeQ1Ep+01KO1O2SC2O1SC3Q11Q13Q11Q1OQ1Pf0O2Q?kQ1PQ1OQ1PQ:YffQ1Ep+01LO1O2O2SC4O2O3pB012[Q76Q13Q11Q?~Q1PQ1OQ1PQC2O2SC5O2SC6Q?kQ1PQC5O2SC7O3Q13Q2[Q=zQ4JQ1SQC5O1SC8O2SC9QC9O3Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eQC6QC9Q2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0Q1PQ4JQ>CQC5QC8Q1;Q2[QC8O2SC:OBSC;QC7QC9QC;O<Q2_Q1DQ?kQC5Q?kQ1PQ1HQ:=Q1Mp+01[p+01KO2SC<O2SC=O2SC>O2SC?Q>`O2Q2\Q=zQC8Q=zQ4JQ2pQ:@Q1SQC<O1SC@O2SCAO2SCBO2SCCQ>cO2SCDQ2dQ11Q2[Q1DQ1SQ2\Q2xQC?QCCQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QC5QC8QC:QC>QCBQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0Q1PQ4JQ>CQC=QCAQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q:=Q:@Q:DQC<QC@Q1;Q2[QC@O2OBOBOBQ>`Q>cQ>fO<f1O4QCDQ2_Q1NfbQ?kQ1OQ1PQA\O2SCEQ1Hp+01HQ1EQ1FO1O2SCFO2SCGO2Q2^Q1SfbO1Q=zQ1SQCEO1SCHQ?sO2SCIO2SCJQ2dQ11Q2[Q1NQ1SQ2^Q2kfbQ1SfbO1Q8FQCGQCIQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QCEQCHQ1;Q2[QCHO2QCFQ?sQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01HQ1Sp+01HO1Q4QQ1EQ1FO1Q2qQ2rO1Q2}OBOBSCKO<f4O4QCJQ2_Q1AQ2\Q2]QAoO2SCLQ2^QAoQ4IQ4JQ1Sp+01MO1O2SCMO2SCNO2Q1AQ2\Q2]QApO2Q2^QApQCMO2O2SCOQ>:QCLQCNQ2\Q2]QAvO2Q2^QAvQ4IQ4JQ2[f0pB0127Q1Sp+01MO1O1SCPO2SCQO2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q<MQ2]Q2]Q<NQAoQAvQAwO<Q2dQ2[Q2[Q2^Q2[f0pB0127Q2^Q>FQAoQAvQAwQCMQCQQ1;Q2[QCQO2Q13Q2[QCMQCQO3eO<O6f:O4QCOQ2_Q13Q2[Q:XQ1SfdO1Q4IQ4JQ1SQ:Yfhp+01NO2SCRO1SCSO2SCTO2SCUQ1Sp+01JO1O3Q13Q2[Q:XQ1SfdO1Q4IQ4JQ<IQ2]Q<JQ1SfhO1Q1Sp+01NO1O2O2O2O2SCVQ1Sp+01JO1O3SCWQ2dQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=4QCUQ:XQ2[f0pB0127Q1SfdO1O1SCXQ4IQ4JQ2[f0pB0127Q<QQ1SfhO1Q1Sp+01NO1O2SCYO1SCZO2SC[O2SC\Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1SfdO1QCXQ1;Q2[QCXO2Q13Q2[Q1SfdO1QCXO3eQCTQC[Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQCSQCZQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQCRQCYQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfhQ1SfhO1Q7]p+01NQ1Sp+01NO1Q4eOBO<OBOBSC]Q1Sp+01JO1Q2[f0pB0127Q1Sp+01JO1O1SC^Q1;Q2[QC^O2Q13Q2[Q1Sp+01JO1QC^O3eO<f:O4QCWQ2_Q1Np+01OfiO2Q2^Q1Sp+01OO1Q1SfiO1O2SC_Q2dQ11Q2[Q1NQ1SQ2^Q2kp+01OQ1Sp+01OO1Q7afiQ1SfiO1Q8cO<f?O4QC_Q2_Q19Q13Q11p+01PfjO3SC`O1Q19Q13Q2[Q1Sp+01PO1Q1SfjO1O3SCaO1SCbQ2cQC`QCaQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01PQ1Sp+01PO1Q7kfjQ1SfjO1Q8iO<O3fAO4QCbQ2_Q1Dp+01QfkO2Q2\Q1Sp+01QO1Q1SfkO1O2SCcQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01QQ1Sp+01QO1Q7ofkQ1SfkO1QBBO<fEO4QCcQ2_Q19Q13Q11p+01`p+01_O3SCdO1Q19Q13Q2[Q1Sp+01`O1Q1Sp+01_O1O3SCeO1SCfQ2cQCdQCeQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01`Q1Sp+01`O1Q6Up+01_Q1Sp+01_O1Q6QO<O3p+01YO4QCfQ2_Q1NfiQ1OQ1PfmO2SCgO2Q2^Q1SfiO1Q1SQCgO1SChO2SCiQ2dQ11Q2[Q1NQ1SQ2^Q2kfiQ1SfiO1Q8cQCgQChQ1;Q2[QChO2O<fMO4QCiQ2_Q1DQ1HfjQ1EQ1FO1O2SCjQ1HQ3sQ1Mp+01dfnO2SCkO2SClO2Q2\Q2pQ1SfjO1Q2qQ2rO1O2SCmQ2pQ3tQ1SQCkO1SCnO2SCoO2SCpQ2dQ11Q2[Q1DQ1SQ2\Q2xQCjQCmQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fjQ1SfjO1Q8iQ1EQ1FO1Q2qQ2rO1Q2}OBQClQCoQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q3sQ3tQB<QCkQCnQ1;Q2[QCnO2OBO<fRO4QCpQ2_Q1DQB=fkO2Q2\QB?Q1SfkO1O2SCqQ2dQ11Q2[Q1DQ1SQ2\Q2xQB=QB?QBCfkQ1SfkO1QBBO<fWO4QCqQ2_Q13Q11flQ1HQ:MQ=kO2SCrO3Q13Q2[Q1SflO1Q2pQ:NQ=lO2SCsO3SCtQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eflQ1SflO1Q1;Q2[Q1SflO1O2SCuQCrQCsQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q:MQ:NQ1;Q2[Q:NO2SCvQ=kQ=lQ1;Q2[Q=lO2OBO<f\O4QCtQ2_Q1Dfqp+01fO2Q2\Q1SfqO1Q1Sp+01fO1O2SCwQ2dQ11Q2[Q1DQ1SQ2\Q2xfqQ1SfqO1QBFp+01fQ1Sp+01fO1Q6_O<faO4QCwQ2_Q1DQ1EQ1FO1frO2Q2\Q2qQ2rO1Q1SfrO1O2SCxQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}frQ1SfrO1Q1;Q2[Q1SfrO1O2SCyO<ffO4QCxQ2_Q1Np+01UQ;sO2Q2^Q1Sp+01UO1Q;uO2SCzQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01UQ1Sp+01UO1Q9zQ;sQ;uQ1;Q2[Q;uO2O<fxO4QCzQ2_Q1DQ1Hp+01VQ1EQ1FO1O2SC{Q1HQBSQ1Mp+01jp+01ZO2SC|O2SC}O2Q2\Q2pQ1Sp+01VO1Q2qQ2rO1O2SC~Q2pQBTQ1SQC|O1SD0O2SD1O2SD2Q2dQ11Q2[Q1DQ1SQ2\Q2xQC{QC~Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01VQ1Sp+01VO1Q>YQ1EQ1FO1Q2qQ2rO1Q2}OBQC}QD1Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QBSQBTQBVQC|QD0Q1;Q2[QD0O2OBO<f}O4QD2Q2_Q1DQ;zp+01WO2Q2\Q;|Q1Sp+01WO1O2SD3Q2dQ11Q2[Q1DQ1SQ2\Q2xQ;zQ;|QBZp+01WQ1Sp+01WO1Q7zO<p+01CO4QD3Q2_Q13Q11p+01XQ1HQ=sQ1Kp+01lp+01jp+01\O3SD4O2SD5O3Q13Q2[Q1Sp+01XO1Q2pQ=tQ1SQD4O1SD6O2SD7O3SD8Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01XQ1Sp+01XO1Q7|QD5QD7Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q=sQ=tQ1;Q2[Q=tO2SD9QD4QD6Q1;Q2[QD6O2OBO<p+01HO4QD8Q2_Q5uQ5vQ5xp+01MO4Q5vQ2_Q1DQ1EQ1FO1p+01^O2Q2\Q2qQ2rO1Q1Sp+01^O1O2SD:Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01^Q1Sp+01^O1Q6GO<p+01RO4QD:Q3bp+01mO1Q2\Q2]Q1Sp+01mO1O2SD;Q3bp+01mO1QD;Q3bQ1Kp+021p+01op+01aO3SD<O1Q2\Q2]Q1SQD<O1O2Q3bQ1Kp+022p+01of|O3SD=O1Q2\Q2]Q1SQD=O1O2Q3bQ1Mp+023f}O2SD>O1Q2\Q2]Q1SQD>O1O2Q3bQ1Mp+024p+01dO2SD?O1Q2\Q2]Q1SQD?O1O2Q3bQ3BO1Q2\Q2]Q3CO2Q3bQ1OQ1PQ<_O2SD@O1Q2\Q2]Q1SQD@O1O2Q3bQ1OQ1Pp+01gO2SDAO1Q2\Q2]Q1SQDAO1O2Q3bQ1Ip+028p+01CO2SDBO1Q2\Q2]Q1SQDBO1O2Q3bQ9XO1Q2\Q2]Q9YO2Q3bQ1OQ1PQ:Yp+01EQ1Ep+01jO1O2O2SDCO1Q2\Q2]Q1SQDCO1O2Q3bp+01gO1Q7}Q3bp+01CO1Q2\Q2]Q1Sp+01CO1O2Q3bp+01mO1QD;Q3bp+02=O1Q2\Q2]Q1Sp+02=O1O2Q3bp+01JO1Q2\Q2]Q1Sp+01JO1O2Q<TQ2]QBhO2Q<WQ1AQ2^Q2]QBhO2Q13Q2[QBiQBhO3O2Q1AQ2\QBhQ2]O2Q13Q2[QBiQ2]O3O2O2Q<IQ2]Q<JQ1Sp+01LO1Q1Sp+021O1O2SDDO2SDEQ2[Q?[Q?\Q?]Q?^Q5;Q4JQ1Sp+01OO1O2Q5<Q2\Q2]Q1Sp+01PO1O2Q2^Q2]Q4IQ4JQ1Sp+01QO1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+01RO1f1O3pB0000pB012XQ5=Q5>Q2\Q2]QBmO2pB1000pB112XQ5;Q4JQ1Sp+026O1O2Q5<Q2\Q2]Q1Sp+027O1O2Q2^Q2]Q4IQ4JQ1Sp+028O1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+029O1f1O3pB0000pB012XQ5=Q5>Q2\Q2]QBrO2pB1000pB112XQ2[Q3uQ3vO1Q10Q3vO1Q6vQ3|Q2[O1Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[g01UaSDFQ2[Q<FQ49O3SDGQ6~QDGO4Q4:O7Q4BQ4CpB2128pB2129pB212:pB012;Q2[Q13Q2[Q=zQ4Jf0O2SDHQDHO3pB112;f0Q1SQ1OQ1PQ:Yp+01TQ1Ep+029O1O2O2O1O1pB212=pB212~pB2132pB2133pB2136pB213<pB213=pB213>pB213?pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213CpB213IO4Q13Q11Q1OQ1PQC3O2QC7O3eQARf0O6pB212sQ13Q11Q1OQ1PQ@BO2Q?kQ1PQA:O2O3Q2XQ11QC7Q11Q1DQ?kf0QCFO2Q>hO2pB012[Q76Q1DQ?kQC7QATO2SDIQ>`O2Q2\Q=zQC9QAWO2SDJQ>cO2Q2dQ11Q2[Q1DQ1SQ2\Q2xQDIQDJQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QC7QC9QC;QATQAWQA[OBQ>`Q>cQ>fO<Q2_Q13Q11QASQC7O3Q13Q2[QAVQC9O3SDKQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eQASQAVQAZQC7QC9QC;O<f0O4QDKQ2_Q1DQ?kQC4Q?kQ1PQ1HQ1Ip+01\p+01LO2SDLQ51O2SDMO2SDNO2SDOQ>hO2Q2\Q=zQ1SQC4O1SDPQ=zQ4JQ2pQ1SQDLO1SDQQ52O2SDRO2SDSO2SDTQ>iO2SDUQ2dQ11Q2[Q1DQ1SQ2\Q2xQDOQDTQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QC4QDPQ1;Q2[QDPO2QDNQDSQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0Q1PQ4JQ>CQDMQDRQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QDLQDQQ1;Q2[QDQO2Q51Q52Q1;Q2[Q52O2OBOBOBQ>hQ>iQ>kO<f2O4QDUQ2_Q1NfcQ?kQ1OQ1PQAlO2SDVQ;JO2SDWO2Q2^Q1SfcO1Q=zQ1SQDVO1SDXQ;MO2SDYO2SDZQ2dQ11Q2[Q1NQ1SQ2^Q2kfcQ1SfcO1Q>tQDWQDYQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QDVQDXQ1;Q2[QDXO2SD[Q;JQ;MQ;ROBO<f5O4QDZQ2_Q1AQ2\Q2]QCUO2SD\Q2^QCUQ@yO2SD]O2Q1AQ2\Q2]QCVO2Q2^QCVQ@yO2O2SD^Q>:QD\QD]Q2\Q2]QC\O2Q2^QC\Q4IQ4JQ2[f0pB0127Q1Sp+01NO1O1O2SD_O2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q<MQ2]Q2]Q<NQCUQC\QC]O<Q2dQ2[Q2[Q2^Q2[f0pB0127Q2^Q>FQCUQC\QC]Q@yQD_Q1;Q2[QD_O2Q13Q2[Q@yQD_O3eO<O6f;O4QD^Q2_Q13Q2[Q:XQ1SfeO1Q4IQ4JQ1SQ:Yfip+01OO2SD`O1SDaO2SDbO2SDcQ1Sp+01KO1O3Q13Q2[Q:XQ1SfeO1Q4IQ4JQ<IQ2]Q<JQ1SfiO1Q1Sp+01OO1O2O2O2O2Q1Sp+01KO1O3SDdQ2dQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=4QDcQ:XQ2[f0pB0127Q1SfeO1O1SDeQ4IQ4JQ2[f0pB0127Q<QQ1SfiO1Q1Sp+01OO1O2SDfO1SDgO2SDhO2Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1SfeO1QDeQ1;Q2[QDeO2Q13Q2[Q1SfeO1QDeO3eQDbQDhQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQDaQDgQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQD`QDfQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfiQ1SfiO1Q8cp+01OQ1Sp+01OO1Q7aOBO<OBOBQ1Sp+01KO1Q2[f0pB0127Q1Sp+01KO1O1SDiQ1;Q2[QDiO2Q13Q2[Q1Sp+01KO1QDiO3eO<f;O4QDdQ2_Q1Np+01PfjO2Q2^Q1Sp+01PO1Q1SfjO1O2SDjQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01PQ1Sp+01PO1Q7kfjQ1SfjO1Q8iO<f@O4QDjQ2_Q19Q13Q11p+01QfkO3SDkO1Q19Q13Q2[Q1Sp+01QO1Q1SfkO1O3SDlO1SDmQ2cQDkQDlQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01QQ1Sp+01QO1Q7ofkQ1SfkO1QBBO<O3fBO4QDmQ2_Q1Dp+01RflO2Q2\Q1Sp+01RO1Q1SflO1O2SDnQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01RQ1Sp+01RO1Q7wflQ1SflO1QCuO<fFO4QDnQ2_Q19Q13Q11p+01ap+01`O3SDoO1Q19Q13Q2[Q1Sp+01aO1Q1Sp+01`O1O3SDpO1SDqQ2cQDoQDpQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01aQ1Sp+01aO1Q6]p+01`Q1Sp+01`O1Q6UO<O3p+01ZO4QDqQ2_Q1NfjQ:KO2Q2^Q1SfjO1Q:LO2SDrQ2dQ11Q2[Q1NQ1SQ2^Q2kfjQ1SfjO1Q8iQ:KQ:LQ1;Q2[Q:LO2O<fNO4QDrQ2_Q1DQ1HfkQ1EQ1FO1O2SDsQ1HQB=Q1Mp+01efoO2SDtO2SDuO2Q2\Q2pQ1SfkO1Q2qQ2rO1O2SDvQ2pQB?Q1SQDtO1SDwO2SDxO2SDyQ2dQ11Q2[Q1DQ1SQ2\Q2xQDsQDvQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fkQ1SfkO1QBBQ1EQ1FO1Q2qQ2rO1Q2}OBQDuQDxQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QB=QB?QBCQDtQDwQ1;Q2[QDwO2OBO<fSO4QDyQ2_Q1DQ:MflO2Q2\Q:NQ1SflO1O2SDzQ2dQ11Q2[Q1DQ1SQ2\Q2xQ:MQ:NQCvflQ1SflO1QCuO<fXO4QDzQ2_Q13Q11fmQ1HQ1Ip+01gfqO2SD{Q1Kp+01gp+01dfqO3SD|O2SD}O3Q13Q2[Q1SfmO1Q2pQ1SQD{O1SD~Q1SQD|O1SE0O2SE1O3SE2Q2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efmQ1SfmO1Q@jQD}QE1Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QD{QD~Q1;Q2[QD~O2SE3QD|QE0Q1;Q2[QE0O2OBO<f]O4QE2Q2_Q1Dfrp+01gO2Q2\Q1SfrO1Q1Sp+01gO1O2SE4Q2dQ11Q2[Q1DQ1SQ2\Q2xfrQ1SfrO1QCyp+01gQ1Sp+01gO1Q6aO<fbO4QE4Q2_Q1DQ1EQ1FO1fsO2Q2\Q2qQ2rO1Q1SfsO1O2SE5Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}fsQ1SfsO1Q1;Q2[Q1SfsO1O2O<fgO4QE5Q2_Q1Np+01VQ=pO2Q2^Q1Sp+01VO1Q=qO2SE6Q2dQ11Q2[Q1NQ1SQ2^Q2kp+01VQ1Sp+01VO1Q>YQ=pQ=qQ1;Q2[Q=qO2O<fyO4QE6Q2_Q1DQ1Hp+01WQ1EQ1FO1O2SE7Q1HQ;zQ?IO2SE8O2Q2\Q2pQ1Sp+01WO1Q2qQ2rO1O2SE9Q2pQ;|Q?KO2SE:O2SE;Q2dQ11Q2[Q1DQ1SQ2\Q2xQE7QE9Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01WQ1Sp+01WO1Q7zQ1EQ1FO1Q2qQ2rO1Q2}OBQE8QE:Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q;zQ;|QBZQ?IQ?KQ1;Q2[Q?KO2OBO<f~O4QE;Q2_Q1DQ=sp+01XO2Q2\Q=tQ1Sp+01XO1O2SE<Q2dQ11Q2[Q1DQ1SQ2\Q2xQ=sQ=tQD9p+01XQ1Sp+01XO1Q7|O<p+01DO4QE<Q2_Q13Q11p+01YQ1HQ1Ip+01mp+01]O2SE=Q98O2SE>O3Q13Q2[Q1Sp+01YO1Q2pQ1SQE=O1SE?Q9:O2SE@O3SEAQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01YQ1Sp+01YO1Q5fQE>QE@Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QE=QE?Q1;Q2[QE?O2SEBQ98Q9:Q1;Q2[Q9:O2OBO<p+01IO4QEAQ2_Q1Dp+01^p+01mO2Q2\Q1Sp+01^O1Q1Sp+01mO1O2SECQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01^Q1Sp+01^O1Q6Gp+01mQ1Sp+01mO1Q1;Q2[Q1Sp+01mO1O2O<p+01NO4QECQ2_Q1DQ1EQ1FO1p+01_O2Q2\Q2qQ2rO1Q1Sp+01_O1O2SEDQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01_Q1Sp+01_O1Q6QO<p+01SO4QEDQ3bp+01nO1Q<1Q3bp+01nO1Q<1Q3bQ1Kp+022p+020p+01bO3SEEO1Q2\Q2]Q1SQEEO1O2Q3bQ1Kp+023p+020f}O3SEFO1Q2\Q2]Q1SQEFO1O2Q3bQ1Mp+024f~O2SEGO1Q2\Q2]Q1SQEGO1O2Q3bQ1Mp+025p+01eO2SEHO1Q2\Q2]Q1SQEHO1O2Q3bQ4hO1Q2\Q2]Q4iO2Q3bQ1OQ1PQ=vO2SEIO1Q2\Q2]Q1SQEIO1O2Q3bQ1OQ1Pp+01hO2SEJO1Q2\Q2]Q1SQEJO1O2Q3bQ1Ip+029p+01DO2SEKO1Q2\Q2]Q1SQEKO1O2Q3bQ1Ip+02:p+01jO2SELO1Q2\Q2]Q1SQELO1O2Q3bQ1OQ1PQ:Yp+01FQ1Ep+01kO1O2O2SEMO1Q2\Q2]Q1SQEMO1O2Q3bp+01hO1Q<iQ3bp+01DO1Q2\Q2]Q1Sp+01DO1O2Q3bp+01nO1Q<1Q3bp+02>O1Q2\Q2]Q1Sp+02>O1O2Q3bp+01KO1Q2\Q2]Q1Sp+01KO1O2Q<TQ2]QDDO2Q<WQ1AQ2^Q2]QDDO2Q13Q2[QDEQDDO3O2Q1AQ2\QDDQ2]O2Q13Q2[QDEQ2]O3O2O2Q<IQ2]Q<JQ1Sp+01MO1Q1Sp+022O1O2O2Q2[Q?[Q?\Q?]Q?^QBlQBnQBoQBpQBqQBsQBtQBvp-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q5aQ3vg01VDSENQ6mQ2[g01W0SEOQ2[Q6mQ2[Q6pQ2[g01WYSEPQ2[Q2rg01X:SEQQ2[Q6qQ2[Q6rQ4>Q2rO1O1O2SERQ2rQERO4O3SESQ9KO3QEOQ2[g01X[Q2[Q4JO2SETQ6tO3O3Q6oO3Q6mQ2[Q6pQ2[QERQEOQ2[Q9KQ6nQ2[Q1EQ1EQByO1O1SEUO2O3O3Q6pQ2[QERQ9KO3O3O3QENQ6mQ2[QEOQ2[g01YDSEVQ2[Q6qQ2[Q2qQ2rO1O2SEWO2SEXQ6mQ2[QEOQ2[QETQ<nO3SEYQ6pQ2[QEPQ2[Q<uQEQQ2[Q6qQ2[Q4JO2SEZQ2rQEQQ2[QEZQ2rQ6qQ2[Q2]O2SE[O4O4O3Q9JO3O3O3Q6mQ2[Q6pQ2[QERQEOQ2[Q9JQ6nQ2[Q1EQEUO1SE\O2O3O3QEOQ2[QETQEOQ2[Q9JQ6oO3O3O3O3QENQ6mQ2[QEOQ2[QEXQ6mQ2[Q6pQ2[QESQ<nO3QEOQ2[QETQ6oO3O3O3QEYO3Q6lQ6mQ2[QEOQ2[QEVQ2[QEPQ2[Q2rQEQQ2[QEWQ2rQE[O4O3O2Q@|O3Q6mQ2[QEOQ2[QEXQ6nQ2[Q1EQ1EQE\O1O1SE]O2SE^O3Q6mQ2[QEOQ2[Q6nQ2[Q1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQ1EQE]O1O1O1O1O1O1SE_O1O1O1O1O1O2Q@|O3Q6mQ2[QEOQ2[Q6nQ2[QE_O2QE^O3Q6mQ2[QEOQ2[QE^Q9KO3Q6mQ2[QEOQ2[Q@|QE^O3Q6mQ2[Q6pQ2[QERQEOQ2[Q@|Q9JO3O3Q6mQ2[QEOQ2[Q<nQBxO3Q6mQ2[Q6oQ6mQ2[Q8;Q6mQ2[Q6tQ<nO3O3O3O3O3O3O3O3O3O3O3Q6uO2O2O2O2Q3uQ3vO1O3Q10Q3vO1Q3wQ2[Q3wQ2[Q3wQ2[Q3xQ2[f7O2SE`f4Q3wQ2[Q3xQ2[f<O2f:Q3zQ2[O1O4O4f2Q3zQ2[O1O4f1Q3wQ2[Q3wQ2[Q3wQ2[Q3xQ2[f;O2f8Q3zQ2[O1O4f5Q3wQ2[Q3xQ2[f=O2f=Q3zQ2[O1O4O4f3Q3wQ2[Q3xQ2[f9O2f6Q3zQ2[O1O4O4O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q3}Q3~Q2[O1Q40Q41Q41Q42Q<GQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q48Q2[Q6wQ6xO1O2SEaO4Q4:O7Q4<Q41O1Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q6|O4Q4:O7O8O8Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q4=Q<tQ2[Q48Q2[Q4>Q9SO1O2SEbQEaO3SEcO4Q4:O7Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q@~Q6~QEcO4Q4:O7O7SEdQ4AQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QEcQ47Q46O4Q4:O7SEeQ71Q3~Q2[O1Q40Q41Q41Q42f?O6O7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q4?O4Q4:O7SEfQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q?iO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q9PO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q48Q2[Q6wQ6{O1O2SEgO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q48Q2[Q6wQ?hO1O2SEhO4Q4:O7SEiQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q46Q47Q48Q2[Q4>Q9QO1O2SEjO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47QEaO4Q4:O7SEkQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q4?Q6~Q70Q2[Q?iQEjO3O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q70Q2[Q4?Q6zO3SElQ47Q70Q2[Q?iQEgO3SEmO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6zQ47QEbO4Q4:O7SEnQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6yQ6~Q70Q2[Q9PQEhO3O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q:PQ3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QEaQ6~QEbO4Q4:O7O6SEoQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QEaQ4=QEbO4Q4:O7SEpQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q6yQ4=QDFQ2[Q<vQElO3O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QDFQ2[Q49QDFQ2[Q<FQEmO3O3Q47Q9PO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q<vQ6~QDGO4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q4AQ3~Q2[O1Q40Q41Q41Q42QEfQ43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q4?Q4=Q6|O4Q4:O7O7Q4<Q41O1Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QDFQ2[QDGQElO3Q47Q9PO4Q4:O7O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012wpB012xi3J4__x7pB013Ji3K4__x8pB013Ki3L4__x9pB013Li3M5__x10pB013Mi3N5__x11pB013Ni3O5__x12pB013Oi3P5__x13pB013PpB012lp-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q5<Q2\Q2]f9O2SEqQ2^Q2]f5O2pB1000pB1000Q<WQ1AQ2^Q2]Q<Jf:f9O2SErO2Q13Q2[f=QErO3O2Q1AQ2\QErQ2]O2f>O2O2Q={QEqQ2\Q2]f6O2Q2\Q2]f<O2Q2\Q2]f@O2Q2\Q2]fBO2Q2\Q2qQ2rO1f@O2Q13Q2[f:Q2pf?fDO2O3Q2\Q2pf;Q2qQ2rO1O2Q2pf@fAO2O2Q2\Q2qQ2rO1fDO2Q13Q2[f@Q2pf>fFO2O3Q13Q2[fEfFO3Q1VpB1000Q2^fFfGO2Q2^fCQ=zfDQ2pf@Q2qQ2rO1O2O2O2Q2\Q=zf@Q=zQ4JQ2pfFfGO2O2O2fBO2Q13Q2[fFQ=zQ4JfAO2O3Q1AQ2\Q2]fCO2Q2^fCfEO2O2Q2\Q=zQ=zQ4JfCO2Q2pfDQ2qQ2rO1O2O2fEO2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112wpB112xpB113JpB113KpB113LpB113MpB113NpB113OpB113PpB112lf0Q<}f7Q1SQ1Kp+02Jp+02Hp+02:O3O1Q1SQ1Kp+02Jp+02Gp+01UO3O1Q1Sp+01UO1Q1Sp+02:O1Q1SQ1Mp+02Jp+02:O2O1Q1SQ1Ip+02Jp+02:O2O1Q1SQ1OQ1PQ:Yp+01Up+02:O2O2O1Q1Sp+01QO1QBuQ1SQ1Ip+02Jp+01UO2O1Q1Sp+026O1Q1SQ1OQ1PQ:Yp+01UQ1Ep+02:O1O2O2O1f2f8f=f?f@fDfFfGfJfLfNfPfRfXfYf\f]f^fpOQpB212=pB212~pB2132pB2133pB2136pB213<pB213=pB213>pB213?pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213CpB213Ii3Q5Hpow0pB213QO4QASf0O6Q1DQAUQ>`O2Q2_Q1DQCGQ>hO2Q2\QCIQ>iO2SEsQ2dQ11Q2[Q1DQ1SQ2\Q2xQCGQCIQCKQ>hQ>iQ>kO<f0O4QEsQ2_Q13Q11QDVQ?kQ1PQ1OQ1PQ:YfgQ1Ep+01MO1O2O2SEtO2SEuO3Q13Q2[QDXQ=zQ4JQ1SQEtO1SEvO2SEwO3SExQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2eQDVQDXQD[QEuQEwQ2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0Q1PQ4JQ>CQEtQEvQ1;Q2[QEvO2OBO<f2O4QExQ2_Q1DQ?kQ1OQ1PQ:YfhQ1Ep+01NO1O2O2SEyQ?kQ1PQ=]O2SEzO2SE{Q1Ip+01^fhO2SE|O2Q2\Q=zQ1SQEyO1SE}Q=zQ4JQ=`O2SE~O2SF0Q1SQE|O1SF1O2SF2Q2dQ11Q2[Q1DQ1SQ2\Q2xQE{QF0Q2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QEyQE}Q1;Q2[QE}O2QEzQE~Q2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0Q1PQ4JQ>CQ=]Q=`Q=bOBOBQE|QF1Q1;Q2[QF1O2O<f4O4QF2Q2_Q1NfeQ?kQ1OQ1PQD`O2SF3Q1Hp+01KQ1EQ1FO1O2SF4O2SF5O2Q2^Q1SfeO1Q=zQ1SQF3O1SF6Q2pQ1Sp+01KO1Q2qQ2rO1O2SF7O2SF8O2SF9Q2dQ11Q2[Q1NQ1SQ2^Q2kfeQ1SfeO1Q7KQF5QF8Q2yQ11Q11Q11Q2[Q2[Q2[Q?~Q1SQ1SQ1SQ=zQ@0QF3QF6Q1;Q2[QF6O2QF4QF7Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01KQ1Sp+01KO1Q7<Q1EQ1FO1Q2qQ2rO1Q2}OBOBO<f7O4QF9Q2_Q1AQ2\Q2]Q:XQ1SffO1Q4IQ4JQ1SQ:Yfjp+01PO2SF:O1SF;O2SF<O2SF=O2SF>Q2^QF=Q4IQ4JQ1Sp+01PO1O2SF?O2SF@O2Q1AQ2\Q2]Q:XQ1SffO1Q4IQ4JQ<IQ2]Q<JQ1SfjO1Q1Sp+01PO1O2O2O2O2SFAO2Q2^QFAQF?O2O2SFBQ>:QF>QF@Q2\Q2]Q:XQ2[f0pB0127Q1SffO1O1SFCQ4IQ4JQ2[f0pB0127Q<QQ1SfjO1Q1Sp+01PO1O2SFDO1SFEO2SFFO2SFGO2Q2^QFGQ4IQ4JQ2[f0pB0127Q1Sp+01PO1O1O2SFHO2Q2dQ2[Q2[Q2\Q2[f0pB0127Q2\Q<MQ2]Q2]Q<NQF=QFGQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1SffO1QFCQ1;Q2[QFCO2Q13Q2[Q1SffO1QFCO3eQF<QFFQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQF;QFEQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQF:QFDQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfjQ1SfjO1Q8ip+01PQ1Sp+01PO1Q7kOBO<OBOBSFIO<Q2dQ2[Q2[Q2^Q2[f0pB0127Q2^Q>FQF=QFGQFIQF?QFHQ1;Q2[QFHO2Q13Q2[QF?QFHO3eO<O6f=O4QFBQ2_Q13Q2[Q:XQ1SfgO1Q4IQ4JQ1SQ:Yfkp+01QO2SFJO1SFKO2SFLO2SFMQ1Sp+01MO1O3Q13Q2[Q:XQ1SfgO1Q4IQ4JQ<IQ2]Q<JQ1SfkO1Q1Sp+01QO1O2O2O2O2Q1Sp+01MO1O3SFNQ2dQ2[Q2[Q13Q2[O1Q2[f0pB0127Q13Q2[O1Q=4QFMQ:XQ2[f0pB0127Q1SfgO1O1SFOQ4IQ4JQ2[f0pB0127Q<QQ1SfkO1Q1Sp+01QO1O2SFPO1SFQO2SFRO2Q2yQ2[Q2[Q2[Q2[Q2[Q2[Q:XQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q:XQ>AQ1SfgO1QFOQ1;Q2[QFOO2Q13Q2[Q1SfgO1QFOO3eQFLQFRQ2yQ2[Q2[Q2[Q2[Q2[Q2[Q4IQ2[f0pB0127Q2[f0pB0127Q2[f0pB0127Q4IQ>BQ4JQ4JQ>CQFKQFQQ5jQ11Q2[Q2[Q2[Q1SQ1SQ2[f0pB0127Q2[f0pB0127Q<OQFJQFPQ2yQ11Q11Q11Q2[Q2[Q2[Q<PQ1SQ1SQ1SQ<QQ<RfkQ1SfkO1QBBp+01QQ1Sp+01QO1Q7oOBO<OBOBQ1Sp+01MO1QCPQ1;Q2[QCPO2Q13Q2[Q1Sp+01MO1QCPO3eO<f=O4QFNQ2_Q1Np+01RflO2Q2^Q1Sp+01RO1Q1SflO1O2SFSQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01RQ1Sp+01RO1Q7wflQ1SflO1QCuO<fBO4QFSQ2_Q19Q13Q11p+01SfmO3SFTO1Q19Q13Q2[Q1Sp+01SO1Q1SfmO1O3SFUO1SFVQ2cQFTQFUQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01SQ1Sp+01SO1Q3_fmQ1SfmO1Q@jO<O3fDO4QFVQ2_Q1Dp+01TfnO2Q2\Q1Sp+01TO1Q1SfnO1O2SFWQ2dQ11Q2[Q1DQ1SQ2\Q2xp+01TQ1Sp+01TO1Q4|fnQ1SfnO1Q@mO<fHO4QFWQ2_Q19Q13Q11p+01cp+01bO3SFXO1Q19Q13Q2[Q1Sp+01cO1Q1Sp+01bO1O3SFYO1SFZQ2cQFXQFYQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01cQ1Sp+01cO1Q?<p+01bQ1Sp+01bO1Q@kO<O3p+01\O4QFZQ2_Q1NflQ1OQ1PfpO2SF[O2Q2^Q1SflO1Q1SQF[O1SF\O2SF]Q2dQ11Q2[Q1NQ1SQ2^Q2kflQ1SflO1QCuQF[QF\Q1;Q2[QF\O2O<fPO4QF]Q2_Q1DQ1HfmQ1EQ1FO1O2SF^Q1HQD{Q=mO2SF_O2Q2\Q2pQ1SfmO1Q2qQ2rO1O2SF`Q2pQD~Q=nO2SFaO2SFbQ2dQ11Q2[Q1DQ1SQ2\Q2xQF^QF`Q2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{fmQ1SfmO1Q@jQ1EQ1FO1Q2qQ2rO1Q2}OBQF_QFaQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QD{QD~QE3Q=mQ=nQ1;Q2[Q=nO2OBO<fUO4QFbQ2_Q1DQ1Ip+01hfrO2SFcfnO2Q2\Q1SQFcO1SFdQ1SfnO1O2SFeQ2dQ11Q2[Q1DQ1SQ2\Q2xQFcQFdQ1;Q2[QFdO2fnQ1SfnO1Q@mO<fZO4QFeQ2_Q13Q11foQ1HQ1Ip+01ifsO2SFfQ?BO2SFgO3Q13Q2[Q1SfoO1Q2pQ1SQFfO1SFhQ?DO2SFiO3SFjQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2efoQ1SfoO1Q1;Q2[Q1SfoO1O2QFgQFiQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QFfQFhQ1;Q2[QFhO2Q?BQ?DQ1;Q2[Q?DO2OBO<f_O4QFjQ2_Q1Dftp+01iO2Q2\Q1SftO1Q1Sp+01iO1O2SFkQ2dQ11Q2[Q1DQ1SQ2\Q2xftQ1SftO1Q61p+01iQ1Sp+01iO1Q5qO<fdO4QFkQ2_Q1DQ1EQ1FO1fuO2Q2\Q2qQ2rO1Q1SfuO1O2SFlQ2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}fuQ1SfuO1Q67O<fiO4QFlQ2_Q1Np+01XQ1OQ1Pp+01\O2SFmO2Q2^Q1Sp+01XO1Q1SQFmO1SFnO2SFoQ2dQ11Q2[Q1NQ1SQ2^Q2kp+01XQ1Sp+01XO1Q7|QFmQFnQ1;Q2[QFnO2O<f{O4QFoQ2_Q1DQ1Hp+01YQ1EQ1FO1O2SFpQ1HQE=Q82O2SFqO2Q2\Q2pQ1Sp+01YO1Q2qQ2rO1O2SFrQ2pQE?Q83O2SFsO2SFtQ2dQ11Q2[Q1DQ1SQ2\Q2xQFpQFrQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{p+01YQ1Sp+01YO1Q5fQ1EQ1FO1Q2qQ2rO1Q2}OBQFqQFsQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{QE=QE?QEBQ82Q83Q1;Q2[Q83O2OBO<p+01AO4QFtQ2_Q1DQ5yp+01ZO2Q2\Q5|Q1Sp+01ZO1O2SFuQ2dQ11Q2[Q1DQ1SQ2\Q2xQ5yQ5|Q62p+01ZQ1Sp+01ZO1Q5mO<p+01FO4QFuQ2_Q13Q11p+01[Q1HQ63Q1Kp+01op+01mp+01_O3SFvO2SFwO3Q13Q2[Q1Sp+01[O1Q2pQ64Q1SQFvO1SFxO2SFyO3SFzQ2dQ11Q2[Q13Q11O1Q1SQ13Q2[O1Q2ep+01[Q1Sp+01[O1Q8KQFwQFyQ2yQ11Q11Q11Q2[Q2[Q2[Q2zQ1SQ1SQ1SQ2pQ2{Q63Q64Q66QFvQFxQ1;Q2[QFxO2OBO<p+01KO4QFzQ2_Q1Dp+01`p+01oO2Q2\Q1Sp+01`O1Q1Sp+01oO1O2SF{Q2dQ11Q2[Q1DQ1SQ2\Q2xp+01`Q1Sp+01`O1Q6Up+01oQ1Sp+01oO1Q1;Q2[Q1Sp+01oO1O2O<p+01PO4QF{Q2_Q1DQ1EQ1FO1p+01aO2Q2\Q2qQ2rO1Q1Sp+01aO1O2SF|Q2dQ11Q2[Q1DQ1SQ2\Q2xQ1EQ1FO1Q2qQ2rO1Q2}p+01aQ1Sp+01aO1Q6]O<p+01UO4QF|Q3bp+020O1Q2\Q2]Q1Sp+020O1O2SF}Q3bp+020O1QF}Q3bQ1Kp+024p+022p+01dO3SF~O1Q2\Q2]Q1SQF~O1O2Q3bQ1Kp+025p+022p+01@O3SG0O1Q2\Q2]Q1SQG0O1O2Q3bQ1Mp+026p+01AO2SG1O1Q2\Q2]Q1SQG1O1O2Q3bQ1Mp+027p+01gO2SG2O1Q2\Q2]Q1SQG2O1O2Q3bQ1OQ1Pp+01CO2SG3O1Q2\Q2]Q1SQG3O1O2Q3bQ1OQ1PQ:Yp+01Dp+01iO2O2SG4O1Q2\Q2]Q1SQG4O1O2Q3bQ1OQ1Pp+01jO2SG5O1Q2\Q2]Q1SQG5O1O2Q3bQ1Ip+02;p+01FO2SG6O1Q2\Q2]Q1SQG6O1O2Q3bQ1Ip+02<p+01lO2SG7O1Q2\Q2]Q1SQG7O1O2Q3bQ1OQ1PQ:Yp+01HQ1Ep+01mO1O2O2SG8O1Q2\Q2]Q1SQG8O1O2Q3bp+01jO1Q:OQ3bp+01FO1Q2\Q2]Q1Sp+01FO1O2Q3bp+020O1QF}Q3bp+02@O1Q2\Q2]Q1Sp+02@O1O2Q3bp+01MO1Q58Q<TQ2]Q<JQ1Sp+01NO1Q1Sp+023O1O2SG9O2Q<WQ1AQ2^Q2]QG9O2Q13Q2[Q<IQ2]QG9O2SG:QG9O3O2Q1AQ2\QG9Q2]O2Q13Q2[QG:Q2]O3O2O2Q<IQ2]Q<JQ1Sp+01OO1Q1Sp+024O1O2O2Q2[Q?[Q?\Q?]Q?^Q5;Q4JQ1Sp+01RO1O2Q5<Q59Q2^Q2]Q4IQ4JQ1Sp+01TO1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+01UO1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+01UO1O2O2pB1000pB112XQ5;Q4JQ1Sp+029O1O2Q5<Q2\Q2]Q1Sp+02:O1O2Q2^Q2]Q4IQ4JQ1Sp+02;O1O2O2pB1000pB1000Q5=Q5>Q5?Q4JQ1Sp+02<O1f1O3pB0000pB012XQ5=Q5>Q2\Q2]Q4IQ4JQ1Sp+02<O1O2O2pB1000pB112Xp-0p-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q5aQ3vQ6lQ6mQ2[QBxQ6mQ2[Q9LQ9MO3O3Q6uO2Q3uQ3vO1O3Q10Q3vO1Q3wQ2[Q3wQ2[Q3wQ2[Q3zQ2[O1f8Q9NO4f8Q9OO4f1Q3wQ2[Q3wQ2[Q3wQ2[QE`f8Q3zQ2[O1O4f3Q3wQ2[Q3xQ2[f8O2f8Q3zQ2[O1O4O4f2Q3wQ2[Q3xQ2[f5O2f8Q3zQ2[O1O4O4O4Q3|Q2[O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q<sQ3~Q2[O1Q40Q41Q41Q42QEdQ4AQ3~Q2[O1Q40Q41Q41Q42QEeQ71Q3~Q2[O1Q40Q41Q41Q42f:O6O7O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42QEiQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42QEkQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42QEnQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q9PQ6~Q70Q2[Q9TQEhO3O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42QEoQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42QEpQ4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[Q9PQ4=QDFQ2[Q6yQA0O3SG;O4Q4:O7Q4<Q41O1Q3}Q3~Q2[O1Q40Q41Q41Q42Q43Q3~Q2[O1Q40Q41Q41Q42Q44Q2[QG;Q47Q9TO4Q4:O7Q4<Q41O1Q71Q3~Q2[O1Q40Q41Q41Q42f;O6O8O8O8O8O8O8O8O8O8Q4BQ4CpB2128pB2129pB212:pB012;pB012<pB012tpB012vpB012wpB012xpB013JpB013KpB012lpB0139p-0p-0Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q2[Q<WQ1AQ2^Q2]Q<Jf5f4O2SG<O2Q13Q2[f7QG<O3O2Q1AQ2\QG<Q2]O2f8O2O2Q2\Q2]f7O2Q9VQ2\Q2qQ2rO1f8O2Q13Q2[f5Q2pf7f:O2O3Q13Q2[f9f:O3Q1VpB1000Q2^f:f;O2Q2^f8Q=zf9Q2pf7Q2qQ2rO1O2O2O2Q2\Q=zf:Q2pf8Q2qQ2rO1O2O2f;O2fBpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112;pB112<pB112tpB112vpB112wpB112xpB113JpB113KpB112lpB1139f0Q1VQ<}f7Q1SQ1Kp+02Lp+02Ip+01WO3O1Q1Sp+01WO1Q1Sp+02<O1Q1SQ1Ip+02Lp+01WO2O1Q1SQ1OQ1PQ:Yp+01Wp+02<O2O2O1Q1Sp+01SO1Q1Sp+028O1f8fFfJfPfRfXfYf\f_OCpB212=pB212~pB2132pB2133pB2136pB213<pB213=pB213>pB213?pB213HpB213BpB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212MpB212NpB212SpB212TpB212UpB212VpB212WpB212opB2130pB2134pB213:pB213;pB213CpB213IpB213Qi3R7Hchain0pB213Ri3S6HchainpB213Si3T4HpowpB213Ti3U5HmonopB213UpB213Ui3V3HubpB213VpB212spB213VpB213Vi3W4HfirpB213Wi3X2HdpB213XpB213WpB213Wi3Y3HltpB213Yi3Z5HneqlpB013Zf0O1i3[1si3\1en200113[00021113\1112[pB213[pB212]pB212^i3]3HZ1pB213]pB0120p+01Cf1f0O7pB0120p+01CfUfzO7i3^3Hc2pB013^pB012_f1f0O2n2001000000121000000pB012spB012`f1f0O2n2001000000121000000pB012spB012af1f0O2n2001000000121000000pB012spB012bf1f0O2n2001000000121000000pB012spB012cf1f0O2n2011000000121000000pB012spB012df1f0O2n2011000000121000000pB012spB012ef1f0O2n2011000000121000000pB012si3_2v2pB013_f1f0O2n2011000000121127000pB012spB012ff1f0O2n2011000000121127000i3`2H2pB213`i3a3Hc1pB013ai3b4Hv1bpB013bf1f0O2n2001000000121000000pB012si3c5Hv1hipB013cf1f0O2n2001000000121000000pB012si3d5Hv1lopB013df1f0O2n2001000000121000000pB012si3e4Hv1epB013ef1f0O2n2001000000121000000pB012si3f3Hm1pB013ff1f0O2n2011000000121000000pB012si3g3Ha1pB013gf1f0O2n2011000000121000000pB012si3h3Hn1pB013hf1f0O2n2011000000121000000pB012si3i2v1pB013if1f0O2n2011000000121127000pB012si3j2l1pB013jf1f0O2n2011000000121127000i3k2H1pB213kO2pB0120Q13Q12Q1=Q1<O3Q1;Q12Q1<O2pB0120n0112q00020100f0O1pB2120pB212qi3l3HnepB013lpB013`pB013ki3m2HVpB013mpB0124pB0123i3n2s2pB013ni3o2s1pB013oi3p7maxBitspB013pi3q7lengthspB013qo").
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
