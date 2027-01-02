(** * Spec.PngModel.Huff — the declarative canonical-Huffman / LZ77 layer.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.Base], [Spec.PngModel.Bits] and Stdlib.

    L0a-ii, the sibling of [Bits.v].  This is the SPECIFICATION side of the
    Huffman layer: what a canonical DEFLATE code IS, per RFC 1951 §3.2.2,
    and what it means to decode with one.  The OPERATIONAL side — the
    [inftrees.c] table builder, [inflate.c]'s state machine, the [ZBitsIn]
    bit reader — is a different lane's work in different files.  Nothing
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
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Bits.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Huff () := KReplay.lz_vm "##t?I47Corelib4Init9Datatypes4list00!sF<3na!sE?4bool00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Huff<ValidLengths!tO25Logic2eq!ti>6option!tky8code_forK!tMC1C!u173not!tfw9is_prefixK!vP;1K!x;A2!sFB!uG99False_ind!uMw>!w5'_value!x|:x!x|4!w3&and00C46Stdlib5Lists4List9nth_error!s_3Peano2le00K!|%@2!sEA!vK33Nat3ad!vCx2nc!s}w;!wB$offse!zqx8bl_countC!wI9tC5!x#'Arith8!s>$Na!vj%pow!|Vx!uk$bits!tL+6Z!tM$6BinInt1Z6of_nat!z085!{t$00!|988eq_ind_!z2-7Numbers7BinNums1Z00!tG<2leK!s`?1!s`>t!{l+9micromega;ZifyClasses7rew_iff!sMB9not_morph!sOB5mkrel!u}87iff_sym!t|34Znat5Nat2Z7inj!t\$!sI=6inj_!y:-!ui33add!vL@2!sD=8positive03!tPDe!v#B6mkapp2!{2@add!v'C!sIA9is_nonneg!#7j<list01I!t|5:ZM!u/,!t$$!|Z$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#@q<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#>0=!ur$1!#@sC2!tZI5!|zG2!vhF5!x;<8B!sJ&!sH6!{H-CZ!sT$Checker_sound!sXA=!sX0C!zx<4find!#4=<!#:Ny;two_pow_na!#5b<>pow_po!#3&&!#:X74True!#9s=:!t3$!sf$!u>w@!#F>'_lengthC!z9<!sF8!u;%6!#<P$!tox!#>W'!to'!#7x=6eq_dec!w/26Specif7sum!#MT%!uZ;3app!u;wB!w+,true!#>//!#GD,:!uX%_app!#9FA2!#>EDapp!#:X=8inj_succK!};@!#:7/!#3{D5Psatz06!sOK!sxL4!#6S=3Pol!#61-!#?Z53!u\N1!#62F!#8ZI!#9LE3!#6|E3!#Ma7app_nil_r!}I<sym!{4w=!}I,inj!zHB;!#F_%_rev!t[w?!#MD,_inj!vmF7!#6G~ix_firstn!w\,!w{%7ListDef6!sE&!#:P;div!#Q{6sub!#6^~ts!u-&!#Wn73and!#LV=7div_po!#Nz<3max!sC=sub!#Nw8!yN%fl!#I<?sub!#5?=;!#5?$b_!tP?8max_sp!#903!#X7%or!#GCG6!~LE4!tQ<Bdiv_lt_upper_b!#AV9!|h/3!}398ZifyInst7Inj_Z_Z!w[>ul!sC<9pow_add_r!sI<?mul_succ_div_g!#RIB9and!#Qz&!{E5mul!~}x!#C-&mul!#C2/!y`7!v-6!#Ov2mu!#Sc,7!uP'MorphismsNReflexive_partial_app!ul%ism!sa?:respectf!t00Program6Basics4flip!sD=imp!tl@Mtrans_co_eq_inv_impl!tk>?Relation!s6&CPreOrder_Tran!#;Q$!vo?;le_preorder!tf?Fr!vT,roper_proxy!sY?I!sY,!sc0!s\7!u=3B!u=+!wt+!t9?@!tl3!sS?J!sS,eq_dom!tm,!tgE<eq!taI?eq!vHB!t%38symmetry!tTIS!sT%i!#cgxnc_mon!}N$!t-w7nc!#FY:!#7515!#DFM3!#F&J5!#F&B2!sGC!t9L7!sOK3".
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
    FROZEN statements for, since the only reductions this layer performs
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
  ltac2:(KReplay.run1z (kr_t_Huff ()) [] "#3,wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3g0000S10g000PS11O1Q1!s%+!s<$oS12O1Q10Q12O1g001Of5f4O2g0030S13g003JS14!sI'O1S15g003lS16f6!sS$3g005IS17!sK'f2O2S18O3Q13Q15Q16f7f6f4O3Q18!sU%kS19!sD$1f6f5O3!tK$6DS1:!tN%Q12g007bS1;Q12f0O2!sT$2Q1:!sW$2f0O!s6%!s<'8f7!s<'3Q12f1g008<S1<O3i202HppB1120f1!sY,7f6O2S1=g008\S1>!ti$9<!sG'>Q1<!s9%[S1?f<f;f:f8!tM$6g00;>S1@!vl'!s/&g00;XS1A!si$4Q11!uN$<3S1BQ11f>f<O3Q17Q11f1O2S1CO3Q1Ag00<QS1Dg00<kS1Eg00=JS1FO!sL&GQ1AQ1Df1f=O2Q!t+&1f0g00=iS1Hg00>@S1If>!sV%Jg00?WS1Kf>f<f1O3O2!t6$Q1DQ1J!vk%!s3%Hf0Q1EQ1FO!s_$LQ1HQ!se$A7S1M!sv%O2!sV$g00BTS1N!tE$BlS1O!s`$!sc&1S1P!sS%S1Q!tn$!xy&:g00CLS1Rg00DjS1Sf0!uM'T!tg$!s$-i211vpB0121O2i223len!s5$!tP$!w23Q!w,0Q!w$%?f=O3Q!vv&Q!vX->!vX0!u^$If?!tW%UQ1Kf?f=!vI3U!vI/!v:%UQ1M!s]%!v5&Q!ue1;Q!uM5!uH'!uA%g00EJS1Vf0!uCDAf?!uC9@!uC7A!uC%WQ1KfA!tr$!uC0W!uC5WQ1M!s]%!uC9=!uC>!u0ABf@!{O+!y&$X!tW,!yH%!s=%Y!uI&2fA!uI7B!sL%ZQ1KfBf@f2!uI1Z!uI5ZQ1M!s]%!uI+Nf0Q1OQ1P!s<%S1[!uZ/>Q1RQ!zT&!sD$\!uh9Q!wx+!ue6DfB!ue+4O2S1]!ue4!s=$^!ue&4fC!ue7D!sL%_Q1KfDfBf4!ue1_!ue5_Q1M!s]%!ue6!s<$S1`!ue/@!ue-!t;$a!ue3!uW8EfC!uW+5O2S1b!uW4!s=$c!uW&5fD!uW/1!uW&E!sL%dQ1KfEfCf5!uW1df1!uW,Hf1!#4I-e!si$dQ1M!sl%!uf-1!uf&!s<$S1f!uf/A!uf&1!tp'g!uf1!xE&!uf3GfE!uf+7O2S1h!uf48O2S1i!uf&8fG!uf/4!uf&H!sL%jQ1KfHfFf8!uf1j!#;0$!uf'4!uf/k!si$jQ1M!sl%!uf-4!uf&!s<$S1l!uf/D!uf&4!tp'm!uf3!u;09O2S1n!u;&9fH!u;/5!u;&I!sL%oQ1KfIfGf9!u;1of5!u;/5!u;/p!si$oQ1M!sl%!u;-5!u;&!s<$S1q!u;/E!u;&5!tp'r!u;/!wy&!u;,;O2S1s!u;&<fK!u;/8!u;&Lf<O2S1tQ1KfLfJf<!u;1tf8!u;/8!u;/u!si$tQ1M!sl%!u;-8!u;&!s<$S1v!u;/H!u;&8O1!tJ%w!u;1!t|$=fL!t|/9!t|&Mf=O2S1xQ1KfMfKf=!t|1xf9!t|/9!t|/y!si$xQ1M!sl%!t|-9!t|&!s<$S1z!t|/I!t|&9O1!tJ%{!t|,!w7'f?fN!t|/<!t|&Pf@O2S1|Q1KfPfNf@!t|1|f<!t|/<!t|/}!si$|Q1M!sl%!t|-<!t|&!s<$S1~!t|/L!t|&<O1!tJ$20!t|/!tn'=!tn&QfAO2S21Q1KfQfOfA!tn02!#B4+!tn$=!tn-22Q1HQ21Q1M!sl%!tn-=!tn&!s<$S23!tn/M!tn&=O1!tJ%4!tn'!#3v+1f?!tn&S!#8\$KfSfQfC!v[1IfTfDO2S25!#>3'!tt$@!tt/6!tt$5Q1M!sT%!tt-@!tt&!s<$S27!tt/P!tt&@O1!t2%8!tt,!tL'UfEO2S29!#=6'!tL$A!tL/:!tL$9Q1M!sT%!tL-A!tL&!s<$S2;!tL/Q!tL&AO1!t2%!}I%!~=-IfWfGO2!#;r'!tI$D!tI/!xP'X!#4h$M!s/%!tO-D!tO&!s<$S2>!tO/T!tO&DO1fHO2S2?!tO'!t:'E!t:/@!t:&YfI!t:%!s/$!t:-E!t:&!s<$S2A!t:/U!t:&EO1fIO2S2BO3!ua/HfG!t:/C!t:&[!#4{$M!s/%!t:-H!t:&L!t:%D!t:/X!t:&HO1fLO2S2E!t:%!s_$I!s_&M!s_%F!s_/Y!s_&IO1fMO2S2GO3!tq&NfK!s_&O!s_%H!s_/\!s_&LO1fPO2S2IO3Q1?faf`f^f\f[fYO6!#I7Icf`O!#Fr7bO!~9-!#Ah&cf!vN$JQ1Kfcf`!#Fr12J!#Ah32JQ1M!s]%!vm+!#Fr/^!#I7CO!#KRJdfa!uA9c!uA7d!uA%KQ1Kfdfa!uA3K!uA5KQ1M!s]%!uA9_!uADQ!#KMGffc!u>9e!u>7f!u>%LQ1Kff!w0$!u>0L!u>5LQ1M!s]%!u>9a!#KM[gfdO3Q!#KC'!#K4+f!u07gf!{A$MQ1Kfgfd!#K412M!u05MQ1M!s]%!u0+!#J{/bQ!#JmWiffO3Q!#Jc'!#JT+h!u,7if4O2S2NQ1Kfiff!#JT12N!u,5NQ1M!s]%!u,+!#JC/dQ!#J5IjfgO3Q!#J''!#It+i!tw/!#It&jf5O2S2OQ1Kfjfg!#It12O!#It-e!tw$OQ1M!s]%!tQ+!#IT/eQ!#IFIlfiO3Q!#I<'!#I,+l!tw/!#I,&mf8O2S2PQ1Kfmfj!#I,12P!#I,-k!tw$PQ1M!s]%!tw+!#He/hQ!#HW7!#HH+m!tV/!#HH&nf9O2S2QQ1Kfnfk!#HH12Q!#HH-p!tV$QQ1M!s]%!t2+!#H$/iQ!#Gr7!#Gc+p!tV/!#Gc&qf<O2S2RQ1Kfqfn!#Gc12R!#Gc-u!tV$RQ1M!s]%!tV+!#GC/lQ!#G59q!tN/!#G5&rf=O2S2SQ1Kfrfo!#G512S!#G5-y!tN$SQ1M!s]%!t++!#Fm/mQ!#F_9s!tN/!#F_&u!#E;$TQ1Kfufr!#F_12T!#F_-}!tN$TQ1M!s]%!tN+!#F?/pQ!#F1@v!#De$UQ1Kfvfs!#F12U!#F1,!#Ez%UQ1M!s]%!sx'!#Ei0qQ!#E[@x!#E[&xfu!#E[4y!#DO$V!#E[,!#EL%VQ1M!sE%!tF+!#E;/tQ!#E,6z!#Cy$W!#E,,!#Dv%WQ1M!sE%!sv+!#De/uQ!#DW6|!#DW1!#DH'}!#DH&}!#DH-!#D70xQ!#D%1!#Cr'~!#Cr&~!#Cr-!#Ca0yQ!#CS1!#CD&p+01A!#CG%!s2+!sj+!#C9/|Q!#C'+!#Br0}Q!#Bd+!#BS/!sx$Q2IO3g00EgS2X!s@'!#Bk%rO1fvO2S2Y!s?,!#io&0p+01!vL$>!t'$!#j9$i233cw1pB01!yR&2Q1:Q2Yp+01B!sT'!t74NO1fRO2S2Z!t74!sH&tO1fxO!#l4%!t@143cw!#;Y$4!s\3sO1fwO2Q2Z!tI,g00FES2[Q1S!#Ef%xO2S2\O1S2]Q2[!#hv$FcS2^g00G?S2_Q1SfuO1O2g00G]S2`!s7&f0O2O2i251z!tN$5g00H9S2aQ!#nX&p+01Gp+01FO3S2bO1!s@&!tM$!sC$O1!s0&FO1O3S2cO1S2dg00H`S2eQ2bQ2cg00IIS2fQ11!s`$3!#:6%S!sq%O!#qG%g00In!t++f!sI%f0O1O!wQ%1f1f0!x[$JK!s1$2O3i261y!u3$6i271x!s1$7S2g!tk$!ts/;!u'0O2S2h!u,$!u5,!sJ0!#KM%iO<O3p+01@O4Q2dQ2aQ1NfP!w@&TO2S2jO2Q!vq%P!uK%2jO1S2kO2S2lQ!ul,N!sB$`g00JnS2mfP!sY+!tE&fPO1O2Q2jQ2k!s;&2kO2O<f4O4Q2l!tK$DQ1HfQ!#M@-n!|z,KfUO2S2o!|}&!s5&pO2S2qO2Q!y$$KPS2rQ1SfQO1g00KmS2sg00LKS2t!sw%uQ!sG$Q2oO1S2v!s1$pO1S2wO2S2!z+$y!uN-D!sG$^g00M0S2zQ2nQ2ug00MRS2{!#Ep&!sQ$!s%$g00N8S2|!xm$!s%$2rg00NXS2}fQ!tg&!v2,Q!tb%~!uh'Q2sQ2t!sH+!s4&O2S30OBQ2qQ2xQ!tE7Q!t@1Q2}Q2oQ2v!sn'vO2Q2pQ2w!s7'wO2OBO<f9O4Q2y!wB'!w,$LfVO2S3!~R$Q2^Q1SQ31O1S32Q1SfR!t]%3!vA5Q2zQ31Q32!t2&32O2S34fR!s]&!ul,!sj&5O<f>O4Q33!tN$!{j$S!x],MfWO2S36Q1K!s5$p+01JfWO3S37O2S3!#yu%!sy%SO1!xF&36O1S39!s1$7O1S3:O2S3;O3S3<Q!}\?2gfS!sq'!ty+S!ty%=Q38Q3;!wBK36Q39!u}'9O2S3>Q37Q3:!s:':!wE&CO4Q3<!wE%fX!u]$!w;'fX!#4''M!tS%?!w:8fX!sS+!u''X!sV%@!sb$!sj,!~`0!sz&AO<fHO4Q3?!xr'!#eJ%Y!tV%!zN+SfY!sX%B!xh9!{#330fY!s\&!tg,!si&CO<fMO4Q3B!#3x%{!#3x$!#48$2S3D!#3{'{!wj%3DO1S3EO2S3F!#3{4Q2mf{!sT+!t;'{O1O2Q3DQ3E!w='EO2O<f_O4Q3F!#3v+|!#3v,3G!z?,Qp+01AO2S3H!#3y%!s8,IO2S3J!vB&rQ1Sf|!us,O2S3K!zM'HO1S3L!s1$IO1S3MO2S3NO2S3O!|R:GQ3K!z$Jf|!tI'!um+|!tN%P!wX6OBQ3JQ3N!{,LHQ3L!vZ'LO2Q3IQ3M!s7'M!{&&dO4Q3O!#3I/Rp!#?7$S3Qf}!#3L+QO1S3!~m$}!ts%S!ux:QQ3R!t5'RO2S3Tf}!s]&!u_,!sj&UO<fiO4Q3S!#3L+~!x3,!{S$CO2S3V!#3O%S!x8+CO3S3WO2S3X!#3R-~!#3R+VO1S3Y!s1$WO1S3ZO2S3[O3S3\!#3RB~!sq'!u#+~!u#%]Q3XQ3[!wKLVQ3Y!v''YO2S3^Q3WQ3Z!s:'Z!wN&nO4Q3\!wN%p+0!s'%S!wD'!s8$!#3X'!#5,%_!wF8!sQ$!sY/!#3=,D!s_%`!sk$!ss,!sJ0!t'&aO<fsO4Q3_!#3a0p+01E!#3d2!s;%!s^$b!#3gJ!sZ$!sb,!tR0!sr&cO<fxO4Q3bg00O;S3dp+01TO1!s{$_!sS&T!sS%eQ!sE,!s3$!yG&Xp+01Vp+01HO3S3f!sd-Q3f!#3l$!sR'Y!sR$fcO3S3g!sO0gO1S3h!sR&Mp+01ZfdO2S3i!sM0i!sv+!sJ$[p+01KO2S3j!sM0jO1S3k!sP$!tg%!uH1H!uH%l!so$!{n$]fgO2S3mO1S3n!so-!s7$oO2S3p!sS,^p+01NO2S3qO1S3r!sV-!s7$sO2S3tQ3dfe!tG-fe!u2&p+01P!t`2P!t`%u!t3$OQ1PfkO2S3v!uL0v!sg-a!sg2a!sg%w!sg+p!{E%S3x!sj0xO1S3y!sm$fn!tl/n!t'$2!#C+%O`S3zg00P@S3{O1Q10Q3{O1g00PlS3|!sK%QJS3}Q2[f2O2S3~f1g00QhS40!~D$O4S41g00RFS42!s8$g00RdS43g00SHS44!s;'T3S45g00TRS46Q46g00U2S47g00URS48Q!sQ&Q45Q!sG$Q!sB$V6S49!tX%VaS4:!u3$_O2S4;g00WDS4<g00WkS4=!sA$tO2S4>O4g00XNS4?O7S4@g00XnS4AQ46O1Q43!t:7Q!tQ9Q!tL$Q4>g00YPS4BQ!t7$g00Z7S4C!#;2&4DO4Q!t<%EQ!t7&g00Z\S4F!s}9@Q4EO7O8O8g00[@!sK,7O2S4Gg00[bf0f2Q1;!$<W$O!$=^%g00\Tf0f2!#P@%dg00]@!v6%f1O3O4S4Hi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#Ru$;i2<4__x!#Qi$<S4I!#7?&^Q2_f0O2S4JQ2`f!$2k$4KQ1A!sB&2O2Q2`f2f3O2S4LO2pB1000!s++12;!s+$<S4Mf0Q1S!{,,VO2!#5\'RO1f9fEO4i2=7__arith!tw$=i2>6cstr13!s6$>i2?!s6%2!s6$?i2@!s6%1!s6$@i2A!s6%0!s6$Ai2B5cstr9!s5$Bi2C!s5$8!s5$Ci2D!s5$7!s5$Di2E!s5$6!s5$Ei2F!s5$5!s5$Fi2G!s5$4!s5$Gi2H!s5$!tg%Hi2I!s5$!tf%Ii2J!s5$!te%Ji2K!s5$!td%Ki2L4cstr!s4$Li2M3Ha!sA%Mi2N3Hm!s3%Ni2O5Hv1e!s5%Oi2P6Hv1lo!s6%Pi2Q6Hv1hi!s6%Qi2R5Hv1b!s5%R!sw%!sp'S5Hv2!sp&Si2T6Hv2!sp'Ti2U6Hv2!sp'Ui2V5Hv2!sp&Vi2W4Hn!sc&Wg00]_S4NQ2sQ!{x'1S4OQ1Sfx!|+%Pg00^<S4Q!s7$6!yG+Q!#Y/$O2S4R!#Fl%tO1Q4PO!y`$X!z4$kQ2[!sX0Q!#4t$`!s2&!#X3$!#X-$Q!#X%1Hp+01GO3S4SO!#X%3H!z/+GO1O3S4TO1S4UQ2eQ4SQ4T!#@mA!si$!sq/;!t%0O2S4Vp!#WK12h!#Vm&AO4Q4U!#Is%Q!#8^%UO2S4W!uS/Q1SQ4WO1S4XO2S4Y!#Ip8!#S\'2~Q4WQ4X!t[&4XO2O<f5O4Q4Y!#Id+R!#Id,4ZQ1HQ31!#<[%!#RX$4[O2S4\!#IR-RO!#IR-4]Q2rQ32!tm$[O1S4^O2S4_O2S4`!#@K84ZQ4]!#IJJ!#S7'35!#I;84\Q4_!#DnK1Q32Q34Q4[Q4^!v:'^!#Dc%:O4Q4`!v<&36f!#D^%39Q!#R['4a!#Ht96Q39Q3>!#S<+3=O<f?O4Q4a!#HZ+T!#HZ+Nf!x6$b!#Ab%Np+01KfXO3S4cO2S4d!#HT-TO!#HT&4bO1S4e!s1$cO1S4fO2S4gO3S4h!#HTBT!sq'!#HT'T!|O$4dQ4g!vaK4bQ4e!vX'eO2Q4cQ4f!s7'f!vi&DO4Q4h!#Tz%Y!uW$!#Tz'Y!||+N!vr%i!#Tz8!#S9'3C!sS$!s[,!|p0!sk&jO<fIO4Q4i!#Tk1Z!#Tk3Z!sX%k!#TkKZ!s\&!vW,!si&lO<fNO4Q4k!}v&|!#:f+AO2S4m!}y+|!}y&mO1S4nO2S4o!}y9!#Q|'3PQ4mQ4n!vz'n!}y$`O4Q4o!}y,}!}y/p!}y$Q!}y&!#Q0'4qO2S4r!}|/}!}|1s!}|$R!tp$qO1S4tO2S4uO2S4v!}|:pQ4s!}|K!#Qg'3U!}|:rQ4u!}|LQQ3RQ3TQ4qQ4t!v='t!z9&eO4Q4v!}|'Vf~!}|&!ye$!#Q,$4w!}|:VQ3YQ3^!#Qf+3]O<fjO4Q4w!}|+p+01@!~#,Tp+01DO2S4x!~&&T!wC+DO3S4yO2S4z!~,-!sg$!~0,xO1S4{!s1$yO1S4|O2S4}O3S4~!#9oE@!sw-!{}/@!u`$50Q4zQ4}!~<LxQ4{!vp'{O2Q4yQ4|!s7'|!w%&oO4Q4~!#Sd+E!ul$!#Sd-E!~B+!#P^$51!#Sd;!#Ql-3c!sY$!sa,!uI0!sq&2O<ftO4Q51!#SR4F!#SR6!|'%53!#SRN!#mC-2iO<fyO4Q53!#NN%UO!#NN0U!t0%4!sE-!s3$!#Rg-Wp+01IO3S55!sd-Q55O!#S;/Z!sR$fdO3S56!sO06O1S57!#Ro/feO2S58!sM08O1S59!sM/\p+01LO2S5:!sP0:O1S5;O2Q3nQ3pQ3rQ3t!#QI+iO2S5<!sW0<O1S5=!t%&!#5>&PO2S5>!sN0>O1S5?!#Qt'M!vL2!#eE$5@Q3dfh!sB-fhO!#RQ+S!s[2!#<n$5A!sE&c!sE2c!sa&fo!sw/o!s[%Bg00_\S5CQ4O!sV&VO!#Di%2_Q4OO2S5D!sv0W!sF/N!s^,XO1!#E;$!#L=+!s^&!sl%Eg00`DS5Fg00``S5G!sa,YO1f1O3pB0000i2X2HapB012XQ5EQ5F!sm'N!sX0!t;012XQ4IQ!#MI/fs!#MF%foO1f6fMO!#KN$=i2Y7__sat1!s7%Yi2Z!s7&!#L#$Z!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!#K$%!s+$O!s+$P!s+$Q!s+$R!sJ4S!s+$T!s+$U!s+$V!s+$W!v2+!#@>$S5HQ4Q!s2$!#J_0!#vS%!#wG'5HO2O2g00a!$U?&vO1fzO2S5!$O$&QO1fUO2S5Jf2O3Q1Dg00biS5KQ12Q5IO2Q!s1&J!sq&cIS5LQ11!s>&!sl%wO1f{!$${$1Q1Df0!sD0SO1fWO2O2S5MO2i2[1!$e~$[f0f{g00ceS5N!sm/6Q1Df{!sj0RO1fV!$&/%!tN&M!t;&}f0!#Lc%[f0fWQ!sr%!tC'!sr$|fWO2f0i2\2H!wb%\!s+/Q1DfzfU!uV$eJf{fV!s1%mS5O!#F7%{fVO3S5PQ19Q5!w-%!sB+|fWO3S5Q!sB$QO1!$0?-}fXO3S5R!u'%f~!u&$!$9f1p+0!#3P$MO!$\4&0!$0_$GQ1Df2p+01Q!#XC%1fY!#iE,f3O2!#i?-Pf3!$1B&!#kD&Tf4O2fZO2!#Ae%[!#Ae+!so,U!$8j$M!s2+!x:%Nf\!|r&6!s7%!$'9/p+01C!#9l$GO!wn']O1f7O!#Z0&!z\0^!z\-^O1!{;,8O!$CS'Dp+01I!$7H$Vi2]3Hle!~V$]i2^3HZ2!s3$^!$+~&_4Hv2b!s4$_i2`5Hv2hi!s5$`i2a5Hv2lo!s5$ai2b4Hv2!ss%bi2c3Hm!ss%ci2d3Ha!s3%di2e3Hn!s3%ei2f2l!yq%f!w|8Op+01L!w|+~!wA+!#=#+@!uM+A!wh$!x6+X!#F%&!x,$R!su+B!x0,3VfY!x#+Z!x#14x!wv&!#B]&!wy'[!#:8+EO2S5S!x#8B!#>m+!x#%\!s7+!x&7]!x&-]!x&-p!$,9'5T!x0-H!s'$O!zx$P!$2F+!s-'A!t_+!$-Z$!t>&@!sP5!$51+2g00fMS5UQ12f3f0O3O3i2g1r!we$g!#8s&S5V!soB1Q!sj%2!sj%!se'!ta,2!$E0$>O3S5W!#;$%5W!s|B3!s|&4!s|1!se%g00fj!ua%f1n20010!s#$12!s-%0i2h1q!sZ$hi2i1p!s1$i!t>45!$5_$h!s+$if0!x=,!z'&J!x=+`!s7+f3!vzC!sY&a!sY%KO2!uB%!t+,G!s@+!vR3!s}Fb!sc%LO2S5X!t$3H!sC-Y!t'/!sn/5YQ5XO3f0!t3=d!sn%N!u25J!s@+!t,%Q5L!sb2e!sH%OO2S5!$:30!#;'0f!sN%PO2S5[O2S5\!sE%!$6\&j1l!u2$jQ1;!sb,5ZO2S5]!tg5K!tE+f1O3S5^f0O6!tE']!sd'^!~j$!#<`-!sm2L!td-_!$Q;$!#9Z&!u51g!sO%QO2S5`O2S5af0!w4&[!$P+$!t-&_!#>3&f2O2S5bO2S5cg00hQ!sE%!t3$!tx+\Q5c!tp,a!tJ+!sy/!t{+N!tR%RO2S5dO2S5e!t8&4O2S5fO2!t_,!tz$!#=b%!u1,!tF'!sD%!t/5M!u[-g!u>+!$E#$!ts+e!ts+p!#zW$H!#@?&!#;A%!tS0R!tS%!u51!tV/RQ!#5F$RQ!u8%!yY%!zb5j!sd%T!xy5P!s@+!zb&!t&+U!t&&U!tn&!#;o$!$Hy/2Q3z!s0$O3!~v$\i2k2Hr!s2$kf5!tV5i!t<%S!tV5O!s@,!sz+!t\/T!t\&T!w=&!sK'!tb&;!t7+!s?+!vg$\!s+$k!t9$!}w;m!tI%W!tc5S!s@+g00i0S5h!v#$!vH%!tl/X!tl&X!{/'!sO$2!$\A%2O3!#Wg/Y!sT&YQ1EQ5bO1S5iO2S5jO!#WN0Y!#WN&!s30!sX&k!#\1+O2O3S5l!#WWEY!ss-!#U4-!$4~$5mQ5j!t@2[Q2rf0!#]E,5!#Gg$7S5oQ5kO1S5pO2!#X1I!tQ35mQ5iQ5pg00iPS5q!sg01E!sa&5og00j5S5rQ5bQ5!$BS&5kO2O<OBO<f0O4Q5l!#Xb+Z!s'$!#Xb-ZO1!s0,O2S5s!#Xb;Z!sY/!vB-!s_&t!sJ35tO<fAO4Q5s!#o_2ip+01hO3S5uO!#o_3i!ta+hO1O3S5vO1S5wQ2eQ5uQ5v!x=Fi!sq/;!t%0O2S5x!t'$!t3,!sJ0h!sJ%y!#oq&bO4Q5w!#Zt4\!#Zt6\!sc%z!#ZtN\!sb,!tW0!sr&{O<fKO4Q5z!x6,]p+01lO2S5|!x9,]!tT+l!s`%}!x9<]!sY/!tA-]!s_%~!sk$!ss,!sJ0!t'$O<S60!te%}!#m`+t!#L++np+01^O2S61!#Gt%!s8$k!s=%3S62O2S63!~7-ft!~#+61O1S64!s1$2O1S65O2S66O3S67!#mfBt!sq'!#j5'!}U%68Q63Q66!#bSJ61Q64!sk&64O2S69Q62Q65!s:'5!#bV%KO4Q67!y6'!us$op+01_O2S6:fu!||'Q6:O1S6;Q!$R+&S6<!y=96:Q6;!t5';O2S6=fu!s]&!uM,!sj&>!tQ'<!#kE+v!#kE,6?!w[+2!z,$`O2S6@!#Ko$!s8-AO2S6B!#kT-vO!#kT-6C!wc'@O1S6!t}$6AO1S6EO2S6FO2S6G!uF:?Q6C!#k\Jv!tI'!u_+!$3:$!#kh76BQ6F!x@L@Q6D!vu'DO2Q6AQ6!$Dh&6E!x=/G!#pH%w!#Nv+aO2S6H!#N/'w!z7%6HO1S6IO2S6J!#pH8w!sT+!uF'w!uF$6HQ6I!tK'IO2!tI'J!tI%!|6$!tL,bO2S6K!tL'!|S%!tO%KO1S6LO2S6M!tO8!so&!sZ,!~%-^!xH%NQ6KQ6!$D6&6LO2O<p+01BO4Q6M!ym+!{;$!yp/O!yp,3p+01cO2S6P!yp&!s8,QO2S6R!yp-!|+%!ys0S!ys'PO1S6T!s1$QO1S6UO2S6VO2S6W!ys:OQ6S!#<UM_!tO-!v&/_!tW%X!z#:RQ6V!z#LPQ6T!vl'TO2Q6QQ6U!s7'U!z#%p+01GO4Q6W!#3A-24p+01dO2S6Yp!}Q%!#3D&YO1S6!#<N&`!t|%[!v2:YQ6!$Dl&6Z!#UI$`!s`,!un0!sp&\!t`%LO4Q6[!#Bs/a!xT,5p+01eO2S6]!#7{$!s8$!xY%eO3S6^O2S6_!#C41a!#7~+]O1S6`!s1$^O1S6!|c$bO3S6c!#=lEa!sw-!u9/!$>w$6dQ6_Q6b!wlL]Q6`!vC'`O2Q6^Q6a!s7'a!wl,QO4Q6c!#<k+f!uo$!#A{-f!#<h&25!tY%e!#<h;f!sY/!u:-f!s_%!t&%!ss,!sJ/!t'%!tb%VO4Q6e!#?{4g!#?{6g!t&%g!#?{Ng!sb,!tv0!sr&h!tU%[O4Q6g!#od$2!#rw-!s6&O2S6i!sE-!s3$!yQ&:p+028p+01jO3S6!$F|/6jO!#t--2;!sR+kO3S6k!sR0k!sR+Mp+02!tg$lO2S6l!sM0l!sM+!{2$=p+01mO2S6m!sM0m!sM+!#6z&nO2S6!$E?-Q6n!sK'!#Oh$HO2S6!#rB-Q6o!sH&!t[%!#ru0!#B}$6p!$IQ,3l!vD&2!vc22!sR%q!sE&B!sE2B!t5$!#sJ,24!s8%!#s?/!yP%!#s?4!wi'r!#sB1!#rY$!#s,,27!#s,-pB!#s#>27O!#s#3p-0!}>&5hQ3{g00jYS6sg00kES6t!$EI$knS6u!z$$PO2S6vg00lWS6w!sD%m@S6x!s1&aS6y!#91'zQ!s\&FO2S6{O3O3g00n?S6|!#S:$3{!$kI$!$Iv$Q3|Q2[!s+'}Q2[f!sm$}f2Q!$Im'f2!sG'~!s=/O4Q!$I~%!$H5X;Q4<!$H0'nkS6~!$?9,70O2S71!$H8&72Q!$II_!$Jj$!#<P'73!tJ+Q4C!tE/4O2S75!tE+6!tE`75g00oPS77g0107S78!s<%Q!s/&1Q73O3O3!t=&!$Jk+10ZS79!t$7f4O6S7:O8O8O8Q4GQ4!#x0$!$FT$!$Fi$:!zQ$;!s+$<i2l4__p!$Ie$l!z9,!zh$!x[$7;!#5{,!#h$$3Q2[f2Q2r!s'%3!#VC0f5!$Ia1!$Ig1!s+$l!#sg%!#dP&hQ12fQfPO3!#ZX+Q1S!#3:%P!$J0+!|l$7fJfMO!$H[$=i2m!#{\%!$Gy$mi2n!s7&!$HA$n!s+$!#{[~!#{[2!#{=$!#{I$!#{U$S!s\-!sh%Wi2o4Hl!$Ga%oi2p3HL!s3%p!#\d-!#gu$!#X}$!#kI$i2q1bn10112j0002002112q12jf4!#yA$!#xn2!s+%!w7-f!#]y+!${%/!s;&!#]}65`!#]o%5g!#`s,!sC'd!#^E%h!#dO+7<!#`_%k!#j05[!ss'_!#`8/!#iR,!t;'!x~/!td57<!#g''jf0Q5gg011>!s`%!#cl'!u8-gO3g011\!sg-Q5df0!$&R%!ty%kf2f0f1O7i2r3Hl!$NK$r!wU/!wO%!#op/1127!{P$2120i2s1!y]%s!tP/!#aJ'E!vE%I!#oU'_!s7+!to$28S7=p+01J!sW&F!{f$f`O1f@f2!#k0&!#?P'!sE,!se$3ZS7>!#El+GfaO3S7?!sY0!$}d$faO1O3S7@!#E%E!$L+0fa!se&!#Nk+!#E2$7AO<S7B!#D2+Kp!#qL%!#D2'K!#BM'K!sY%C!#D2;K!sY/!#B:,!s_&D!sJ37DO<f2O4Q7C!#_/2Zp+01YO3S7EO!#_/3!#`j+Y!v0%FO1S7GQ2eQ7EQ7F!v>F!#`^0p!#c,3!#^c&SO4Q7G!#Ef4MO2S7H!#6l,!sd&!$6+$7I!#EiN!$u?-3!wW$Jf<O4Q7I!w^,Np+01]!w^/N!tB+!#]s$7K!w^<!$H[-4jp!#^f15~O<!t>%K!#^0+e!#^0+_p!#t_%7L!#^0%!s8$\!s=%3S7!v&$N!#^0-eO!#M0&7LO1S7O!s1$MO1S7PO2S7QO3S7R!#^0Be!sq'!zs+e!u`%SQ7NQ7Q!#M#J7LQ7O!sk&7!u?$TQ7MQ7P!s:'P!#Xq%!u{$R!#^0/`p!#uF%7Uff!#Qj'7UO1S7VQ!#wO$O2S7!#Ts97UQ7V!t5'VO2S7Xff!s]&!uM,!sj&Y!tQ'!#S@'Hfg!#W>,7Z!w[,ap!#t$%7[!$&y%!s8,\O2S7]!#^0-gO!#W;-7!s=&Q7[O1S7_!s1$\O1S7`O2S7aO2S7!$o197ZQ7^!#^0Jg!tI'!u_+!#M{$7c!#W287]Q7a!xCL[Q7_!vx'_O2S7dQ7\Q7!#RX&7`O2OBS7e!vs'b!#^9%h!#Lo+RO2S7f!#^9'h!z@%7fO1S7gO2S7h!#^98h!sT+!uO'!#jz$7iQ7fQ7g!tQ'gO2!tL'h!#^<+OQ3x!#^/-OO1Q3yO2S7j!#^#;O!sR-!#6X-O!tF%kQ3xQ3y!sA&3y!tF$rO4Q7j!#]|/P!yd/l!yd,!$sC%2S7m!yd&!s8,nO2S7o!#]|1P!yg1p!yg'mO1S7q!s1$nO1S7rO2S7sO2S7t!yg:lQ7p!#]|MP!tO-!v#/!$q[$7u!yp:oQ7!$R]JQ7mQ7q!x1'qO2Q7nQ7r!s7'r!#32%wO4Q7t!#32/ep+01UO2S7vp!$;L%!#35%vO1S7w!ty&!%5P$7x!v/:vQ7!%4Z&7w!#]y$Q!s`,!uk0!sp&yO<f|O4Q7x!#]v/R!xN,fp!$kq$S7z!#7i%!s8$!xS$VO3S7{O2S7|!#]v1R!#7l+zO1S7}!s1${O1S7~O2S80O3S81!#<[ER!sw-!u6/!%5d$82Q7|Q80!wfLzQ7}!v@'}O2S83Q7{Q7~!s:'~!#]y+BO4Q81!#<5+W!ur$!#<5-W!#<5'!#7+$84!#<5;W!sY/!u=-W!s_%5p!#^E16f!#d<+84!#?&4X!#]j6!%4p$86!#?#NX!sb,!tg0!sr&7!#d1+86!#Z:%g!#ZY1!#7@$88!sE-!s3$!yE&kp!#z{&[O3S89!sd-Q89O1S8:!$Ru-l!sU+\O3S8;!sU0;O!#]m-1mp!#@h$S8!$Qu/8<O1S8!$Qu%61!sA+64!#]\1_O2S8>O1S8?!sd->!uF%@!uF&\!ue2!#yy$8AQ3dfw!sB-!#o&$S8B!s^&b!s^2b!sE%C!#]k,6q!#]=-1dO!#]=41!%#E$!$QV4!z1$!#]:B1g!#]:L!x6'D!$Q>1!|]+5hQ3{Q6sQ6tQ2[Q6w!s+$!#\Y'!#8l'8EO3Q6{O3S8FQ!#\_K3O2S8G!#\_/1!s2,!#\RB!#ZAa4>Q77Q!$}i+8H!su+8H!#YZLt4__x!#Q\$t!vV,!}^,f2O2S8I!#59$f1f2O3S8J!s5&2f3O3!#YC?tf0!wq,Q!%8$&!s7$cO1fIfLO!$UG$=i2u!#Xi%!#Q_$u!s+$m!s+$!#Xi~!#XiQ!s+$oO4Q7?g014Ep!#J:&!#O%$p+01Lp+01Df<Q!#RG&!#3,%!sM,LO3S8K!s=/Y!s=+L!#:5,Q8KO1S8M!s1$LO1S8NO3!#9xAQ8KQ8!%=R&8MO2Q8LQ8N!s7'NO2O<!#<#/Hfb!#;P1!$yi$fbO1O3S8O!#;9E!$yX-4Vfb!se&!#D`+!#3P%P!$4;%8O!#:C+Mp!%G4-p!%FA&!s0'O2S8Q!#:C;!#P[0!s85!%Q+%8Q!#Sx2!w<$[O3S8RO!#Sx3\!tO+[!uz%SO1S8TQ2eQ8RQ8S!v0F!$2+-5{!sq$!sy,!#:U/[!uZ%U!#T2&UO4S8VQ8T!#<14O!#<16!#G;$8W!#<1N!#H/-7k!%N]%8W!w[,!#9b+X!w^,P!tB+!#|T$8Y!w^<!#F7-7up!#}G16XO<S8Z!tD%Y!#T5+gQ1HQ7[!|#&ap!%:@&QO3S8[O2S8\!#S~-g!#C8$!#O9$8[O1S8]O2S8^O3S8_!#SvB!#Nn'7cQ8\Q8^!#NJP7dQ8[Q8]!|g']!#GP%!uJ$_!#GP/bp!#N<%8`fh!#GM'8`O1S8a!#Mf+8!#Q<98`Q8!#zo&8aO2S8c!#NR+7i!tB'b!#SM+i!#:y-d!#G?+cp!%<9%8e!#?u%!s8,fO2S8g!#SM-iO!#Ld-8h!#GD%8eO1S8i!s1$fO1S8jO2S8kO2S8l!u7:dQ8h!#SMJi!tI'!#3B'!$=D$8m!#L[7S8nQ8gQ8k!x+K8eQ8i!vl'iO2S8oQ8fQ8j!s:'j!x7/!$Ak$Nfj!#B`+TO2S8p!#SM'j!yo%8pO1S8qO2S8r!#SM8j!sT+!uO'j!uO%sQ8pQ8!#NB&8qO2!tL'r!#SM+Q!tO,UO2S8t!#SZ-!%0Q%8tO1S8uO2S8v!#Sb;!#Mt-7yQ8tQ8u!tI'uO!$tn%S8wQ8v!#SS/!%0]-8x!}_$z!y[&!#N-'8yO2S8z!#SD1!%0c08{!}j$}!u#$yO1S8|O2S8}O2S8~!yV:xQ8{!#S<M!#N?-8!$9%98zQ8}!#NBP83Q8yQ8!$yh&8!$yh&yO4S90Q8~!~S0gp!$M0$S91!|r&!~V&91O1S92!tr&!$sA$9!$xN991Q9!%_M&92!#R}$S!s`,Q3aO<f~O4S94Q9!$M[0!%1E,hp!#N=$S95!#6Y%h!w}+XO3S96O2S97!#>D1!%1N+95O1S98!s1$6O1S99O2S9:O3S9;!#;QE!${y-52Q97Q9:!w@K95Q98!uw'8O2Q96Q9!%_X&99!#RY+DO4S9<Q9;!#:b+Y!u`$!#??-!%1T+!#6p$9=!#:_;!#j>0p!$JG15y!tD%IO4S9>Q9=!#=B4Z!#=B6!$M:$9?!#=BN!$Mb2p+01NO4S9@Q9?!#Nw%i!#Nw1!#61$9A!sE-!s3$!xm&!uF$kp+01]O3S9BO1S9C!sg+Q!s7%DO2S9EQ3dQ6!$-L+65!#R'-!$F_'9F!tO-Q9!$j$$3dQ6@!s`,D!s9&!%Qy+6I!$0&'^!u72!$?y$9GQ3dfy!sB-fyO!$0_+d!s[2d!s[%H!#Qe%4!sE1!$/y$S9I!#Qw/!#XU$9JQ5DQ88!#Qk5!y@&K!#Qn0S9L!#Qq5i!#Qq4S9M!#Qt;!wl&N!#Qt0S9O!{x-!s%'!#R$2!#Qw'EQ1PO1S9!s'$QO2S9R!#RL89PO2S9SO3Q8FO3O3!#RF$!#S$:9RO3S9T!s=&9S!s/&8E!#S,$9U!si,!#S1'!#S39!#Rp%!$0[+}Q2[f6O2S9Vf5!$0e-f1!sI04O2S9Wf3!$10l=!uT$~!#:&&9XQ77!$-R%!$/z'70O1S9YO2S9ZQ4>!$-c3!$/wX1!t8,9ZQ4D!s}j!$2,0!uP'1S9[O2S9\!#Us&9]!t5`!vF&1!u%3!#Vg$!#VkJ!#Vc$i2v4__x4!s4$vi2w4__x5!s4$wi2x4__x6!s4$xQ!{l5!#Vu%Q2rf5!$|w&!s9$4Q2rf6f!$b&%!#Wd+!y|$^!sK&5f6!sW,f5O3S9_!$2/7!#Wp7!s+$v!s+$w!s+$x!%-h%Ip+029!~/%2S9`O1S9a!~A,!s0&@!s0+e!#;k%K!s^'26!sQ%3!s?47!s?+f@fGfIfLO:!vw$=!s+$!#Xr~!#Xrci2y3Hv!#Zk$yO4O7i2z2Hv!s6$zi2{3Hcw!s3${!s+%O!$7P$]!s+$^!s+$!#6B$_!s+$`!s+$!%3\$b!s+$c!s+$d!s+$efYf0fQfMfIfEfAf=f9f6f4f3O@i2|4Heq!$r_$|f0O1Q19Q5RO1Q7>Q1Nf~f!~K$b!#IG%~!wL$!%tq$!#I@8!%Ax,!%I?-!#YN%!&t|&~fYO3S9cO!#V]/!t,/3S9dO1S9eQ2eQ9cQ9d!#QjB!tH<O3f0O4Q9e!#A5+@f!$f`/!z>%!%IS%9f!#A/;!%BR-5!%J=,4l!#YB%9f!#YB2Op+01NO3S9gO!#YB3O!{^+N!ui%hO1S9i!ui$gQ9h!#DoE!#WT0p!$'i3!#Y0&HO4Q9!%M9$NfX!%/E%\O2S9!&-[+!%|[$Q9jO1S9kO2S9l!xS9!%|\'3@Q9jQ9!$ju&9k!#{,'9!&-J,Y!#M5,9m!#HJ+Sf]O2S9n!#Ah%!s5&oO2S9p!#Ss-Y!#M;/9q!#HI&nO1S9!s1%oO1S9sO2S9tO2S9u!#JQ9mQ9q!#SsJ!yZ-!#M=89pQ9t!#H{KnQ9!#y0&9rO2Q9oQ9s!s7's!#ME%AO4Q9u!#MB/Tf^O2S9v!zp,Q9vO1S9w!zq-!#y899vQ9!#y8&9wO2!zp2FO4Q9!#xx+f[!wa,Uf_O2S9y!#G;%Up+01Rf_O3S9zO2S9{!#\Z-[!#L|+yO1S9!us$9zO1S9}O2S9~O3S:0!}vC!sq+!#UZ'[O1O2Q9{Q9~!w,LyQ9!#Q;&9|O2Q9zQ9!#xq&9}!$cG,:0!w,%f`!uW$!v{'f`!}J+!%IS$:!%L08f`!sS+!t}'!$[m$:2!sb$!sj,!sG+!sz-3O<fPO4Q:!%L91fa!#M02!$<L%:4!#M,J!$=7+7AO<fUO4Q:4!#Xz+D!#Xz+HO2S:5!#Xz-!%{b$Q:5O1S:6O2S:7!#Xz;D!sZ-3`Q:5Q:6!ua&:6!~e$gO4Q:7!#Xw/!&ab-:8!z,,Yp!$A<$S:9!~k&!s8,:O2S:;!#Y-1E!~q0:<!z>&:9O1S:=!s1$:O1S:>O2S:?O2S:@!v_9:8Q:<!#Y6M!%Ql0!~w9:;Q:?!zpK:9Q:=!vW'=O2Q::Q:>!s7'>!zp&lO4Q:@!~w0Zp!%5?$S:Ap!%R`+1SQ:AO1S:B!tw&!w3&!$BI8Q:AQ:B!t;'BO2S:Dp!%Rd6qO4Q:C!#Y;/!&2C,!%}7':E!#37%[!x2+KO3S:FO2S:G!#Y;1G!#3=':EO1S:H!s1$FO1S:!xg$JO3S:K!#;JE!$Ex0Q:GQ:J!wELEQ:H!uw'!{x$LQ:FQ:!$n6&:I!wH&vO4Q:K!#?%+L!u]$!#?+-L!#3@'!#nu$:M!#?/;L!sY/!~}-L!s_%!}`$!#oz-8UO<f{O4Q:MQ2aQ7HQ7IQ7Jp!%m]%7I!$$k,8A!s33!wZ&`p!#mJ&PO3S:O!#UY,Q:OO1S:P!$'@-!#my$fkO3S:Q!sR0!%q5$!#X8'bflO2S:R!sJ0R!sJ'8!&+Y+8jO!$b<+1dfnO2S:!%UF-Q:SO1S:T!sM%7!&%N+7w!$'q,fpO2S:!%Z%-Q:UO1S:V!$+>1WO2S:W!sN0!%U5$!v>%!&-a'foO1Q5!$'o&ZO!#Y00Z!sY-j!sB2!#ht$:XQ3df!&'L-!$w7%!#YC&!$t~%!$+9,!%un$!#YI1!#Z_$!$+3?fz!$+0IfzO!%VB4!#Z{-_O!$,t5!#:a%Y!#[25aO!$,wFb!$,wMb!tp6!}]%!#Y+%!#Y$'41!#X%`>Q4<!$+=+!#UEAg015iS:Z!sw88HO!$,q,E!#U5J!#4,&^f0f1O2Q8J!&U4$000S:[Q4L!#Se:f0Q!%mZ'!v~'QfR!%[2&!s+$Y!s+$Zi2}!$+S%!$^`$}i2~!s7&!&$]$~!s+$!%[>~!%[>i!s+$oi306Hneql0pB2130O4Q9bg016!&~v&{!#gs$@O2S:!&v[&V!%rW$S:]f7!$]B/g0182S:^Q1!%Zy&:\O2Q:]O3Q:\!%EB1!sr%|!t-%AO2S:_!%E5+!$Zs%!sq$!%KR&fXO1f\!#Yj$!s6$}!sb%BO2S:`!%B70A!%Cd%!t,,!$]F0!t#$!sO%!sr%WO1f[O2O3S:aQ:_O3f0i312H!w`$31!s+%!sh8@!uV2!sF'a!$_:5f0Q!tx+j!uN$g018QS:b!tR&!}r+g018nS:cf[!u6'!}~%!vJ'dg019E!sD&!u7'5O4!u]2d!uB$g01:j!~{&!t9%X!t9-Q:cf\!vg+eO1S:fO2S:gO2S:hO2S:iQ2`Q:h!#3_/B!#4t$jO2S:kg01;E!s~':g!#G0+Bf\!#Fz-B!#H=$!$=e$:l!#Fv;B!sV/!#=Q,!tC&mf\!sm&!#J7+!sz&n!$]9$S:oQ:l!#U~2Cf]O3S:pO!#U{3C!tg%]O1O3S:qO1S:rQ2eQ:pQ:q!#ATEC!sn/;!s~0O2S:sf]!t,&!u#,!$[M$:tO<O3f4O4S:uQ:r!#A2+Df^!#A/-!#JU$!%^#$S:v!#A+;!#JQ0f^!s[&!tF,!sh&wO<f8O4S:xQ:v!vG3!sh$RO3S:y!vJ5S!#6#'R!vM%zO1S:{!vM$yQ:z!vMF!#y90p!#{y3!#YG&LO4S:|Q:{!#YJ%!%ai&`O2S:}!#YJ'!$5E$Q:}O1S:~O2S;0!#YJ8!yM+:nQ:}Q:!$KJ&:~O2O<f@O4S;1Q;0!#YM+]!#Mc,;!%c\,WfaO2S;3!#B}%!s5&4O2S;5!#YM-]O!#MZ-;6!#H[%;3O1S;7!s1$4O1S;8O2S;9O2S;:!#Jc8;2Q;!%>3J!z+,:t!#MT8;5Q;9!#I5J;3Q;7!vH&;7O2Q;4Q;!#{[&;8!#I2%EO4S;;Q;:!#MW/XfbO2S;<!{3,Q;<O1S;=!zJ,;>!ui:<Q;!#Nt&;=O2S;?!{6,!{#$JO4S;@Q;>!#YV+_!#RO,fcO2S;AQ3gO2S;B!#YE-_O!#M-&;AO1S;CQ3hO2S;DO3S;E!#Y=B_!si'!|d+!$9G$;FQ;BQ;D!vxLAQ;C!uX'CO2S;GQ3gQ3h!s:&3h!v{&OO4S;HQ;E!#YF%d!uV$!#YF'd!}I+!%OO$;!$iG8fd!sS+!u-'!#zQ$;Jp!$jq5fTO4S;KQ;I!#Y71e!#Y73!$fh$;L!#Y7K!$gS'7SO<fYO4S;MQ;L!#90+H!#K%+LO2S;N!#9>-!$Cg$Q;NO1S;OO2S;P!#9B;!$Ca0Q;NQ;!$h+&;O!~U$kO4S;QQ;P!#Y=/I!~X/!$Z;,]p!$mf%;S!~[&!s8,TO2S;U!#Y=1I!~a1V!z6'SO1S;W!s1$TO1S;XO2S;YO2S;Z!{v:RQ;V!#Y=MI!tO-!#:3-I!tW%[!~y8S;\Q;UQ;Y!{&LSQ;W!vo'WO2Q;TQ;!&@i&;X!{#&pO4S;]Q;Z!w&&3qp!%gz%2^Q3s!th&J!th%^!uv93q!sP$!|$%sO2S;_p!$wn,J!u]2!ss&`O<fuO4S;aQ;^!#YS/KQ1HQ!$p40!x9$OO3S;bO2S;c!#YD1K!#3<$!$p/$;bO1S;dO2S;eO3S;f!#;?E!$vM0Q;cQ;e!$7kKLQ7OQ7TQ;bQ;d!w#'d!w#&zO4S;gQ;fQ2aQ8XQ8YQ8Zp!&v0$S;h!$E}&!$2A/QO!$2A5!$c+$;i!~%Kp!$=&3!$2A$EO4S;jQ;!%;~%1`O1Q:Y!s33!wC&!$Z\$p+01TO3S;kO1S;lQ!#S<&Q;k!tc%m!sX,e!sX$foO3S;nO1S;o!sU-!s7$pO2S;q!#Y9+ff!s8$rO1S;s!sS-r!t&%t!sP,!$;A';uO1S;v!sS-!%Qd$;w!#YY+hfrO2S;xO1S;y!sP-!s7$zO2S;{!sS,ip!#7^$S;|O1S;}!sV-!s7$~O2S<0!#Y|+tO2S<1O1S<2!sQ,<1!tS$<3!#Z#/[O2S<4O1S<5!sQ-!$3:$<!$a~&X!#YR1!$bQ$<7Q3dfs!#YR-s!s?%8!$55,9G!s3&n!sk2n!sR%9Q3dfz!sk/z!s?%:!#Xb'Q:cf{p!%Q<$!sB%;!#Xl-Q:cf|!xF$!sE%!#Xp1Q:cf}p!%NM$O1S<<!#Xz2S<=!#X}1Q:cf~p!%KQ%<>O1S<?!$583<@!#Y55<?!#Y-2S<A!#\[+!&lB$<B!#\^/!&@O$<C!#Zx5!&>0$<D!u#3E!#Z~5A!$7+5<F!#[%;AO!#[%3S<G!#\v/!#=5$<H!#\y2!$93$<I!u#&8!tm4J!tm6h!tm7K!tm0!$9d/!sF$L!%:^%!#\d26}!#\dC!&`%;!%<V93O6!#\n-@!#\+G!%<N&1AQ4Jf1O2Q7;!#[p3lf0Q!$'&+!wJ/!#ON$<MO2!sD&f]O!&\R$!#\,/!s+$}!s+$~i32!#\$%!tb$32i33!s7&!tm$3!&^{%!s+$!#\9~!#\9ipB2130i344Hlt!#\=$4!zC&:fQ!#T>$!#RA$!#Q%$!#O>$!#N,$!#JV$!#I@$!#Fe$!#EM$!#DB$!#Bz$!#>|$!#=\$!#;/$!#:t$!#9ZB;lQ;mQ;oQ;qQ;sQ;tQ;vQ;wQ;yQ;{Q;}Q<0Q<2Q<3Q<5Q!#6#/!#5m+!#5^<!#5L+<:Q<;Q<=Q<@Q<AQ<BQ<EQ<FQ<GQ<HQ<JQ<KQ<L!#eM4!$>Y$!{l,!%HHBB!%G:%4OO2S<N!#eF'!{I9Q5Df!$4q$=S<!xT%!zJ6!wt$2p!z4~!z4~13!z+'7>!#4-%:!$y&%2_g01;fS<P!s1%<CS<QQ!#V0'p!#\A&O2S<RO2Q2f!#B\&^Q2[f!#54$7!s4%Q2[g01<`S<SQ2^!':W%!$8A$!$>-$7S<TQ2_Q2!%-f&2_O2S<UQ:fQ<RQ!%uT$!#Cf'!#C`%!t3-!s1,1!#N_,0O!%{1&7S<VQ:eQ<R!#D`7g01=>S<WQ!#De+!s@$!ur$Q<Q!u$&2i351mpB013!$@C$[S<Xg01=^S<Y!#Xo-p!#_n1:mOBO<S<ZO<!~+~!~+~!~+Rg01>ES<[!v\%Q!'1Y'p!%`8'<\O2S<]g01>gS<^Q1A!#<6%<\!%NI&!wD'!sP$!s-$!'GB&^Q<\!y8$!sO'_Q2_!&#4$S<`!w|+Q!#nX2!sG%aQ2[!#6[%<<O2S<b!#=q+<?!#Ap6p+01@p!%c~$O1S<c!#As4d!#As4p!&>Z&f!s\%e!#>84f!#As6eO2S<g!#>C2h!#?{/!#AI%i!#?{2A!#D%,:j!ts3j!#?x5C!#?x6k!tf0<M!t[3l!t[0!$|w$<m!t[3!$SD$<n!t^&!$RJ/!t^$o!t^6j!t^7p!#CG;j!#CG6q!%UG,!$SD38E!$~O;9QO1S<rO2S<s!$~R&<tO3S<u!$RL1S<v!$RM?3Q3~O4S<w!$R4'!s@,8G!$R&Eg01?AS<x!#C]O!#;ECg01?eS<yQ!$Rn-!$PG+<zO2S<{Q9\O3S<|!#;e'!%#qD!sS+O!tlY<|Q4<Q4;!tA'!#Eu95O6S<}!t4%!$R1@!$RSa!$Sb$<{!$SJ&<~!suC!#|~9!$Sa@\!vZ$!t4'O!%+C`9\Q4B!st,!#I</!$TYT!#IP/!#;T%!#7M-Q!&Gv$S=0!%^y'0Q=0!#7J,=0Q2_O!&=<%Q8I!}t$!$TI%4O2S=1Q9_!$#M'Q2`f5f6!#?b&f5O2S=!#36/!s+8!$TV6lS=3!%_n$2[f7Q2_O3S=4!#37%!&f?+jO1f7f8fHfNfVfWO!v%%!#K:$!#Ch;i36!#K/$2!#Ao$6i373z!&\x$37i383H!s3&!v~%!#D;~!#D;{O4S=5O4S=6O4g01@HQ!#z=+:jQ=6Q5L!~Z$NQ4OQ2rQ:f!#D@-S=7O!'6B$`Q!$K%$!&Zh'5!%/>%2!#yn&Q=7O3S=8!s;12rQ<R!sy19!%-{$!#D/%!#aO&!#C~,!s9+!zi$!#as%!&?6%!#EA0=:!#FE+!#u$&=7Q=9Q2{!{T,!s%,r!#EA9!s1/r!th';!#D}$A4S=!#FG$!s4$WS=<Q2r!#Dv%4!v+%!#Ds&!#Fc%<Z!#D`,!#Dj2!#Ok~!#Ok~!#OkQ]Q<`Q!#C$$<bQ<dQ<fQ<hQ<iQ<jQ<kQ<lQ<mQ<oQ<pQ<qp-0!#>$8<tQ6|O2S==!%<z<~f1Q8G!$g{D!#<rP<}!#;uADQ77Q!#<p%>Q9XO3S=>!#<'`=>!#<'G6O6S=?!#<'F!#;aE9X!#;a&=@!$i<f!uy'S=A!#<XwXQ77!t4,!#<XbXQ4B!st,!sr,!#A_D!$n-%D!xh$!t\'!#=5[i394__p!#3T$9!{u3<^Q1Af!$ik&1Q<Q!'AK$S=B!#==-B!#==$4O2!#o9/f3!#=L$!sd%5!&\]$!#=C,6!'{F$!sD%!$kH$7!&Sj$!#=IVpB1139f0Q=4!#?H'!#=H6!ts$!#=V,!sJ,!#=`,!$jE-!#ZJ?36!s+$7p!#=G~!#=G~!#=G'Q=8!#='%!$/_&!#<m&ZO!#eE%!'>D3Np!$7>%!#~\,!$73,2S=C!#~X;!$6s-!$6a-:tO<f3O4Q=!%nf3Df^O3S=DO!$5+3!$6^,3S=EO1S=FQ2eQ=DQ=E!#xhE!$6v::wO<O3f5O4Q=F!$8++Ef_O!$8+,!yv%!$,\%=!&EV8p!$Xh3!$-F+;F!'jA%=G!ui3Tp+01SO3S=H!ul5T!{>+S!uo%IO1S=J!uo$HQ=I!uoF!%0+0p!%2?5!$7r$MO4Q=!&DD%f]!#uv%aO2S=!&D>'!$;g$SQ=KO1S=LO2S=!&D;8!$57/=KQ=!&C{&=LO2!$fa%=!&Cx+f^!$+:,=NQ1HQ;<!#xz%!$4O$=OO2S=P!$+$,!x'$!$'}+=QQ2rQ;=!tm$OO1S=RO2S=SO2S=T!#|Y8=NQ=!%o[J!yF/!$7X8=PQ=!&DNJ!$68%;?Q=OQ=!'c#&=R!$#Q%FO4Q=!%Hl&;A!zH';C!zA-U!$-A9AQ;CQ;G!z82KO4Q=U!$7'+`!$0=+!'\&$=VQ56O2S=W!$7'-`O!$7'&=VO1S=XQ57O2S=YO3S=Z!z:B!$gC+:2Q=WQ=!$-pK=VQ=!$-_&=XO2S=[Q56Q5!$;&&57!vG&PO4Q=!$-p%fep!%5k+!%u?&!{M$!$m5$=\!vP8!$5?-p!%5c5fUO4Q=\!$6_1f!$'_2!%sz%=]!$'\J!%te+7YO<fZO4Q=]!#6p+I!$#^+MO2S=^!#6~-I!}<&^O1S=_O2S=`!#7&;!$3j-;[Q=^Q=!#j]&=_!}B$lO4Q=`!$6Y/J!}E/aQ1HQ3q!}E&!'`_'=!}M$cO!$6J0J!}K1dQ2r!$3D$Q=bO1S=eO2S=fO2S=!&DT9=aQ=d!$6BM!$3c-;`!}Q:cQ=f!z;K!$4s$;_Q=bQ=!'Hz&=eO2OBS=h!$g+%=!$MY$DQ7Lp!&'g+7!#bO&!&'#$=!$1Y9!$3-&p!&'E6vO4Q=i!$5]/LQ1HQ7UQ:OO2S=!&hr2L!}Z%7VQ:PO2S=kO3S=!&hYF!$eU-:NQ=jQ=!%LRK!%|v$7XQ:OQ:!%~6&:!%~6&{O4Q=!&g4,Qp!&Pp-p!%Jn'p!$_S'=m!#<@;!$4i0p!&Pp1!&P^&AO4Q=m!$6@4RO!$6@5!%p6$=nQ!$6@M!$Ln2p+01FO4Q=n!#Q^%aO1Q3w!s33!$5c-cp+01UO3S=!&I9/=!&I9&!sR&f!sR$fpO3S=p!sO0pO1S=q!$hD-gfqO2S=r!sM0rO1S=s!sM/!%Hn'=t!sP0t!tH+!$5S$fsO2S=u!sJ0uO1S=v!sM/jp!#6g$S=!%lY-Q=wO1S=x!$hr-uO2S=!%B<-Q=!%B=&!#56+\O2S=!$4E-Q=zO1S={!$h?'YO!$4~0!%0H$3d!']|$R!sL&_!sL2!$fZ$!sB%o!sB2!w9'f{!s?-!'}~%!$3I'|O!$h~2!$3[$=|!#r\1!$3^$O!$g=B@!$g=A<!%m|2!#t-%?!tT/<c!#qr'!#r^/!tA5!#sd%B!y>$O2S=}O1S=~!$hhE=~!$ha39JQ9LQ9MQ9O!#PM+!$hpU!#W`87:Q4E!#S&-E!#REM!#hN,1Af2Q2`!$h-$O2Q4K!#P_9lf0!x~0@!xY$!#s:-!'z=$>0!x&-^!$h?6!s+$!$'l~!$'l~!$'l8!$z,%cf]p!+%$$O1S>!#6:&CO1O2f0!&J_%sg01B;S>2!#ft$O2g01BXQ!$3Y$!sW%BO1Q=5!$3f~!$3f~!$3ft!|I9!%L=9~!%x@P!#^Vx!#]'$!%Ib'O!%yMc4B!st,!#t03!$sPO!#\v'0O2Q:[Q4L!~5%f3O2S>3!#\I@!%y0'C!#>X'hO1fFfTfU!%y'&!s+$!~I~!~I~!~IFO5O6O5O4Q1AQ:iQ:kO2Q!&MR$C!$nF%YO!$A~&>!$/@$>4!#;7%f0f9f1!&Mb'!s>+!$pt$2[!sg&!#\H'!#3Z%^!#6[$2S>5O1S>6O2S>7O2S>8!x@$`Q!%:^%>2!s]0_p!'Ei%>9O1S>:O2S>;Q5n!#]D+g01C;!t@'>7!#<'%>6Q2a!'Ed+>8O2S><Q2`Q>8Q>0O2S>=!#cl'!$q4'!u',!$2E-^!y=+D!#>-$S>>!s,%!$2/%>?!sy$O2S>@g01CdS>AQ><Q>=!t+,!#t<-!%?`$1S>B!#u|&!sC,<X!tA6S>CO1S>!v]$!v'$F!tG&F!sg5!s],!s_$GO!$<+>!$;_'<U!v7$F!#u<8!u61!s19!sJ$Q2!#u<%Q!#u7&Q=<Q:b!#u28S>H!x#+!%6F&>B!$6x'!sA+O3eQ>7Q>E!tl94N!tlE!sJ$!tl94N!tl;IQ4O!zI$!sT$4OO2S>JQ>6Q>D!$>tN<VQ>5Q>!'$09!$>W-<XQ<Y!#\a-p!#cG3OBS>KO<OBOBS>LO<!xK-`!tN0`!t-'S!+,C$!$AL4>M!xb&>LQ>0Q>G!wI'G!wI+!s=$O3eO<O6f1O4S>NQ>!%<8$!sF$!|E%!}n$;O2S>!#A|&A!#vS$!sJ2!|i5_!{N+E!|i%!#l1,!sj$S>PQ!#}pF=:Q>O!|v5[!|v%Q!|v;!tN2S>RO1S>SO2S>TO2!{s`!{B%!v9$Q!vw'Q!{B/!sA%!{B$;Q>T!{B`!zi+>JQ>:Q>S!z^S9Q>R!z^K!#bA,p!#iq3OB!z[%!x3,!wY1!xH'1S>!'$@&>U!v5-!s['>U!z5$!z3%VQ>P!#^b+Ff`!#^T-F!#_o$!#VO$>W!#^P;!%Bu0!#c+-O<f6O4S>XQ>!&-$$9Q7?O1!s-$@O1S>YQ2eQ7?Q7@Q7BO3f8O4S>ZQ>Y!#X:+Hfb!#X7-!&4X,2S>[!#X4;!&4N:8P!%Ua$S>\Q>!'%f$!#mQ,Wp!&JO%>]O!#mQ3!&Gp+V!|P%^O1S>_Q2eQ>]Q>^!#[iE!&H0-!&Gv$V!sy,!$Lq'!t1'2S>`!#mc&PO4S>aQ>!&,~$Nf`!#Uh%dO2S>b!w}'!%P6%Q>bO1S>cO2S>d!w~8!#gr/>bQ>c!yJ'cO2!+%h$S>eQ>d!#cM'fa!#cJ,>f!%H5,feO2S>gQ58O2S>h!#cG,faO!#cD->i!#Ly%>gO1S>jQ59O2S>kO2S>!&,_9>fQ>i!#miJ!%Pr,!#c>8>hQ>!#_yK>gQ>!&,9&>jO2S>mQ58Q5!%zj&5!%zj%fIO4S>nQ>!%\J'!v5$\ffO2S>o!z},Q>oO1S>p!z~-q!ul:oQ>p!tI'pO2S>r!{$2NO4S>sQ>q!#c_'fcQ1HQ3m!#^3%]p+01ZfgO3S>tO2S>u!#nF-cO1Q2rQ3o!te$tO1S>vO2S>wO3S>x!{/Bfc!si'!zo'fc!uE%yQ>uQ>w!#g@Km!tP$!sk$3oO2Q>tQ>!+c_&>v!v}&SO4S>zQ>!%[Y$Dfhp!&gP-!&]k%p!&gM'>{!vr8!&6>-p!&gG6XO4S>|Q>{!#cz0fi!#cw2!&4L%>}!#ctJ!&57+8mO<f]O4S>~Q>}!#6w+LQ5>!#6x-LO1Q5?O2S?0!#6t;!#h<15>Q5?!zX'?!}z$oO4S?1Q?!%1S+p!&Ad$!}}+?2Q!&dv/p!&A|%!}i,?3Q7aO2S?!%[09?2Q?3!#mtM!&C20!}\9!&dU$7e!&4G%?5Q?!&V[&8`p+!+6{'8!%qi&!+62$?!&VQ9!&<;$8cp!%hT5fyO4S?7Q?6!|V+p!%i5$HQ8e!|Y&!s`$ap!$#;%?8O2S?9!#mK1O!|_%!&;k$?8O1S?:O2S?;O3S?<!#8hEO!so-7kQ?9Q?!+hbK!&;#$8oQ?8Q?!+hW&?!+hW&~O4S?=Q?<!#<B+T!uM$!#<E-!$%M+!~%%?>!#<H;!$%54c!sa,!#:b/!sq&?!&1f+?@Q?>!|o1p!%cn+!#mk0!%bs$?AQ!#mkM!%cg-:3!&1h+?BQ?!%W#&dO1Q!&,H&!s3,!&5>$?!&/z&99O2S?D!#m[+ip+01ffsO3S?EO1S?!#f`&1SQ!s7%GO2S?H!#m:+jftO2S?IO1S?J!sS-!%,c$?K!sP,kp!$zl%?LO1S?M!sS-!s7$NO2S?O!#mF+lfvO2S?PO1S?Q!sS-!&gJ$?R!sP,!&\j'?SO1S?T!sS-!s7$UO2S?VQ3dQ2\O1S?W!sG&2!sZ$XQ8?Q!&\Q/!&\?+!&\0/!&[v23df~O1Q<CQ!$b+,p!%|A2O2S?YO2S?Z!$Q[/?Y!$b&1!sK%[Q?Y!$;G,?Y!$b&-?[!$b&+?\!#Lx-p!#Fu%!s0%!&\~%S?]Q!$b,&f0O2S?^Q5DQ7;!#nF-!,=q$!#^&-S?_!#m%-f3!$^23?`!#ll4!$SQ$!#lk-S?a!$_q/!#W1$?b!$_q2!#MQ$?c!#p+1p!%dn&!tl3d!#p25G!$`$5?e!tt05T!tm3f!tm0!%,a$?gQ5DQ6p!t[6m!t[7h!t[6n!t[7i!$a];nO!$a]4?jQ!$r4%!$>b~!$>b~!$>bOi3:5Hfi!+YH$3:i3;3Hd!s3%;!$r\+>!$Yx'Q>>!#]-L6Q>>!#YfU>Q>KO<O<Q!#WZ$!#PS$!#OJ$!#Nz$!#Mq$!#Kt$!#Jc$!#GE$!#F/$!#CR$!#BI$!#A>$!#@3$!#=~$!#<{$!#:N$!#8|$!#7bB?CQ?DQ?FQ?HQ?JQ?KQ?MQ?OQ?QQ?RQ?TQ?VQ?WQ!#4|f?ZQ?\Q!#3C$?^Q?_Q?`Q?aQ?bQ?dQ?eQ?fQ?gQ?hQ?iQ?j!$IN0!$hJ8!s+%8G!&;:-!s201Q<w!$RNr!$|aE!$h=-4CQ74O1S?kO2S?lQ<{O3S?mO!$h8L!sS+!$S3Y?m!$S30!$guH!$f~D!$RCE?l!#pg3!#rhl<{!v<$l!#rhh<{Q4B!u#7!$gr]Q=3!$OF$!#79$I!#<9'n!$e_Vp!#7A~!#7A~!#7A5!s+$:!s+$;O4O4O3!#@s+f0O6Q!$O0+>2Q>7!#My+@!#My-O!+A;%2[!sM$;!sM,A!sM1Q2!#r,&\!$er-f0!%d'$DMS?n!#[[$Q>9O2!#OU%!,f,,O2O1S?og01DdQ>9!t1%2!tw+[O1Q?oO2!#K9&!,v^$f0!#\J'2!#R]$!#of$?p!$/J%!sB%!#LB$!%'B$Q1N!$m}$!#>I&qQ?pQ1Nf3f!#=d'Q2m!+6A%0!+6A6p!$e?-!t^%?qpB1!s;$1!+DJ$]Q!uf+:cfa!#@{$2!uo+C!uo/S?rf1O3!$M_$?rO2!&q`,HQ!+UH$HO1Q:cfb!s5,O2S?sO2S?tfbO3S?u!#ED%2r!wk,H!#S50v!#kL/bO1Q?v!tO%wO2S?x!s<&!&r2D?tQ?!,=gK!u7,?vQ!'~s<Q5rp!#dI3O<S?yQ?sQ?w!#hvJ!#\y,!tI1?yOBOB!#]A0!#c6%^!wt0b!s[%!v7$z!ww&D!#W?-{O2S?|!z9+^!|S%1SQ?zO1S?}!wG,D!wG1~O2S@0O2S@1!#d#8!$PF-?|Q@!'0e8g01FHS@2!uq,>2g01FhS@3Q?zQ?!&6|&?}O2Q?{Q?~!#XTM!#t$0!#XT7OB!&v7%@!&6K$!#|>0_O!#~C0cp!&3^%@4O1S@5O2S@6O2S@7O2S@8Q2`Q@7!#H&/!#Q<$@9O2S@:!#}G4!t/,!{6/c!#8L'I!#4i&O2S@;!wn%@;Q@!,}i$@<Q>AQ@8Q@:!s|,!#sG0_O1O1S@=!#sG:!t92S@>O1S@?O2S@@O2S@A!tB&A!#}?:I!t/%BO2S@C!#G:K@7Q@A!#tMe_O1Q@!%ea&@=!#tM-!sA%O3eQ@6Q@@!#tMk@5Q@?!#IEQ@4Q@>!~UK!#fu'>yp!$R#3!#tM&S@D!#|&?>M!w&&@DQ@9Q@!%fK&!wj$!vB%!s=$!#{b&6O4Q@!'$M&!#{;'`!{f2dp!&9+%@EO1S@FO2S@GO2S@!#5B&F!#{~3`!{H8!%g>+J!#90%@IO!#|%+!sm$S@JQ!#|%I@H!{`5`!zW%K!{`;!tQ2S@LO1S@MO2S@NO!#|%f`O1Q@K!w>'K!zZ/!sA%!zZ$GQ@N!zZmFQ@M!zZSEQ@L!zZK!%kn'!%k_$!$W'0OBS@O!#|+/F!wx2!xK+1S@!$SD&@P!#|+1FO1Q@P!#|+$!zU$!+'8,K!%lQ$!#l/&!'[Z$!%lS%@Q!#l3;!$Vl0!%lR1;O4Q@!'-E3LffO3S@!'-B5!&=@$ff!zb%SO1S@TQ2eQ@RQ@!'-?F!#mh0!$^N0O3f=O4Q@T!#gk+Mfg!#gh-!'19$!'Qx%@U!#ge;!#lp0!'&r-!$hU%@UQ!'/3+NfeQ5<!#>F'eO1Q5=O2S@V!#=t8!v`-Q5<Q5!#7%&5=O2!+|A%@V!#ov'ff!#?Z,@W!#zr+`fjO2S@X!#ew%!s5&YO2S@Z!#p>,!v=$!#?c+@[!s=%Q@XO1S@\!s1$YO1S@]O2S@^O2S@!,G~8Q@WQ@!,InJ!w`/!#pP8@ZQ@!'-[K@XQ@\!{Z'\O2Q@YQ@!'-c&@!'-c&NO4Q@!'-c0afkO2S@`!xv,Q@`O1S@a!xw-!'-`9@`Q@!'-`&@aO2!xv2SO4Q@b!#qJ'fh!wa,!&Bv$@c!#k^%bp+01_flO3S@dO2S@e!#{--hO!$jN&@cO1S@f!s1$dO1S@gO2S@hO3S@i!|&B!#y1-Q@eQ@!'-XJQ@cQ@!,+{&@fO2Q@dQ@!'XL&@g!vy&XO4Q@!,'n%f!~u$!#~q'fm!#8['!#~p$@j!vn8fm!sS+!#q6%fm!sV%k!sb$!sj,!#qW/!sz&l!#z4$Q@j!#qQ0fn!#qN2!,GP$S@m!#qKJfn!s\&!tg,!si&nO<fbO4Q@mQ!',Q$!'&/$!'$e$!&}n$!&|V$!&{<2!&{&29CQ!&zS$!y#%!+D\$fxO3S@!$`e/@!$`e+!&zi$fyO2S@!$``/@p!sJ'6A!s>+6E!$_S,21f{O2S@q!s]0qO!$`F-22!x3&S@!$a?/@rO!$_R-f}O2S@!%m[-Q@s!sH0Q<>O2S@!$aZ/@tO!$`?2eO2S@!$a[/@uO!$_R+!#cZ'f}O1Q=|!s=&hO1Q<!$d[%2!+|c-!s6&O2S@v!sR&EO1Q?c!#r+2F!|l'!w9$!#5a-O2S@wO2!#r6/!s7$!#r6-@wO2S@xQ@w!#r6,@w!#r6-@x!#r6'!#r32G!tK/lO!#YH22[!t|3!,@e+!|%&y!to3y!to3!y7$zQ@y!to/y!to0z!to<!#^i/!tb'!#g\-!#pr-LO!$ca%5@Q!#po4!$$o$@{!$cXCO!&KoMOO!#pl3!ta/23!ta'9I!ta5!+9I%!t^B26!t^B!+3G/!+2M/!s%%!%=r$==!%T};<s!%T_$@|!'$m:!%U=&<rO1S@!}%$~Q<t!'$Y5!%>l8!$[O64!s6&9Wf4!'$\/!'$GO!#kzy9XQ4>O3SA0!#kgH!%Uh&9!&4x$A1Q77Q!sc+!#kwYA0!#kw0!%?iH!v0}!%<p%>Q73O3SA2O3SA3!v>ID!v-$3!v-b3!v-1!tAF!sS+!vXG!$bGD!%C8D!$bi]XO!$binX!#o#3!#q]?!xI$A2Q4DO3!t\18!#o^[!-ma$l!#4>2!%X[30O2SA!%AI+3QA4!#8z,A4!%BD-!sc23Q2rf!#;z0A5!sp+2QA5!sp/5!#9l,f2!#9k+!%YX0!sf,4!'-x$!%Y^/7!#:U'2rQ2rf6!#L&,A6f7O2f8!%CQE!#7T&!'/R:lf0Q=4!%C+'QO1f9!#8^,8f:fKfQfYfZO;!wK$!#s;$!#s/5i3<!%Yn%!&Uf$<i3=!s7&!sN%=i3>3z!&[a$3>i3?3H!s3&?i3@3z!,8&$3@i3A3H!s3&Ai3B!,^;$!#qy$!#sk$!#t1~!#t1~!#t1'i3C4Hu!,\y$3CO4Q!#nm$1!#oH,I!#oH$c!s5,O2SA7O2fcO3g01GKSA8!#LD$p-!#=k&1Dg01HFSA9!s=%!#M:&g01Hm!%KC$p-0g01IKO4O4!sV%Ii!sm$Dg01Jc!s1+KYSA:O3O3!#lz/d!t]&!#^+$A;O2SA<!%:j&!sB/O2SA=g01LA!sx+M4SA>!s4,j!s1%Q!t4&A=O4Q=V!sr,H!su,Q!t7%?O2QA8Q10!#O^%!ur$B112!-Fy'1O1O1SA@Q!uw$!s%$!#P3&!s-%O4SAAQ1Ig01N_!sp7!#u]%AB!si$!t86A@QAAO4SACQA>QABQACg01OLSAD!sV9AQAD!t[1g01PC!t]&!#z%$IO4!ul$g01Q2!sm'!s8$O2fdQA?g01Q^!si1RI!t;%A?fdf0O6O;O;i3D5lemmapB013Df0g01S8p!&L+$!ym+A7O3O!+BK$sQ1D!xO,?sO2!wG&X!#vX-O2Q;<O!,=U&!sG%!sw-O!,>{%Q?nQA<f0O2Q=VO!,=o'!t-$PQ:!x2$Eg01TXp!&|M,O6!tR0A7O2QAEO2Q;A!#xI/EQA;O1SAFQ@EO3SAG!#5u+!#g;2=d!z?%H!#62-IQ@I!#wqDAFQAI!#w=@QA;QAH!#csU!{7-=d!#xID!#dF1<OBO<Q@EQ@IQ@O!#wR%!w:&!w%&1HQ:A!#S8%!&}2'A!s'$KO2SALO2SAM!wc$Q2^!#wK%A<O1SANQ>2Q!%gQ%B!s=$JO1SAOO2SAPO2SAQO2SAR!%D@$A!-'w9AMQA!$d/9!#wD0Q@3QA<QA!'nv&ANO2QALQAQ!sdK1P!#h|%AKQAP!#[&J!'#R$:DQAJQA!$nQ&AOO2OBOBOB!%Fz%=[!#wu%A!-,b$Nfa!#5[/ep!'#R%ATO2SA!,+X&!-fX-AVO2SA!,i|+a!#{Z'AUO1SAX!#Rm+G!#Rm-SAYO2SAZO2SA[!#dd8!$^7-AWQAZ!w7LUQA!%IO&A!x5$\QAVQAY!#{SM!'$v1!#cW6SA]OB!%Va%A[!#{V5bO!#rn0fp!&Wl%A^O1SA_O2SA`O2SAaO2SAbQ2`QAa!#Rl/!'$2$AcO2SAdO2!t/=!~w/!+f='!se%!s$%SA!#ly%AeQAc!s8%fQ>AQAbQAd!s|,!#rt0b!#9]$g!#rt:!t92SAhO1SAiO2SAjO2SAk!tB&k!#{V:L!$yo%Al!#{SKAaQAk!#swebO1QA!#c}&AgO!#sw,!sA%O3eQA`QAj!#swkA_QAi!#swQA^QAh!#7&J!#kJ,p!#pJ3!#{S'Am!#{SB!w&%AmQAcQAl!vB'l!vB+!s=$!#{S&9O4QAf!#{S2c!{c2gp!%Ps%AnO1SAoO2SApO2SAq!ts&I!#{S3c!{E8g!z2+M!{E/r!sm/SAs!#{SJAq!{]5c!{]%t!{];!tQ2SAuO1SAvO2SAwO2SAx!z]fcO1QA!,jW&At!z]/!sA%!z]$pQAw!z]moQAv!z]SnQAu!z]K!#p],p!#vs3!z],y!x9,Q@!%'p&@!%'p-!sD,!#{?$!zA$s!#{?+N!'z>$!#{?&!+S;$!'z=%Az!#{?;!$dw0!'z;5Az!#{?2OfiO3SA{O!'P?9fi!zN%|O1SA}Q2eQA{QA|!#{?E!#d@,Q7k!$k50O3f@O4QA}!#{?+Pfj!#{?-!+$r$!'wA%A~!#{?;!+$o0!'x'+8s!,xp%A~!ui3_p+!,4c$B0!ul5!%%Y+!%ja$B1O1SB2Q2eQB0QB!+DfF_!sq-6Xp!,'w16N!$y3&XO4QB2!#@G%!+OF%flO2SB3!#?u'!+OC%B3O1SB4O2SB5!#?S8!#vL-B3QB!,5B&B4O2O<fLO4QB!%ni$DQ!+#q/fmO2SB6!#Ec%!s5&7O2SB8!wV%!+#W'B6O1SB9!s1$7O1SB:O2SB;O2SB!,5P9!+#W$8nQB8QB!$jWKB6QB!$wu&B9O2QB7QB!$j_&B!$j_&QO4QB!#H&&:S!yT':T!yM,B!'s]8Q:S!sM$!sv$:TO2SB>!yO2VO4QB=!#{p+k!vO,efoO2SB?Q;nO2SB@!#{_-k!#pL&QB?O1SBAQ;pO2SBBO3SBC!#{WBk!si'!#w{'!$`r$BDQB@QBB!v^L?QBA!vM'AO2SBEQ;nQ;!$zZ&;p!va&[O4QB!%sb$Dfp!uS$!#{i'p!{n+!$0=$BF!#{i8p!sS+!u''pO1!'1W$e!sg,!sD+!sw+!-#L%BF!#{c1q!#{c3q!tN%G!#{cKq!s\&!ta,!si&H!,}P%BG!#6h+T!#x?+XO2SBI!#6v-!$q6$QBIO1SBJO2SBK!#6z;!'|L1BIQBJ!wK'J!uf$wO4QB!'IL%!,Q&'!#KP+BLQ1HQ;|!}@&!&k%'BMO2SB!$v\%!#KS'U!#KS/BOQ2rQ;~!t|$MO1SBPO2SBQO2SBR!vW9BLQBO!#JoM!$q{0!$/H8BNQB!+cfK;|!u#$!zQ%~O2QBMQB!$85&B!%dS&|O4QB!+cc&=wp!+-`$Q2^Q=x!t`&!%0c$B!#RI9=w!sP$!s|$=xO2SBTp!%1X1>`!+S}+B!-W<+p!%29$!~W'!$rn'BUQ89O2SBV!$ye1W!~],UO1SBWQ8:O2SBXO3SBY!#90E!%3O0QBVQBX!~TLUQB!&z^&BWO2SBZQ89Q8!#67&8!#67%p!+U1%B!%74,\!uV$!#<m-!&\G+!#42%!%7:<!+AX4k!sa,!~W0!sq$!+U++B[!~Z1p!%+p+!~],p!%+q'B\!~`Kp!%+x5p+!,8H$B\!$&[%lO1Q!,1j'!s3+!'rS%!si$np+01`O3SB]O!$+4,B!,ko$!sR+!u-$nf{O3SB^!sO0^O!$/A-22f|O2SB!%eW-QB!%eU&Q6!'RV+6U!$-u-4f~O2SB`!s]0`!s]+!tj,6`!s9%4!,5X+4n!$-v-=}O2SB!-TV-QBaO!$-v2hO2SB!+V@-QBb!sK0!%d`%D!#^d%i!xD$2SB!-%e-QB!-%c&p!+\E%<!'V6&!,5J1!&E'$!w[62<!sO12<!sO-I!sk2!#cc$!$,r1J!yX+!-'&$Bd!#s61!s7$!}x%!#N`$BdO2SBeQBd!#s+,Bd!$,r-Be!$,r;!+yj'20!t>%fO2SBgQ!$/\4!%t<%!sS%1O!#t^0Bh!tu3h!tu3!wj$iQBh!tu/h!tu0i!tu<M!tK/2O!$1Z5!$|q$2!$-#$>3Q!$-#,!#vt$!$,w:f5!$/OD!,g#$!$/G:!+j1%Bj!$|e2!-M^'!$0?1!%tT$Bk!${01Bl!$1?5S!${05Bm!$1B;SO!$1B3SBn!$1E/7!tL%oQ5DQ@v!tm529!sG%p!tm3q!$1N5:!tm7r!tm;2:!t%%s!tp3t!$1f8!$134@}O1SBuO2SBvQ<u!$1bBBuO1SBwO2!&`C2BvO3Q@|O3SBx!sk4Bx!s|8Bv!$2M:O!+4+H!$2T+9W!+3z0!sE28GO4!$2o0!$w]~!$w]F<!',#$By!+4a/6~Q9!'fK$Bz!,<E%SB{O!$wuL!sS+!$/tYB{!$/tN>!$/tS!vuzByQBzO3SB|!$1}MB!&dSaB|!$6HV!$0@@3Q4<QBz!$0u3!sr]y!srJ!$3jVBz!vf$y!$3jhBzQ4B!u#7!$7e?2Q!+jY-!$3_~!$2z+2!#=B0}!$2:'0QB}!#<}-}!$2z-0!#<|,!s{14f3O2SB~!sQ+2QB~!sn/~!$4\$5!sc$=1Q!+;M'6!'bU$!$3S,7!/I-$3!v;$!sE$!$31=!$3=L!t=%9!u9$!#;a%U!#@y':O1f9f7f8f:fLfRfZf[!$3G-!%#J5<p!$3'%E!$3<%!sC%Ei3F3z!'gf$3Fi3G3H!s3&G!s+$>!s+$?i3H!$3-$!$3>$!xR$!$34~!$34~!$342!s+$Ci3I6Hmon!-iV$3IO4QAG!$'Y&EQ:cfe!#HI%!&;G$C0O1SC!#P1$!$&`$OQ1Pf0O2!$#T&!#{V&f!s^&!#vV%SC2!-&h+!$'G+@2!s[,C0O2SC3O2SC4!st&!s4%5!#RZ'!$#u$1SQC3O1SC6O2SC7QC7!$'IDC4QC7!$#-SC3QC!+++&!t<%8OBSC9QC5QC7QC9!$&P-C3!$&P,EQ3jO2SC:O2SC;O2SC<Q>!$^e%>2QC6!$&9,HQ3kO2SC=O2SC>O2SC?!%[v$C!+'c9C<QC?!uCK!u:%C8QC;QC>!uyU:QC=!#UoJ!+#\$:LQ3jQ3!+;D&3k!$&%'!%^P$>m!%gd$QC!%nn$Nfb!$1a,^O2SCA!#]K%H!#]K,CBO2SCC!#h~'b!$%u'CAO1SCDQ?vO2SCEO2SC!/7p9!%$G-CCQCE!vdLAQC!,r`&CDO2QCBQ?v!#]jM!'Xb1!$~08SCG!+Ah%C!#c3$!$$R&AqO2SCHQ2`QAq!#JW/!#vT$CIO2SCJO!$%,,Ar!vH%ArQC!/ml$CKQ>AQCHQC!%P\&A!,;m%Ax!$#[:MO1O1SCLO2SCMO!$#^KqQAxQAy!#|&C!sN&QCIQC!+yw&!t6$!~N%!s=$!#|&&:O4QC!,Gg&!#{?'dO!#|&0hp!&L<%CNO1SCOO2SCPO2SC!#TX,!#|&1!si,!#|&-!%aM+NO!#|&+CR!sm/SCSQ!#|&ICQ!#|&4d!v{%T!#|&:!tQ2SCUO1SCVO2SCWO2SCX!#|&edO1QC!#n`&CT!#|&-!sA%O3eQCPQCW!#|&kCOQCV!#|&QCNQCU!#|&J!%f$1!%`B1!#|&&CY!x9,!{_5J!wb%!,ub&CZ!#|A1JO1QCZ!#|A$!zX$S!#lW+O!%fr$!#lI&!#z|,2SC[!#lE;!#zd>f?O4QC!%su3PfjO3SC\O!#yS3!#zs,3SC]O1SC^Q2eQC\QC]!#gFE!#{3>O3fAO4QC^!#fU+Qf!#fR/!&Ot$!#s[%C!/>I<Q!sV-7y!#tE+BD!'oE$QC_!ui3`p+01_O3SC`!ul5`!|@+_!uo%aO1SCb!uo$`QCa!uoF`!sq-6\p!,#m5!#|A$YO4QC!,La&i!#A?%mO2SCc!#:A'!+Zi$QCcO1SCdO2SCe!#:68!xZ-QCcQC!'bJ&CdO2!/L?%C!,wZ'Hfj!#;]-fQ1HQ:!'j8&!+95$CgO2SC!%vH/j!#_d-SCiQ2r!#z`$QCgO1SCjO2SCkO2SC!%vH9CfQC!%vHK!yF-!#qv8ChQC!%vHK!#|4$B>QCgQC!%vQ&C!+|d&RO4QC!%v:&B?!zH'BA!zA-!$t^9!#z^$BE!z82WO4QCm!#qT'f!,O/,!'cY$CnQ=!s-$o!#}&-l!#ct&QCnO1SCpQ=qO2SCqO3SCr!z:Bfl!si'!#yB'!,x<$CsQCoQC!+TOJQCnQC!#|n&C!ts$tQ=pQ=!+~l&=q!vV&\O4QC!+%5%fqp!,I--!#zr$!{\$!&d5$C!+V98!#{G+BHp!,Hk5faO4QCu!#q30fr!#q02f!'g7$Cv!#q,Jfr!s\&!vK,!si&wO<ffO4QCv!#76+U!#n0+YO2SC!,Us/!#Pm$QCxO1SCyO2SC!$4c<!#z71CxQC!,Ui&C!,Ui$xO4QCz!}`+p!#xM$!}c,{Q1HQ=w!%lP&p!&Yn%C|O2SC}O!#|g0V!}i1~Q2r!#z%$QC|O1SD0O2SD1O2SD2!}i:{QC!%E,N!#zH0!}o:}QD1!zJK!#{X$BTQC|QD0!vI&D0!z?&}O4QD2!}o'Up!'lq$!}r$!#z=,O2SD!,$z9!#z#$B!-xr$!sX,Q85!#w+$CO4QD!,$r0X!~%,lp!&]B%D4!$~y%l!w[+\O3SD5O2SD6!#|h1X!~C+D4O1SD7!s1$5O1SD8O2SD9O3SD:!#9_E!,Pb-87QD6QD!++NKD4QD!&pJ&D7O2SD;QD5QD!++Q&D8!#|p+HO4QD:Q2aQ5|Q5}Q6!,j1$!-Gg+!#{\/^O!#{\5!++c$D<!}UKp!$9?5p+01RO4QD<!#vV%!-/c-p!$}''D=!sE-!s3$!#{B-op+01aO3SD!-|P/D>O!#{n/2!sR$f|O3SD?!sO0?O!#{n/3f}O2SD@!sJ0@!sJ1!-;^'DA!sM0A!sM+Ip!-:@&@O2SD!#yl-QDB!sM16p!#6f$SDC!sM0CO!#{c2BO2SDD!sK0DO!#{c5Cp!#|8$O2SDE!sU0E!sz4iO2SDF!sK0F!sz7E!#Z\%!'0I%SDG!sZ0GO!#{e+!,Wo'p!&S~%!xB/C!sO-!x?+p+02=!sO12=!sO-J!sk2JO!#|_+Bf!#zO2f!#y~+gQBf!#cU-f!#zD/g!#zD;!+WH'2!$S$$DHO2SDIQ!%'5=O!tb$5DQ3uQ!#xw4QO!%%RE1R!%%RA!#y_/!%&{26!tO'!vd/7O!#zW7!%1C$!%'2C9!t^Cp!t^2!'scA!#jn=g01V4SDJQ2[Q<N!%$=$DKQ77QDK!#k^'!#ju>!#6X%!#aJ&f0O2SDLQDLO!-&D$;!/+A,!{:&T!{:%!#{m$O2O1O!-/H$!$t';!s+$!#gh%p!#g=,p!#g3~!#g3~!#g3Ap!#g%&!#fY,QC1O2QC5O3eQAT!&gL+!sJ0@E!#f~'A<!,&,$XQ11QC5!sJ$DQ?nf0QCBO2Q>o!$l2&Q7>!sA%QC5QAVO2SDM!#dQ/7QAYO2SDNQ>jO!#@o9DMQDN!#`RK!#f3%!$c#%A]!#bp/!#>d'QAUQ!#hB,AXQC7O3SD!,W;B!$d:%A\!#gD,f0O4QD!/o#&?nQC!#jG'!#?l&!/9D'DPQ5:O2SDQO2SDRO2SDS!vN$Q!$ju'C2O1SDT!#gb+1SQDPO1SDUQ5;O2SD!vf$WO2SDX!&C?$D!,S78QDSQDX!vXL2QD!#[j&DTO2QDRQDW!#grSDQQD!-R%KDPQD!&PV&DUO2Q5:Q5!-]2&5;!#gz+oQ>pQ>r!--g%D!$>j$Nfc!#gz,nO2SDZQ;!vs$[!#TM'c!#gh'DZO1SD\Q;!v^$]O2SD^!#TX8!%]Z,QD[QD]!u|KDZQD!%M<&D\O2SD_!+>]%;\OB!/VK%D!#YI$!#fB&C!xy$`Q2`QCQQ@{O2SDa!#fc-CR!uC%CR!sD$O2SDbQ>AQD`QDa!sJ'X!sJ&X!#fc:N!$g@%DcO!#f`JCQQCXQCY!#f`B!sN'Q@{QD!&OI&!t6$!|l%!s=$!#f`&;O4QD!%Ns&!#eu'e!#f`1i!#<n$2SDdO1SDeO2SDfO2SD!-PG&K!#f`3e!#f`7!,6#+!%@X%O!%`6+!sj$SDhQ!#f]IDg!#f]4eO1O1SDi!#f]:!tN2SDjO1SDkO2SDlO!%`6feO1QD!,Vw&Di!#fZ-!sA%O3eQDfQDl!#fZkDeQDk!#fZQDdQDj!#fZJ!#^h,p!#db3O!&]90K!wu2!xH+1SDm!v5'm!#fW1KO1QDm!#fW$!zO$!-,/,!$a/%!#V9&!$a//Dn!#V5;!$a/?@O4QDn!t2$!#cl,QfkO3SDoO!#ci3!#e1,3SDpO1SDqQ2eQDoQDp!#Q,E!#eI>O3fBO4QD!&U'$Dp+01RflO!#fW,R!tL%!#]0$Dr!#9R7p!'5s3!#]r+Cs!'FL%Dr!ui3ap!$L2%Ds!ul5a!|:+`!uo%tO1SDu!uo$sQDt!uoF!-`R-6dp!'9,5!#fW$ZO4QD!#]I$!,_k'fnO2SDv!#90'!,_h%DvO1SDwO2SDx!#8}8!#d6-DvQD!,3=&DwO2!%^S%Dx!#[u'fk!#[r,DyQ1HQB?!#[r%!$`[$DzO2SD{!#[o,f!%S>/SD|Q2r!#d&$QDzO1SD}O2SD~O2SE0!#>I9yQD|!#fWJ!yF-!#[f8D{QD!,3^K!#eV&QDzQD!%{X&D}!&Yo+QE!&V;&Cn!zH'Cp!zA,E!,3M8!#d3%Ct!z82XO4QE1!#Cq'f!,;|,!'<#$E!/G#&!yI$dfqO3SE3O2SE4!#fh-mO!#[K&E2O1SE5!s1$3O1SE6O2SE7O3SE8!zSB!%_Z+@kQE4QE7!vUKE2QE!-x\&E5O2SE9QE3QE!$-&&E6!v`&]O4QE8!v`%fr!uN$!~+'!#dl$!{f$!%e@$E!+cM8!#eA+Cw!sS$!s[,Q6h!%_j%E:!#\80fs!#\52!+Ke%E;Q!#\2Ifs!s\&!#fa+!si$!,5X%E;!#7=+V!#X/+ZO2SE<!#7K-V!w=%E<O1SE=O2SE>!#7O;!#d-1E<QE!%ln&E!%ln$yO4QE!&V?'Hp!#bW$!}j+E?!}j$UQ?LO2SE@O!#fO0W!}a0EA!}a$WQ?NO2SEBO2SE!,3V9E?QEA!#fGM!$`+1!}_8E@QE!$koL!#e@%Q?LQ?!%5x&?N!&[$+QE!$kd%QD4p!$hp$Q2^QD!#<e&!+Qm$ED!#4194QD7QD;p!#dF3!&ZY'QED!}n+p!%>&$HQ?SQ9!vV$E!#e|1!/6Y%?UQ9DO2SEFO3SEG!#8tE!/4z1EEQE!-}}K?SQ?!#Ky&?UO2SEHQ9BQ9!$2W&9D!#el+IO4QEG!#<V+^p!-m'$!#<Y+!'+X+!#dH$EI!#<\;!#eB0!sY$!sa,!|N+!sq+!,fO'QE!+gN1p!,e3$!}q1p!'Ga&SEJ!}tKp!#{~5p+!-T\$EJ!#`w%!';t'!s30!#fB,!$cc$bO3SEK!#aK,QEKO1!#fn-3!sR$f}O3SEL!sO0LO!#fJ0f~O2SE!/dp-QEM!sJ1!-ya'EN!sM0NO!#fG4AO2SE!,8@/EO!sM17p!'H;%E!09l-QEPO!#er2CO2SE!,8`/EQO!#er5!yE$iO2O2SE!,8k/ER!sz4jO2SE!,8Y/ES!sz7F!#fn%!$im$2SE!0?m-QE!/zv$!wn%!%ld-1!#hm-!s6&!sO+!xL/2>!sO12>!sO-K!sk2!xK%!#fn$DH!#fn1!s7$!~H%DIQDH!#fn,DH!#fn-DI!$b4?!tU%!,'&%Q!#fh1BjQBlQBmQBnQBoQBqQBrQBt!'v$2!s%;!-sp%1VWSEU!$\3$g01WCSEVQ2[!$]%-g01WlSEW!s_$tg01XMSEX!sE$x!s+$y!-p>+O2SEYQ2tQEYO4O3SEZQ6vO3Q!s{$g01XnSE!tM$4OO2SE\!%iN$E]O3!,l%0!s%$BwO1SE^O1O1SE_O1SE`O2SEaO3!$^p/EY!t,%Q6v!sk&E^O2!,kN$!sG'6v!$^I%!ub'!t`+YW!u@,!#;='O2SEb!t31ZQ9S!u?'QE\Q8EO3SEc!s{%!s;'9S!t31!to29R!to'_!to'!tZ,QE\!sM,!so&!sE2!+BY$!sz%!u,$<zQ!wP/!vs%d!wF$!s=$!s2%!uS&_O2!%S=$SEeQ9R!$aT'!$az'!xh/!tB+@~!tB,e!tP$!wr5E`!xj$1SEfO2SEg!uO;EbQEa!un=!s|+E!0J3$!sR?EaQBv!sE5!{D%sQ7!-}~$!s<%<s!sq1!w\2<s!v+&!t83!zx$!s:&c!s/']!tX-g!vb'!s$/Q6|!#ZF'!-FlA!s+%}Q2[f7O2SEhf4!s5&:O2O4!-G$1!s[58O2SEif5!s;0;O2f;!%qf1!sF/9O2f6!sF/!$f?~!$f?H!$e~%Ej!$f9+7!$rQ$EkO3SEl!$bhG!%r2$!sS+O7SEm!trXEl!$bk/SEn!+3>:=O6!$c-F!/$;b;!,FBN!srG!%n;5!$dD[Ek!vF+o!sua!+2^&73O3SEpQ4<!s:&?l!y/-!~8$O3SEq!u:nj!u:+r!su`9X!u+$1!$gO}Ek!{M$!u$'O6SEs!u&`EkQ4B!uy/t!vpa1Q4BQ!#{}%{QEp!,}ih!sw%4>!t$'NQEqO3O3!{5m!&h5$!#}r,!srB!'g;9!#308>O6!}OBDQ4BQ!/30'!$kzJ!v+%DK!w-$!v&0!$l,-!s$3!$l=Ww!s+$xi3J4__x7pB013Ji3K4__x8!s4$Ki3L4__x9!s4$Li3M5__x10!s5$Mi3N!s5$1!s5$N!st$lp!+=57!s%;!$lZ19!#;H$u!#Gv&f:QEu!#H;,Eu!$lZ$;O2O2Q=2Q>3Q=!#PG-f<!#PV$A6Q2rf;!16M$!sF/?!s5$f9f;!t2+@fA!$m=1AfBO2Q2`f>Q>2f?!sq$!#Dz-!sy%>2f;!#{['!sZ%O2O2f!&XE'fA!$+V%!$$,$1AfI!s{$!15;$!si%!sH&>O2Q2rf?!t4/f@!$/c0!s+n!$o5<!-'x%pB113J!s+$K!s+$L!s+$M!s+$N!$o_$p!+@U&6i!%|#-!$o`/Q1!$OI%2J!s8%!&jl$!#Q]%!s:2!#P%,U!s@'2!#Uc'QO1QBs!sc11U!/8d,6!sm6!$0L%:!w~&1f8f<f=fCfJfNfPfSfXfYf\f]f^fpO!$/&$!$0h~!$0h~!$0hyi3O5Hpow!sM%OO4QAU!/4&$DQAW!$/b%!#jJ$C!$+g'CE!$+6$E!$M29!$i<$CG!$%~-0O4QEv!#_T'QDZ!$qT2g!#V-%!%`e%SEwO2SEx!#_k'D\Q!$pz'EwO1SEyO2SEzO3SE{!#_lA!$%`%D_QExQEz!$,<SEwQE!$Ml&Ey!#c$%2O4QE!'G@&!%pF-h!u@&!$e{%SE|!ub&=cO2SE}O2SE~!#m9%^fhO2SF0!#38'1SQE|O1SF!'hl$OQ=fO2SF2O2SF3Q1SQF0O1SF4O2SF5!#fX9~QF3!uZKE|QF!#`^&F1O2QE}QF2!v@T!+4l$=hOBOBQF0QF!%Y8&F!%Y8$4O4QF!+H{%fe!vM,DdO2SF6!#in%K!#in,F7O2SF8!#k>&fe!$0$'F6O1SF9!#iz+KO!#iz-F:O2SF;O2SF<!#v@8!&YG-F8QF;!ueKF6QF!%YR&F9O2QF7QF:!#jcM!,C@1!#jc6!yr$7O4QF!$8N$!%rR0fO!$-80jp+!/3q$F=O1SF>O2SF?O2SF@O2SFAQ2`QF@!$D7/!%>`$FBO2SFCO2!t/=!$-V-j!#7O'P!#;k&O2SF!1-7%FDQFB!s8%EQ>AQFAQFC!s|,!$-A0fO1O1SFF!$-A:!t92SFGO1SFHO2SFIO2SFJ!tB&J!$3A:P!#]p%FKO!$3AJF@QFJ!$/DefO1QFF!y7'F!$/D-!sA%O3eQF?QFI!$/DkF>QFH!$/DQF=QFG!$/DJ!$#U,p!$,O3!$nx'FL!$6uB!w&%FLQFBQF!&kp&F!&kp+!s=$!$6u&=O4QF!,WM$!sC$!zZ%g!{c2kp+01QO2SFMO1SFNO2SFOO2SFP!#el+!$6u1g!{E8k!#?n-O!$6u0!sj$SFQQ!$6uIFP!{Z5g!{Z%R!{Z;!tN2SFSO1SFTO2SFUO!$6ufgO1QF!+O%&FR!zW/!sA%!zW$OQFU!zWmNQFT!zWSMQFS!zWK!$+e,p!$3K3!$6u1MO1QC!+U5&CL!$6^1!sD%!$6^$!z8$Q!#~G+!$3s%!#~9&!$3s/FV!#~5;!$3s?BO4QF!&kx$!$3s,SfmO3SFWO!,jJ9fm!zH%XO1SFYQ2eQFWQFX!#ywES!sn-3a!$+R-O<O3fDO4QF!%]f,T!&dR&!s\%!%fE$!&ci%FZ!#y$;!%fA0!&dS+@n!1Ak%FZ!ui3cp!#w2%F[!ul5!'%d+!-|q$F\O1SF]!uo$[QF\!uoF!'Y{-??p!&g\1@l!$6^&\O4QF!+R7%flQ:U!#?\'lO1Q:VO2SF!$HK9!xH-Q:UQ:!/I/&:VO2!+US%F^!$'c'fm!#@p-_Q1HQE2Q=rO2SF!+KB%!$6@$m!#@a0aQ2rQE5Q=sO2SFbO2SFc!#D'8F_QF!/G6J!$2L/!$'W7F`QFb!$2aPE9Q=rQ=!,_I&=!-Fo&UO4QF!/s?%Q;x!yz';z!ys-d!uJ9;x!sM$!sv$;zO!yr3ZO4QFd!#Jz'foQ1HQ=uQ?EO2SF!&pJ/oO1Q2rQ=vQ?GO2SFfO3SFg!y`Bfo!sa'!$%,&!0bT$QFeQF!+TaK=uQ=!'l6&=vO2Q?EQ?!+%<&?G!vD&_O4QF!+Tf%ftp!#},$!}B%f!$%q+!%'>$Fh!vM8!01k+68!sS$!s[,Q5x!1EX%Fh!$'+0!00h&!$5t,!,];$F!,`QK!00d+6>!1E;%Fi!#6G+XQ=z!#6H-XO1Q={O2SF!/L0<!$nN1=zQ=!0ny&={!|n${O4QF!/Kv0!-Q:-Fk!$1I%8<O2SFl!|q-p!$1I&!|t,m!$1V%8=O2SFnO2SFo!|t:kQFm!#InM!$1y1!|z9lQFn!$26PEHQ8<Q8!$8_&8=!$2'+AO4QF!0y;&61p!+bU+6!'K~&!+bQ$Fp!uY9!07Y$69p+!-q38FO4QFp!}++p!-@V$HQ6:!$@=%op!'eC&_O3SFqO2SFr!$5j1!|o$rQ6;Q1SQFqO1SFsO2SFtO3SFu!#80E!so/8UQFrQF!-TWK!08h$6=QFqQF!#4^&Fs!vb,KO4QFu!#;_+`!uM$!#;b-!%1S+!%jB$F!-&1<!%1;4o!sa,!#3`'!sq+!tP%PO4QFv!}a1p!,d$$!}d1p!,Jn'Fw!}gKp!$KH3!tC%UO4QF!+[k%20O!$040!#x7$Fx!sE-!s3$!$5M%4p!$uB&dO3SF!+YM/F!+YM+!sR$5!sR+@O3SF!+YT/FzO!$5X/!$51'F!+X[-QF{!sM1!$51'F|!sM0|O!$5X/8p!$53%F}!sM0}!sM'9!%s6+9a!s9%5!$4b/5!$4b8p!%xX$O2SF~!t$0~O!$5^2lO2SG!v|/QG0!sz7!&Z~&!'gw%SG1!sZ01O!$4d+jO1Q:X!s3&F!x#11F!sO,!w|,p+02@!xP2@!sx-MO1Q5@!%q62!/gl'!&vN$SG!%Z72!s7$!~F%!#M}$G!u0$3QG2!#l^,G2!$5s-G3!$5s;!-dk'!-z[$O!&yl?!$9h$5DQ5!t\'!#XL-T!sg%!#jP-!$u]5U!&yiMU!sx2!$ul29!t^'!w&/:!s;$!$ul4;!tmG2<!tmM!%xE$O!&z/2!#qu>!%n%4!s/%9TQ!-{67!$/S=!%m]&8Q9VO4f8Q9W!$/B4!s+$Ehf8!'fk/!s=&i!s=/!0,a-}Q2[f5O2!sF1O!$/CZ!$,R<!$+}<:!$+}H!$+[F!$%e&?!%=r$G4!#ztI!$'JD!$%Xd!-}H+\QG4!#~]K!$$uD!$$Ha!,9r$!#|@$71QA2O3SG5!$#AfG5Q4<!+[D5!xv:;O6!#}JppB013J!s+$K!s8$!#|fH!#|]15f4O2SG6!#zO'7QG6!#6}-6!#|]$8O!#|4&_f7O2Q9^!s3$!#|A%!%j1'!,:y$7f:!/#V,9f:!#|K1:f!'XG$f8Q>2f9!sY$!#|K7:Q2rf8!#{X/;O2fB!#{<~!#{<0!#{&,1V!#{&&!#@%%Lp+02Ip+01W!/#v%p!+F'-2<!#Eb%I!sS'1W!#{/6W!sR%!#{/-!-F6'28O1f8fFfJfPfR!#zI%_O!#y7$!#zE~!#zE~!#zEy!s+$Oi3P7Hchain!sU%Pi3Q6!s7%!s6$Qi3R4Hpow!s4$Ri3S5Hmon!t0%!tT$3Si3T3Hub!s3$!ta%s!s2,3Ti3U4Hfir!s4$Ui3V2Hd!s2$!u%$3U!s>'W3Hlt!s3$Wi3X5Hn!/&8%3Xf0O1i3Y1si3Z1en200113Y00021113Z1112[!s_$!+f-$]!s+$^i3[3HZ!&~O$[!~Q$0p+01Cf1f0O7!s7/UfzO7i3\3Hc!+[G$!08T$_!03w6!'mN+2s!s+$`!sLHa!sLHb!sLHc!sL+1!sL>d!sLHe!sLCi3]2v!v4%]!sR7!07#&!sx+f!sL=i3^2H!}1%^i3_3Hc!$4w$_i3`4Hv1b!s4$!voDi3a5Hv1hi!sU$!vxDi3b5Hv1lo!sU$!w%Di3c4Hv1e!sT$c!sTEd3Hm!u=%!w8Di3e3Ha!sS%!w?Ff3Hn!sS%f!sSEg2v!sR%g!wlCi3h2l!sR%h!wr?i2H!|K%i!%72%!''Y$2Q1=Q1<O!0wa$2Q1<!sE'n0112q00020100f0!%<#%0!s+$qi3j3Hn!vu%j!s+$^!s+$ii3k2HV!s2$!0>#$!/<o$3i3l2s!z8%li3m2s!u&%mi3n7maxBit!z/$3ni3o7length!s7%oo").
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
