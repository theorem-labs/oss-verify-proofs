(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.DeflateSpec — the declarative DEFLATE decoder.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.Base], [Spec.PngModel.Bits], [Spec.PngModel.Huff] and
    Stdlib.

    The second and last piece of the bit-level layer.  [Bits.v] fixed the bit view of a
    byte list and [Huff.v] fixed what a canonical Huffman code is; this
    file assembles them into RFC 1951 proper: the constant tables, the
    per-symbol decoder, the per-block decoders for all three BTYPEs, the
    stream decoder, and the validity predicates the capstone quantifies
    over.

    LAYERING, hard.  The OPERATIONAL side — [inftrees.c]'s table builder,
    [inflate.c]'s state machine, [InflateFast], [ZBitsIn]/[ZBitsOut],
    [Trees], [Deflate], [Codec] — is separate work in different
    files.  This file must never grow a dependency on any of them.  The
    refinement between the declarative surface and the transcription is
    stated in separate bridge modules (compare [Spec.PngModel.ZBitsBridge],
    which does exactly that for the bit reader).

    THE FORWARD-ONLY CHOICE, and what it buys.

    This development proves only "spec-succeeds => implementation-succeeds and
    agrees".  It does NOT prove the converse.  The capstone quantifies over
    streams our own encoder produced, so the decoder in this file is never
    run on a stream the spec has not already characterised.

    Consequence, and it is visible in nearly every definition below: the
    [None] cases are LOOSE.  They are not required to line up with any
    error path in [inflate.c], they carry no meaning of their own, and no
    lemma here says anything about them beyond "the recursion is
    well-founded".  Where zlib and this file could differ, this file
    prefers to fail — [None] where zlib errors is free, and it is the safe
    direction if the choice is ever narrowed — but it makes no claim of
    agreement, and it spends no case analysis establishing one.  Each such
    point is flagged in the comments with the marker FORWARD-ONLY, and the
    total is tallied in section 10.

    One deliberate exception is inherited from [Huff.v] and is worth
    naming: [ValidLengths] is the Kraft INEQUALITY, so this file ACCEPTS
    incomplete codes that zlib's [inftrees.c] rejects.  That is the
    dangerous direction (spec succeeds where the implementation errors) and
    it is sound only because the capstone restricts the input universe to
    encoder output, which is always complete.  It is stated here rather
    than buried.

    CONVENTIONS, inherited.  The default scope is [Z_scope] (as in
    [Bits.v]), so every [nat] literal carries an explicit [%nat].  BIT
    COUNTS, symbol indices, code lengths, match lengths and match distances
    are [nat] — match lengths and distances because [Huff.lz_sym]'s
    [LzRef] already fixed them that way.  Only BYTE VALUES and the raw
    results of [Bits.read_bits] are [Z].  Comparisons are written with the
    named functions [Nat.eqb]/[Nat.ltb]/[Nat.leb]/[Z.eqb] rather than
    notation, so no scope annotation can silently pick the wrong one.

    Every definition is total, non-dependent and obligation-free: no
    [Program], no subtypes, no dependent elimination.  Out-of-range table
    lookups go through [nth_error] and return [None].

    [maxBits] IS ALWAYS AN EXPLICIT ARGUMENT.  15 for the literal/length
    and distance trees, 7 for the code-length tree.  Section 9 proves the
    uncomfortable fact that for a code-length tree read from 3-bit fields
    the 7-vs-15 choice is UNOBSERVABLE ([cl_valid_7_15]) — so no test can
    pin it, and a lemma is stated instead of a test that would only look
    like one.

    DISCIPLINE.  Every claim any comment in this file makes is stated as a
    lemma below it.  Where a fact is merely NOT proved here, the comment
    says so explicitly rather than asserting it in passing.  Tests are
    chosen for what wrong implementation they would catch, and section 10
    says, per test, what that is. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Bits Huff.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateSpec () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4bool00I47Corelib4Init9Datatypes3nat00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecEdecode_dynamic_tablesK47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits9read_bitsK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01I47Corelib7Numbers7BinNums1Z00K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec?read_cl_lengthsC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff?valid_lengths_bC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec<read_lengthsC47Corelib4Init9Datatypes4andbC47Corelib5Lists7ListDef6firstnC47Corelib5Lists7ListDef5skipnK47Corelib4Init9Datatypes6option02I47Corelib4Init5Peano2le00C47Corelib4Init9Datatypes6lengthC47Corelib4Init5Logic7f_equalK47Corelib4Init9Datatypes4list01C57Corelib7BinNums6PosDef3Pos6to_natK47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic6eq_indC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec<read_bits_leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecBread_cl_lengths_leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec?read_lengths_leC46Stdlib9micromega;ZifyClasses;rew_iff_revC56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_leC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib7Numbers7BinNums1Z01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff<ValidLengthsC46Stdlib4Bool4Bool=andb_true_iffK47Corelib4Init5Logic3and01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4HuffDvalid_lengths_b_trueK47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits?read_bits_boundC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecCread_lengths_lengthC47Corelib4Init3Nat3minC47Corelib4Init3Nat3subC56Stdlib6ZArith6BinInt1Z3minC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3subC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3minC56Stdlib6ZArith4Znat5Nat2Z7inj_minC56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib5Arith8PeanoNat3Nat3subC56Stdlib6ZArith4Znat5Nat2Z;inj_sub_maxC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z8min_specK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega5Tauto8GFormula03C46Stdlib5Lists4List<length_skipnC46Stdlib5Lists4List=length_firstnI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff6lz_sym00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec>decode_lit_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecAfixed_lit_lengthsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecBfixed_dist_lengthsC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff9code_bitsC47Corelib5Lists7ListDef6repeatC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec>dec_stream_remC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec@fixed_block_bitsK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff6lz_sym01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff6lz_sym02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Bits:write_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec>two_block_bits".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The RFC 1951 constant tables

    Pure data; there is no cleverness available and a wrong table is a
    wrong spec that compiles.  The defence is section 10's
    [length_table_contiguous] / [dist_table_contiguous], which check the
    tables against a STRUCTURAL property of RFC 1951 (each code's range
    starts where the previous one's ends) rather than restating them.

    All four numeric tables are [list nat].  Match lengths and distances
    are [nat] because [Huff.lz_sym]'s [LzRef] is; extra-bit widths are
    [nat] because [Bits.read_bits] takes a [nat]. *)

(** RFC 1951 §3.2.5, length codes 257..285, indexed by [code - 257]. *)
Definition length_base : list nat :=
  [ 3; 4; 5; 6; 7; 8; 9; 10; 11; 13; 15; 17; 19; 23; 27; 31;
    35; 43; 51; 59; 67; 83; 99; 115; 131; 163; 195; 227; 258 ]%nat.

Definition length_extra : list nat :=
  [ 0; 0; 0; 0; 0; 0; 0; 0; 1; 1; 1; 1; 2; 2; 2; 2;
    3; 3; 3; 3; 4; 4; 4; 4; 5; 5; 5; 5; 0 ]%nat.

(** RFC 1951 §3.2.5, distance codes 0..29, indexed by the code itself.
    Codes 30 and 31 do not exist; [nth_error] returns [None] for them and
    the decoder fails, which is what [dist_base_length] is for. *)
Definition dist_base : list nat :=
  [ 1; 2; 3; 4; 5; 7; 9; 13; 17; 25; 33; 49; 65; 97; 129; 193;
    257; 385; 513; 769; 1025; 1537; 2049; 3073; 4097; 6145; 8193; 12289;
    16385; 24577 ]%nat.

Definition dist_extra : list nat :=
  [ 0; 0; 0; 0; 1; 1; 2; 2; 3; 3; 4; 4; 5; 5; 6; 6;
    7; 7; 8; 8; 9; 9; 10; 10; 11; 11; 12; 12; 13; 13 ]%nat.

(** RFC 1951 §3.2.6, the fixed literal/length code: 0..143 -> 8 bits,
    144..255 -> 9, 256..279 -> 7, 280..287 -> 8.  Written with [repeat] so
    the four block sizes are visible and a mis-sized block changes the
    Kraft sum ([fixed_lit_valid_b] catches that); the ORDER of the four
    blocks is pinned separately by [fixed_lit_rfc_codes]. *)
Definition fixed_lit_lengths : list nat :=
  (repeat 8 144 ++ repeat 9 112 ++ repeat 7 24 ++ repeat 8 8)%nat.

(** RFC 1951 §3.2.6: 32 distance codes of 5 bits each. *)
Definition fixed_dist_lengths : list nat := (repeat 5 32)%nat.

(** RFC 1951 §3.2.7: the order in which the code-length code's own lengths
    are transmitted. *)
Definition cl_order : list nat :=
  [ 16; 17; 18; 0; 8; 7; 9; 6; 10; 5; 11; 4; 12; 3; 13; 2; 14; 1; 15 ]%nat.

Lemma length_base_length : length length_base = 29%nat.
Proof. reflexivity. Qed.

Lemma length_extra_length : length length_extra = 29%nat.
Proof. reflexivity. Qed.

Lemma dist_base_length : length dist_base = 30%nat.
Proof. reflexivity. Qed.

Lemma dist_extra_length : length dist_extra = 30%nat.
Proof. reflexivity. Qed.

Lemma fixed_lit_lengths_length : length fixed_lit_lengths = 288%nat.
Proof. reflexivity. Qed.

Lemma fixed_dist_lengths_length : length fixed_dist_lengths = 32%nat.
Proof. reflexivity. Qed.

Lemma cl_order_length : length cl_order = 19%nat.
Proof. reflexivity. Qed.

(** ** 2. Small total helpers

    [pos_of] and [last_len] are the only two list utilities this file
    needs that Stdlib does not supply in a convenient total form. *)

Fixpoint pos_of (x : nat) (l : list nat) : option nat :=
  match l with
  | [] => None
  | y :: tl => if Nat.eqb x y then Some 0%nat else option_map S (pos_of x tl)
  end.

Lemma pos_of_correct : forall l x i,
  pos_of x l = Some i -> nth_error l i = Some x.
Proof.
  induction l as [|y tl IH]; intros x i H; [discriminate|].
  cbn [pos_of] in H. destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y.
    assert (i = 0%nat) by congruence. subst i. reflexivity.
  - destruct (pos_of x tl) as [j|] eqn:Ej; cbn [option_map] in H; [|discriminate].
    inversion H; subst. cbn [nth_error]. exact (IH x j Ej).
Qed.

(** The "previous code length" symbol 16 copies is the LAST one appended,
    not the first one. *)
Definition last_len (acc : list nat) : option nat :=
  match rev acc with
  | [] => None
  | x :: _ => Some x
  end.

Lemma last_len_nil : last_len [] = None.
Proof. reflexivity. Qed.

Lemma last_len_snoc : forall l x, last_len (l ++ [x]) = Some x.
Proof. intros l x. unfold last_len. now rewrite rev_app_distr. Qed.

(** [read_bytes n] reads [n] whole bytes off a bit stream.  It is the
    stored-block payload reader and nothing else. *)
Fixpoint read_bytes (n : nat) (bits : list bool) : option (list Z * list bool) :=
  match n with
  | O => Some ([], bits)
  | S k =>
      match read_bits 8%nat bits with
      | None => None
      | Some (b, r) =>
          match read_bytes k r with
          | None => None
          | Some (bs, r') => Some (b :: bs, r')
          end
      end
  end.

Lemma read_bytes_length : forall n bits bs rem,
  read_bytes n bits = Some (bs, rem) -> length bs = n.
Proof.
  induction n as [|n IH]; intros bits bs rem H; cbn [read_bytes] in H.
  - inversion H; subst. reflexivity.
  - destruct (read_bits 8%nat bits) as [[b r]|]; [|discriminate].
    destruct (read_bytes n r) as [[bs' r']|] eqn:E; [|discriminate].
    inversion H; subst. cbn [length]. f_equal. exact (IH r bs' rem E).
Qed.

(** Every byte [read_bytes] produces is in range: the payload of a stored
    block is a genuine byte list, not an arbitrary [list Z]. *)
Lemma read_bytes_u8 : forall n bits bs rem,
  read_bytes n bits = Some (bs, rem) -> Forall (fun b => 0 <= b < 256) bs.
Proof.
  induction n as [|n IH]; intros bits bs rem H; cbn [read_bytes] in H.
  - inversion H; subst. constructor.
  - destruct (read_bits 8%nat bits) as [[b r]|] eqn:Eb; [|discriminate].
    destruct (read_bytes n r) as [[bs' r']|] eqn:E; [|discriminate].
    inversion H; subst. constructor.
    + pose proof (read_bits_bound 8%nat bits b r Eb) as Hb.
      change (2 ^ Z.of_nat 8) with 256 in Hb. exact Hb.
    + exact (IH r bs' rem E).
Qed.

(** ** 3. Length bookkeeping

    Every decoder in this file must be shown not to grow its input, and
    the recursive ones must be shown to shrink it.  These are the leaves
    of that argument; the composite statements are [decode_lit_len_shorter]
    (section 4), [decode_symbols_shorter] (section 5) and [dec_blk_shorter]
    (section 8). *)

Lemma read_bits_le : forall n bits v rem,
  read_bits n bits = Some (v, rem) -> (length rem <= length bits)%nat.
Proof. intros n bits v rem H. apply read_bits_length in H. lia. Qed.

Lemma read_bits_pos_shorter : forall n bits v rem,
  read_bits n bits = Some (v, rem) -> (1 <= n)%nat ->
  (length rem < length bits)%nat.
Proof. intros n bits v rem H Hn. apply read_bits_length in H. lia. Qed.

Lemma read_bytes_le : forall n bits bs rem,
  read_bytes n bits = Some (bs, rem) -> (length rem <= length bits)%nat.
Proof.
  induction n as [|n IH]; intros bits bs rem H; cbn [read_bytes] in H.
  - inversion H; subst. lia.
  - destruct (read_bits 8%nat bits) as [[b r]|] eqn:Eb; [|discriminate].
    destruct (read_bytes n r) as [[bs' r']|] eqn:E; [|discriminate].
    inversion H; subst.
    pose proof (read_bits_le 8%nat bits b r Eb).
    pose proof (IH r bs' rem E). lia.
Qed.

Lemma align_byte_le : forall bits, (length (align_byte bits) <= length bits)%nat.
Proof. intro bits. rewrite align_byte_length. lia. Qed.

(** THE key length fact of the whole file: every codeword a canonical
    table can emit is non-empty, because [Huff.code_for] rejects length
    zero.  So one [hdecode] against a [code_table] always makes progress —
    with no [ValidLengths] hypothesis, which matters because the recursion
    must be well founded even on a table this file has not validated. *)
Lemma hdecode_code_table_shorter : forall lengths maxBits bits sym rem,
  hdecode (code_table lengths maxBits) bits = Some (sym, rem) ->
  (length rem < length bits)%nat.
Proof.
  intros lengths maxBits bits sym rem H.
  apply hdecode_sound in H as [cw [Hin [_ Heq]]].
  apply code_table_In_iff in Hin.
  apply code_for_inv in Hin as [len [_ [Hlen [_ Hcw]]]].
  rewrite Heq, Hcw, length_app, code_bits_length. lia.
Qed.

(** ** 4. One literal/length symbol

    [decode_lit_len] decodes exactly one [Huff.lz_sym] off the stream with
    a given pair of code-length vectors.  Symbol < 256 is a literal, 256 is
    end of block, >= 257 is a length code: read its extra bits (RFC 1951
    §3.2.5, [length_base]/[length_extra]), then a distance symbol from the
    distance tree and its extra bits.

    Pure [option] plumbing; no recursion lives here.  [maxBits] is 15 for
    both trees, spelled out at both call sites.

    FORWARD-ONLY.  Six distinct [None] branches (a failed [hdecode] on
    either tree, an out-of-range length or distance code, a truncated extra
    field on either) and no lemma relates any of them to [inflate.c]. *)

(** Read the extra-bit field of a length or distance code and add it to
    the base.  [Z.to_nat] is faithful here because [Bits.read_bits] never
    returns a negative value ([Bits.read_bits_nonneg]). *)
Definition read_extra (base_tbl extra_tbl : list nat) (idx : nat)
                      (bits : list bool) : option (nat * list bool) :=
  match nth_error base_tbl idx, nth_error extra_tbl idx with
  | Some b, Some e =>
      match read_bits e bits with
      | None => None
      | Some (v, rem) => Some ((b + Z.to_nat v)%nat, rem)
      end
  | _, _ => None
  end.

Lemma read_extra_le : forall bt et idx bits n rem,
  read_extra bt et idx bits = Some (n, rem) -> (length rem <= length bits)%nat.
Proof.
  intros bt et idx bits n rem H. unfold read_extra in H.
  destruct (nth_error bt idx) as [b|]; [|discriminate].
  destruct (nth_error et idx) as [e|]; [|discriminate].
  destruct (read_bits e bits) as [[v r]|] eqn:E; [|discriminate].
  inversion H; subst. exact (read_bits_le e bits v rem E).
Qed.

(** A decoded length or distance is at least its table base.  Used by the
    encoder half to discharge [LzRef]'s [dist <> 0] side condition. *)
Lemma read_extra_ge : forall bt et idx bits n rem,
  read_extra bt et idx bits = Some (n, rem) ->
  exists b, nth_error bt idx = Some b /\ (b <= n)%nat.
Proof.
  intros bt et idx bits n rem H. unfold read_extra in H.
  destruct (nth_error bt idx) as [b|] eqn:Eb; [|discriminate].
  destruct (nth_error et idx) as [e|]; [|discriminate].
  destruct (read_bits e bits) as [[v r]|]; [|discriminate].
  inversion H; subst. exists b. split; [reflexivity|lia].
Qed.

Definition decode_lit_len (lit_lengths dist_lengths : list nat)
                          (bits : list bool) : option (lz_sym * list bool) :=
  match hdecode (code_table lit_lengths 15%nat) bits with
  | None => None
  | Some (sym, r1) =>
      if Nat.ltb sym 256 then Some (LzLit (Z.of_nat sym), r1)
      else if Nat.eqb sym 256 then Some (LzEnd, r1)
      else
        match read_extra length_base length_extra (sym - 257)%nat r1 with
        | None => None
        | Some (len, r2) =>
            match hdecode (code_table dist_lengths 15%nat) r2 with
            | None => None
            | Some (dsym, r3) =>
                match read_extra dist_base dist_extra dsym r3 with
                | None => None
                | Some (dist, r4) => Some (LzRef len dist, r4)
                end
            end
        end
  end.

(** THE lemma that makes this file a specification rather than a
    sketch.  Every successful symbol decode
    strictly consumes bits, because every canonical codeword is non-empty.
    Downstream proofs cite this and never re-derive it. *)
Lemma decode_lit_len_shorter : forall ll dl bits sym bits',
  decode_lit_len ll dl bits = Some (sym, bits') ->
  (length bits' < length bits)%nat.
Proof.
  intros ll dl bits sym bits' H. unfold decode_lit_len in H.
  destruct (hdecode (code_table ll 15%nat) bits) as [[s r1]|] eqn:E1;
    [|discriminate].
  pose proof (hdecode_code_table_shorter ll 15%nat bits s r1 E1) as H1.
  destruct (Nat.ltb s 256) eqn:Elt.
  { inversion H; subst. exact H1. }
  destruct (Nat.eqb s 256) eqn:Eeq.
  { inversion H; subst. exact H1. }
  destruct (read_extra length_base length_extra (s - 257)%nat r1)
    as [[len r2]|] eqn:E2; [|discriminate].
  pose proof (read_extra_le _ _ _ _ _ _ E2) as H2.
  destruct (hdecode (code_table dl 15%nat) r2) as [[ds r3]|] eqn:E3;
    [|discriminate].
  pose proof (hdecode_code_table_shorter dl 15%nat r2 ds r3 E3) as H3.
  destruct (read_extra dist_base dist_extra ds r3) as [[d r4]|] eqn:E4;
    [|discriminate].
  pose proof (read_extra_le _ _ _ _ _ _ E4) as H4.
  inversion H; subst. lia.
Qed.

(** ** 5. The symbol sequence of one Huffman block

    THE ROUTE: explicit [nat] fuel, then a fuel-free wrapper and a
    GUARD-FREE unfold equation.  Rationale, since the choice is
    load bearing for every downstream proof:

      - The Lean blueprint uses well-founded recursion with the decreasing
        condition RE-TESTED in the body as a [dite] returning [none].  That
        pushes the obligation to every use site, in both halves, forever.
        This file pays it once, here.
      - [Program Fixpoint {measure ...}] would put the obligation in the
        right place but leaves a [Fix]/[Acc] term behind: its unfolding
        equation needs [Fix_eq], which needs an extensionality lemma for a
        machine-generated functional over five nested matches, and — the
        decisive point — a [Fix] term does not reduce under [vm_compute],
        which would kill every computational test in section 10.
      - Fuel keeps everything a plain [Fixpoint]: transparent, reducible,
        and the fuel-independence proof is one induction.

    [decode_symbols] therefore has no guard and no fuel parameter, and
    [decode_symbols_unfold] is the rewrite rule downstream proofs cite.
    [S (length bits)] is enough fuel because [decode_lit_len_shorter] says
    each iteration strictly consumes.

    FORWARD-ONLY.  Fuel exhaustion is a [None] like any other, and the
    "loop ran out" case is not distinguished from "the stream was
    malformed".  [decode_symbols_unfold] makes the distinction invisible
    downstream, which is the whole point. *)

Definition lz_is_end (s : lz_sym) : bool :=
  match s with LzEnd => true | _ => false end.

Lemma lz_is_end_true : forall s, lz_is_end s = true -> s = LzEnd.
Proof. intros [b|l d|] H; try discriminate; reflexivity. Qed.

Fixpoint decode_symbols_fuel (fuel : nat) (ll dl : list nat)
                             (bits : list bool)
  : option (list lz_sym * list bool) :=
  match fuel with
  | O => None
  | S f =>
      match decode_lit_len ll dl bits with
      | None => None
      | Some (s, rem) =>
          if lz_is_end s then Some ([s], rem)
          else
            match decode_symbols_fuel f ll dl rem with
            | None => None
            | Some (syms, rem') => Some (s :: syms, rem')
            end
      end
  end.

Definition decode_symbols (ll dl : list nat) (bits : list bool)
  : option (list lz_sym * list bool) :=
  decode_symbols_fuel (S (length bits)) ll dl bits.

Lemma decode_symbols_fuel_shorter : forall f ll dl bits syms rem,
  decode_symbols_fuel f ll dl bits = Some (syms, rem) ->
  (length rem < length bits)%nat.
Proof.
  induction f as [|f IH]; intros ll dl bits syms rem H; [discriminate|].
  cbn [decode_symbols_fuel] in H.
  destruct (decode_lit_len ll dl bits) as [[s r]|] eqn:E; [|discriminate].
  pose proof (decode_lit_len_shorter ll dl bits s r E) as Hs.
  destruct (lz_is_end s).
  - inversion H; subst. exact Hs.
  - destruct (decode_symbols_fuel f ll dl r) as [[syms' r']|] eqn:E2;
      [|discriminate].
    inversion H; subst. pose proof (IH ll dl r syms' rem E2). lia.
Qed.

Corollary decode_symbols_shorter : forall ll dl bits syms rem,
  decode_symbols ll dl bits = Some (syms, rem) ->
  (length rem < length bits)%nat.
Proof.
  intros ll dl bits syms rem H. unfold decode_symbols in H.
  exact (decode_symbols_fuel_shorter _ _ _ _ _ _ H).
Qed.

(** Any fuel strictly above [length bits] gives the same answer, [None]
    cases included.  This is what makes the wrapper below well defined and
    the unfold equation guard free. *)
Lemma decode_symbols_fuel_indep : forall f1 f2 ll dl bits,
  (length bits < f1)%nat -> (length bits < f2)%nat ->
  decode_symbols_fuel f1 ll dl bits = decode_symbols_fuel f2 ll dl bits.
Proof.
  induction f1 as [|f1 IH]; intros f2 ll dl bits H1 H2; [lia|].
  destruct f2 as [|f2]; [lia|].
  cbn [decode_symbols_fuel].
  destruct (decode_lit_len ll dl bits) as [[s r]|] eqn:E; [|reflexivity].
  pose proof (decode_lit_len_shorter ll dl bits s r E) as Hs.
  destruct (lz_is_end s); [reflexivity|].
  rewrite (IH f2 ll dl r) by lia. reflexivity.
Qed.

(** THE EXPORT.  No guard, no fuel.  Every downstream proof rewrites with
    this and never sees the implementation. *)
Lemma decode_symbols_unfold : forall ll dl bits,
  decode_symbols ll dl bits =
    match decode_lit_len ll dl bits with
    | None => None
    | Some (s, rem) =>
        if lz_is_end s then Some ([s], rem)
        else
          match decode_symbols ll dl rem with
          | None => None
          | Some (syms, rem') => Some (s :: syms, rem')
          end
    end.
Proof.
  intros ll dl bits. unfold decode_symbols at 1.
  cbn [decode_symbols_fuel].
  destruct (decode_lit_len ll dl bits) as [[s r]|] eqn:E; [|reflexivity].
  pose proof (decode_lit_len_shorter ll dl bits s r E) as Hs.
  destruct (lz_is_end s); [reflexivity|].
  unfold decode_symbols.
  rewrite (decode_symbols_fuel_indep (length bits) (S (length r)) ll dl r)
    by lia.
  reflexivity.
Qed.

(** The symbol list of a block is always terminated by [LzEnd], so
    [Huff.resolve_lz] applied to it stops exactly at the block's end.
    (Nothing here says [LzEnd] occurs only at the end; that is true by
    construction but no client needs it, so it is NOT proved.) *)
Lemma decode_symbols_fuel_last_end : forall f ll dl bits syms rem,
  decode_symbols_fuel f ll dl bits = Some (syms, rem) ->
  exists pre, syms = pre ++ [LzEnd].
Proof.
  induction f as [|f IH]; intros ll dl bits syms rem H; [discriminate|].
  cbn [decode_symbols_fuel] in H.
  destruct (decode_lit_len ll dl bits) as [[s r]|] eqn:E; [|discriminate].
  destruct (lz_is_end s) eqn:Ee.
  - inversion H; subst. exists []. cbn [app]. f_equal.
    exact (lz_is_end_true s Ee).
  - destruct (decode_symbols_fuel f ll dl r) as [[syms' r']|] eqn:E2;
      [|discriminate].
    inversion H; subst.
    destruct (IH ll dl r syms' rem E2) as [pre ->].
    exists (s :: pre). reflexivity.
Qed.

Corollary decode_symbols_last_end : forall ll dl bits syms rem,
  decode_symbols ll dl bits = Some (syms, rem) ->
  exists pre, syms = pre ++ [LzEnd].
Proof.
  intros ll dl bits syms rem H. unfold decode_symbols in H.
  exact (decode_symbols_fuel_last_end _ _ _ _ _ _ H).
Qed.

(** ** 6. Stored blocks (BTYPE = 00)

    RFC 1951 §3.2.4: skip to the next byte boundary, then LEN and NLEN as
    two 16-bit little-endian fields, then LEN raw bytes.

    [Bits.align_byte] drops [length bits mod 8] bits.  That is the right
    count only because the enclosing stream came from [Bits.bytes_bits] and
    so has a length that is a multiple of 8; [Bits.align_byte_boundary]
    states exactly that dependency, and it is why no separate alignment
    argument appears here.

    FORWARD-ONLY.  Four [None] branches (truncated LEN, truncated NLEN,
    failed complement check, truncated payload).  zlib distinguishes
    "invalid stored block lengths" from "need more input"; this file does
    not, and no lemma claims it does. *)
Definition decode_stored (bits : list bool) : option (list Z * list bool) :=
  match read_bits 16%nat (align_byte bits) with
  | None => None
  | Some (len, r1) =>
      match read_bits 16%nat r1 with
      | None => None
      | Some (nlen, r2) =>
          if Z.eqb (Z.lxor len nlen) 65535
          then read_bytes (Z.to_nat len) r2
          else None
      end
  end.

Lemma decode_stored_le : forall bits payload rem,
  decode_stored bits = Some (payload, rem) ->
  (length rem <= length bits)%nat.
Proof.
  intros bits payload rem H. unfold decode_stored in H.
  destruct (read_bits 16%nat (align_byte bits)) as [[len r1]|] eqn:E1;
    [|discriminate].
  destruct (read_bits 16%nat r1) as [[nlen r2]|] eqn:E2; [|discriminate].
  destruct (Z.eqb (Z.lxor len nlen) 65535); [|discriminate].
  pose proof (align_byte_le bits).
  pose proof (read_bits_le _ _ _ _ E1).
  pose proof (read_bits_le _ _ _ _ E2).
  pose proof (read_bytes_le _ _ _ _ H). lia.
Qed.

(** The advertised LEN really is the payload length, and the payload
    really is bytes. *)
Lemma decode_stored_payload : forall bits payload rem,
  decode_stored bits = Some (payload, rem) ->
  Forall (fun b => 0 <= b < 256) payload.
Proof.
  intros bits payload rem H. unfold decode_stored in H.
  destruct (read_bits 16%nat (align_byte bits)) as [[len r1]|]; [|discriminate].
  destruct (read_bits 16%nat r1) as [[nlen r2]|]; [|discriminate].
  destruct (Z.eqb (Z.lxor len nlen) 65535); [|discriminate].
  exact (read_bytes_u8 _ _ _ _ H).
Qed.

(** ** 7. Dynamic Huffman tables (BTYPE = 10)

    RFC 1951 §3.2.7.  HLIT/HDIST/HCLEN, then [HCLEN + 4] three-bit code
    lengths for the code-length alphabet in [cl_order] order, then the
    [HLIT + 257 + HDIST + 1] literal/length and distance code lengths,
    run-length coded with symbols 16 (copy the previous length 3..6 times,
    2 extra bits), 17 (repeat zero 3..10 times, 3 extra bits) and 18
    (repeat zero 11..138 times, 7 extra bits).

    Dynamic blocks are IN SCOPE: they occur.

    Both resulting length vectors are gated by [Huff.valid_lengths_b] at
    15, and the code-length vector at 7.  Section 9 proves the 7 is
    unobservable given 3-bit fields, and says so rather than pretending a
    test pins it. *)

Fixpoint read_3bit_vals (n : nat) (bits : list bool)
  : option (list nat * list bool) :=
  match n with
  | O => Some ([], bits)
  | S k =>
      match read_bits 3%nat bits with
      | None => None
      | Some (v, r) =>
          match read_3bit_vals k r with
          | None => None
          | Some (vs, r') => Some (Z.to_nat v :: vs, r')
          end
      end
  end.

Lemma read_3bit_vals_le : forall n bits vs rem,
  read_3bit_vals n bits = Some (vs, rem) -> (length rem <= length bits)%nat.
Proof.
  induction n as [|n IH]; intros bits vs rem H; cbn [read_3bit_vals] in H.
  - inversion H; subst. lia.
  - destruct (read_bits 3%nat bits) as [[v r]|] eqn:E1; [|discriminate].
    destruct (read_3bit_vals n r) as [[vs' r']|] eqn:E2; [|discriminate].
    inversion H; subst.
    pose proof (read_bits_le _ _ _ _ E1). pose proof (IH r vs' rem E2). lia.
Qed.

(** A 3-bit field can only hold 0..7.  This is what makes the CL tree's
    [maxBits = 7] unobservable ([cl_valid_7_15]). *)
Lemma read_3bit_vals_bound : forall n bits vs rem,
  read_3bit_vals n bits = Some (vs, rem) -> Forall (fun v => (v <= 7)%nat) vs.
Proof.
  induction n as [|n IH]; intros bits vs rem H; cbn [read_3bit_vals] in H.
  - inversion H; subst. constructor.
  - destruct (read_bits 3%nat bits) as [[v r]|] eqn:E1; [|discriminate].
    destruct (read_3bit_vals n r) as [[vs' r']|] eqn:E2; [|discriminate].
    inversion H; subst. constructor; [|exact (IH r vs' rem E2)].
    pose proof (read_bits_bound 3%nat bits v r E1) as Hb.
    change (2 ^ Z.of_nat 3) with 8 in Hb. lia.
Qed.

(** Scatter the [n] transmitted values back into code-length-symbol order.
    Symbols whose length was not transmitted get 0 — RFC 1951's rule, and
    the reason [nth ... 0] (which is total) is used rather than
    [nth_error]. *)
Definition scatter_cl (vals : list nat) : list nat :=
  map (fun j => match pos_of j cl_order with
                | None => 0%nat
                | Some i => nth i vals 0%nat
                end)
      (seq 0 19).

Lemma scatter_cl_length : forall vals, length (scatter_cl vals) = 19%nat.
Proof. intro vals. unfold scatter_cl. now rewrite length_map, length_seq. Qed.

Lemma scatter_cl_bound : forall vals,
  Forall (fun v => (v <= 7)%nat) vals ->
  forall len, In len (scatter_cl vals) -> (len <= 7)%nat.
Proof.
  intros vals HF len Hin. unfold scatter_cl in Hin.
  apply in_map_iff in Hin as [j [Heq _]].
  destruct (pos_of j cl_order) as [i|]; [|lia].
  destruct (nth_in_or_default i vals 0%nat) as [Hi|Hd].
  - rewrite <- Heq. rewrite Forall_forall in HF. exact (HF _ Hi).
  - lia.
Qed.

Definition read_cl_lengths (n : nat) (bits : list bool)
  : option (list nat * list bool) :=
  match read_3bit_vals n bits with
  | None => None
  | Some (vals, r) => Some (scatter_cl vals, r)
  end.

Lemma read_cl_lengths_length : forall n bits cl rem,
  read_cl_lengths n bits = Some (cl, rem) -> length cl = 19%nat.
Proof.
  intros n bits cl rem H. unfold read_cl_lengths in H.
  destruct (read_3bit_vals n bits) as [[vals r]|]; [|discriminate].
  inversion H; subst. apply scatter_cl_length.
Qed.

Lemma read_cl_lengths_le : forall n bits cl rem,
  read_cl_lengths n bits = Some (cl, rem) -> (length rem <= length bits)%nat.
Proof.
  intros n bits cl rem H. unfold read_cl_lengths in H.
  destruct (read_3bit_vals n bits) as [[vals r]|] eqn:E; [|discriminate].
  inversion H; subst. exact (read_3bit_vals_le _ _ _ _ E).
Qed.

Lemma read_cl_lengths_bound : forall n bits cl rem,
  read_cl_lengths n bits = Some (cl, rem) ->
  forall len, In len cl -> (len <= 7)%nat.
Proof.
  intros n bits cl rem H. unfold read_cl_lengths in H.
  destruct (read_3bit_vals n bits) as [[vals r]|] eqn:E; [|discriminate].
  inversion H; subst.
  apply scatter_cl_bound. exact (read_3bit_vals_bound _ _ _ _ E).
Qed.

(** One run-length step: given the code-length symbol [sym] (> 15), read
    its extra field and return the value to repeat, the repeat count and
    the remaining stream.

    FORWARD-ONLY, and flagged because it is the one place where being
    loose would have been tempting: symbol 16 with an empty accumulator
    has no previous length.  zlib errors; this file returns [None] too,
    which costs one [match] and is the safe direction, but no lemma
    relates the two. *)
Definition rl_run (sym : nat) (acc : list nat) (bits : list bool)
  : option (nat * nat * list bool) :=
  if Nat.eqb sym 16 then
    match last_len acc with
    | None => None
    | Some prev =>
        match read_bits 2%nat bits with
        | None => None
        | Some (e, rem) => Some (prev, (Z.to_nat e + 3)%nat, rem)
        end
    end
  else if Nat.eqb sym 17 then
    match read_bits 3%nat bits with
    | None => None
    | Some (e, rem) => Some (0%nat, (Z.to_nat e + 3)%nat, rem)
    end
  else if Nat.eqb sym 18 then
    match read_bits 7%nat bits with
    | None => None
    | Some (e, rem) => Some (0%nat, (Z.to_nat e + 11)%nat, rem)
    end
  else None.

Lemma rl_run_le : forall sym acc bits rep k rem,
  rl_run sym acc bits = Some (rep, k, rem) ->
  (length rem <= length bits)%nat.
Proof.
  intros sym acc bits rep k rem H. unfold rl_run in H.
  destruct (Nat.eqb sym 16).
  { destruct (last_len acc) as [prev|]; [|discriminate].
    destruct (read_bits 2%nat bits) as [[e r]|] eqn:E; [|discriminate].
    inversion H; subst. exact (read_bits_le _ _ _ _ E). }
  destruct (Nat.eqb sym 17).
  { destruct (read_bits 3%nat bits) as [[e r]|] eqn:E; [|discriminate].
    inversion H; subst. exact (read_bits_le _ _ _ _ E). }
  destruct (Nat.eqb sym 18).
  { destruct (read_bits 7%nat bits) as [[e r]|] eqn:E; [|discriminate].
    inversion H; subst. exact (read_bits_le _ _ _ _ E). }
  discriminate.
Qed.

(** Every run repeats at least three times — RFC 1951's minimum for all
    three run symbols.  This is what makes the [need] argument strictly
    decrease, so the fuel below never binds. *)
Lemma rl_run_pos : forall sym acc bits rep k rem,
  rl_run sym acc bits = Some (rep, k, rem) -> (3 <= k)%nat.
Proof.
  intros sym acc bits rep k rem H. unfold rl_run in H.
  destruct (Nat.eqb sym 16).
  { destruct (last_len acc) as [prev|]; [|discriminate].
    destruct (read_bits 2%nat bits) as [[e r]|]; [|discriminate].
    inversion H; subst. lia. }
  destruct (Nat.eqb sym 17).
  { destruct (read_bits 3%nat bits) as [[e r]|]; [|discriminate].
    inversion H; subst. lia. }
  destruct (Nat.eqb sym 18).
  { destruct (read_bits 7%nat bits) as [[e r]|]; [|discriminate].
    inversion H; subst. lia. }
  discriminate.
Qed.

(** [need] is the number of code lengths still wanted; it strictly
    decreases at every step, so [need] itself is enough fuel and the
    wrapper below is fuel free. *)
Fixpoint read_lengths_fuel (fuel : nat) (cl : list nat) (need : nat)
                           (acc : list nat) (bits : list bool)
  : option (list nat * list bool) :=
  match need with
  | O => Some (acc, bits)
  | S _ =>
      match fuel with
      | O => None
      | S f =>
          match hdecode (code_table cl 7%nat) bits with
          | None => None
          | Some (sym, r1) =>
              if Nat.leb sym 15 then
                read_lengths_fuel f cl (need - 1)%nat (acc ++ [sym]) r1
              else
                match rl_run sym acc r1 with
                | None => None
                | Some (rep, k, r2) =>
                    if Nat.ltb need k then None
                    else read_lengths_fuel f cl (need - k)%nat
                                           (acc ++ repeat rep k) r2
                end
          end
      end
  end.

Definition read_lengths (cl : list nat) (need : nat) (bits : list bool)
  : option (list nat * list bool) :=
  read_lengths_fuel need cl need [] bits.

(** Exactly [need] lengths come out.  Note this holds unconditionally:
    running out of fuel yields [None], and the statement only speaks about
    [Some]. *)
Lemma read_lengths_fuel_length : forall f cl need acc bits ls rem,
  read_lengths_fuel f cl need acc bits = Some (ls, rem) ->
  length ls = (length acc + need)%nat.
Proof.
  induction f as [|f IH]; intros cl need acc bits ls rem H.
  - destruct need as [|n]; [|discriminate].
    cbn [read_lengths_fuel] in H. inversion H; subst. lia.
  - destruct need as [|n].
    { cbn [read_lengths_fuel] in H. inversion H; subst. lia. }
    cbn [read_lengths_fuel] in H.
    destruct (hdecode (code_table cl 7%nat) bits) as [[sym r1]|] eqn:E1;
      [|discriminate].
    destruct (Nat.leb sym 15) eqn:Es.
    + apply IH in H. rewrite length_app in H. cbn [length] in H. lia.
    + destruct (rl_run sym acc r1) as [[[rep k] r2]|] eqn:E2; [|discriminate].
      destruct (Nat.ltb (S n) k) eqn:Ek; [discriminate|].
      apply Nat.ltb_ge in Ek.
      apply IH in H. rewrite length_app, repeat_length in H. lia.
Qed.

Corollary read_lengths_length : forall cl need bits ls rem,
  read_lengths cl need bits = Some (ls, rem) -> length ls = need.
Proof.
  intros cl need bits ls rem H. unfold read_lengths in H.
  apply read_lengths_fuel_length in H. cbn [length] in H. lia.
Qed.

Lemma read_lengths_fuel_le : forall f cl need acc bits ls rem,
  read_lengths_fuel f cl need acc bits = Some (ls, rem) ->
  (length rem <= length bits)%nat.
Proof.
  induction f as [|f IH]; intros cl need acc bits ls rem H.
  - destruct need as [|n]; [|discriminate].
    cbn [read_lengths_fuel] in H. inversion H; subst. lia.
  - destruct need as [|n].
    { cbn [read_lengths_fuel] in H. inversion H; subst. lia. }
    cbn [read_lengths_fuel] in H.
    destruct (hdecode (code_table cl 7%nat) bits) as [[sym r1]|] eqn:E1;
      [|discriminate].
    pose proof (hdecode_code_table_shorter _ _ _ _ _ E1) as H1.
    destruct (Nat.leb sym 15).
    + apply IH in H. lia.
    + destruct (rl_run sym acc r1) as [[[rep k] r2]|] eqn:E2; [|discriminate].
      pose proof (rl_run_le _ _ _ _ _ _ E2).
      destruct (Nat.ltb (S n) k); [discriminate|].
      apply IH in H. lia.
Qed.

Corollary read_lengths_le : forall cl need bits ls rem,
  read_lengths cl need bits = Some (ls, rem) ->
  (length rem <= length bits)%nat.
Proof.
  intros cl need bits ls rem H. unfold read_lengths in H.
  exact (read_lengths_fuel_le _ _ _ _ _ _ _ H).
Qed.

(** [need] fuel is enough, so the wrapper's choice is canonical. *)
Lemma read_lengths_fuel_indep : forall f1 f2 cl need acc bits,
  (need <= f1)%nat -> (need <= f2)%nat ->
  read_lengths_fuel f1 cl need acc bits
  = read_lengths_fuel f2 cl need acc bits.
Proof.
  induction f1 as [|f1 IH]; intros f2 cl need acc bits H1 H2.
  - destruct need as [|n]; [|lia].
    destruct f2; reflexivity.
  - destruct need as [|n]; [destruct f2; reflexivity|].
    destruct f2 as [|f2]; [lia|].
    cbn [read_lengths_fuel].
    destruct (hdecode (code_table cl 7%nat) bits) as [[sym r1]|];
      [|reflexivity].
    destruct (Nat.leb sym 15).
    + apply IH; lia.
    + destruct (rl_run sym acc r1) as [[[rep k] r2]|] eqn:E2; [|reflexivity].
      pose proof (rl_run_pos _ _ _ _ _ _ E2).
      destruct (Nat.ltb (S n) k) eqn:Ek; [reflexivity|].
      apply Nat.ltb_ge in Ek. apply IH; lia.
Qed.

(** The dynamic-table header.  Returns the literal/length lengths, the
    distance lengths and the remaining stream.

    FORWARD-ONLY.  Seven [None] branches here (three truncated header
    fields, a truncated code-length vector, an over-subscribed CL tree, a
    failed run decode, an invalid lit or dist tree).  zlib distinguishes
    all of them; nothing here does. *)
Definition decode_dynamic_tables (bits : list bool)
  : option (list nat * list nat * list bool) :=
  match read_bits 5%nat bits with
  | None => None
  | Some (hlit, r1) =>
      match read_bits 5%nat r1 with
      | None => None
      | Some (hdist, r2) =>
          match read_bits 4%nat r2 with
          | None => None
          | Some (hclen, r3) =>
              let nlit := (Z.to_nat hlit + 257)%nat in
              let ndist := (Z.to_nat hdist + 1)%nat in
              let ncl := (Z.to_nat hclen + 4)%nat in
              match read_cl_lengths ncl r3 with
              | None => None
              | Some (cl, r4) =>
                  if valid_lengths_b cl 7%nat then
                    match read_lengths cl (nlit + ndist)%nat r4 with
                    | None => None
                    | Some (ls, r5) =>
                        let lit := firstn nlit ls in
                        let dst := skipn nlit ls in
                        if valid_lengths_b lit 15%nat
                           && valid_lengths_b dst 15%nat
                        then Some (lit, dst, r5)
                        else None
                    end
                  else None
              end
          end
      end
  end.

Lemma decode_dynamic_tables_le : forall bits lit dst rem,
  decode_dynamic_tables bits = Some (lit, dst, rem) ->
  (length rem <= length bits)%nat.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1p%2p%3p'2g0000S10g000PS11O1Q10g0010S12O1Q10Q12O1Q10Q11O1g001OS13g001iS14g002KS15Q15Q10Q12O1Q10Q12O1O2S16Q10Q11O1O2S17O1S18g002kf3O1g004[S19Q17g005=S1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f2f1O4f0O4O2O3g005]S1;g007:S1<Q1<Q1<Q1<Q1<g007YS1=O1O1S1>O1S1?O1S1@O1S1Af4O2S1BQ14Q15g0088S1CQ10Q11O1O2S1DO1S1Eg008VS1FQ1Ef0O2S1GQ13Q1EQ1;Q1Af5O2f0O3S1HQ14Q1DQ13Q1EQ1;Q1Af7O2S1If0O3Q13Q18Q14Q1DQ18f1Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1;Q1Af0O2Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1;Q1@f0O2S1JQ15Q1CQ10Q11O1Q18f0Q14Q15Q10Q12O1Q10Q11O1O2S1KQ18g0090S1Lg00:ZS1Mg00;1S1Nf1O1Q1@O2f0O2S1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18g00;QS1Pf1Q1<Q1<Q1AO1O1S1QO2S1RQ14Q1KQ18g00=4S1Sf1Q1MQ1MQ1Nf:O1Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1QO1O1O1O1O1O1O1O1S1TO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1UO2Q1MQ1Nf7O1Q1<Q1=O1O2S1VO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18g00>[S1WQ1Pg00?9S1XQ12Q1MQ1Nf=O1Q1UO2S1Yf1O3S1ZQ1TO2Q1Pg00?XS1[Q12Q1Yf1O3S1\Q1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1ZQ1\O4f0O4O2g00@6S1]Q17O1S1^n0100000020100i201pi212lsi222r5n2001120000121121122Q1^i231xn10112300021112000Q1^n0100000020100i242cli252r4n2001120000121124125Q1^n10112300021112000i265hcleni272r3n2001120000121126127Q1^n10112300021112000i285hdisti292r2n2001120000121128129Q1^n10112300021112000S1_i2:4hliti2;2r1n200112000012112:12;Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f7f6O4f5O4O2S1`O3g00@XS1ag00A2S1bQ11f6O2Q1bQ11f9O2O2S1ci2<1HpB112<i2=2E1pB112=f1Q1DQ15Q1CQ10Q11O1Q13Q1EQ1;Q1Af9O2Q19Q1Df0O2S1dO3Q13Q18Q15Q1CQ10Q11O1Q18f1Q1_n200112000012112:12;Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f9f8O4f7O4O2O3Q1aQ1bQ11f8O2Q1bQ11f;O2O2pB112<pB112=f0Q1CQ10Q11O1Q13Q1EQ1;Q1Af<O2Q19Q1DQ1:Q1CQ10Q11O1f1f0O4O2S1eO3Q13Q18Q14Q1DQ18Q1;Q1Af1O2Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1JQ15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1Nf;O1Q1UO2Q1VO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1Nf>O1Q1UO2S1ff1O3S1gQ1TO2Q1PQ1[Q12Q1ff1O3S1hQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1gQ1hO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000n2001120000121126127Q1^n10112300021112000n2001120000121128129Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f<f;O4f:O4O2O3Q1;Q1Af2O2Q1EQ1GQ13Q1EQ1;Q1Af3O2f0O3Q14Q1DQ1HQ13Q18Q14Q1DQ18f1Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1JQ15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1Nf@O1Q1UO2Q1VO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfCO1Q1UO2S1if1O3S1jQ1TO2Q1PQ1[Q12Q1if1O3S1kQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1jQ1kO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000n2001120000121126127Q1^n10112300021112000n2001120000121128129Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fAf@O4f?O4O2S1lO3Q1aQ1bQ11f@O2Q1bQ11fCO2O2S1mpB112<i2>2E2pB112>f1Q1DQ15Q1CQ10Q11O1Q13Q1EQ1IQ1dO3Q13Q18Q15Q1CQ10Q11O1Q18f1Q14Q1DQ18Q1JQ15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1NfAO1Q1UO2Q1VO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfDO1Q1UO2S1nf1O3S1oQ1TO2Q1PQ1[Q12Q1nf1O3S1pQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1oQ1pO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000n2001120000121126127Q1^n10112300021112000n2001120000121128129Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fCfBO4fAO4O2O3Q1aQ1bQ11fBO2Q1bQ11fEO2O2pB112<pB112>f0Q1CQ10Q11O1Q13Q1EQ1;Q1Af:O2Q1eO3Q13Q18Q14Q1DQ18Q1;Q1@f1O2Q15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1NfBO1Q1UO2Q1MQ1Nf8O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfEO1Q1UO2S1qf1O3S1rQ1TO2Q1PQ1[Q12Q1qf1O3S1sQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1rQ1sO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000n2001120000121126127Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fFfEO4fDO4O2O3Q1;Q1@f2O2Q1EQ1GQ13Q1EQ1;Q1@f3O2f0O3Q14Q1DQ13Q1EQ1;Q1@f5O2f0O3Q13Q18Q14Q1DQ18f1Q15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1NfGO1Q1UO2Q1MQ1Nf=O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfJO1Q1UO2S1tf1O3S1uQ1TO2Q1PQ1[Q12Q1tf1O3S1vQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1uQ1vO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000n2001120000121126127Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fKfJO4fIO4O2S1wO3Q1aQ1bQ11fJO2Q1bQ11fMO2O2S1xpB112<i2?2E3pB112?f1Q1DQ15Q1CQ10Q11O1Q13Q1EQ1;Q1@f7O2Q1dO3Q13Q18Q15Q1CQ10Q11O1Q18f1Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1NfHO1Q1UO2Q1MQ1Nf>O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfKO1Q1UO2S1yf1O3S1zQ1TO2Q1PQ1[Q12Q1yf1O3S1{Q1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1zQ1{O4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000n2001120000121126127Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fMfLO4fKO4O2O3Q1aQ1bQ11fLO2Q1bQ11fOO2O2pB112<pB112?f0Q1CQ10Q11O1Q13Q1EQ1;Q1@f:O2Q1eO3Q13Q18Q14Q1KQ18Q1LQ1MQ1Nf2O1Q1@O2f1O2Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1NfIO1Q1UO2Q1MQ1Nf?O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfLO1Q1UO2S1|f1O3S1}Q1TO2Q1PQ1[Q12Q1|f1O3S1~Q1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1}Q1~O4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fPfOO4fNO4O2O3Q1LQ1MQ1Nf3O1Q1@O2f2O2Q14Q1KO1S20Q1FQ20f0O2S21Q13Q20Q1LQ1MQ1Nf4O1Q1@O2f3O2f0O3Q14Q1KQ13Q20Q1LQ1MQ1Nf6O1Q1@O2f5O2f0O3Q13Q18Q14Q1KQ18f1Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1NfNO1Q1UO2Q1MQ1NfDO1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfQO1Q1UO2S22f1O3S23Q1TO2Q1PQ1[Q12Q22f1O3S24Q1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q23Q24O4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fUfTO4fSO4O2S25O3Q1aQ1bQ11fTO2S26Q1bQ11fWO2O2S27pB112<i2@2E4pB112@f1Q1KQ15Q10Q12O1Q10Q11O1Q13Q20Q1LQ1MQ1Nf8O1Q1@O2f7O2Q19Q1Kf0O2S28O3Q13Q18Q15Q10Q12O1Q10Q11O1Q18f1Q11Q18Q1RQ14Q1KQ18Q1Sf1Q1MQ1MQ1NfOO1Q1UO2Q1MQ1NfEO1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfRO1Q1UO2S29f1O3S2:Q1TO2Q1PQ1[Q12Q29f1O3S2;Q1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2:Q2;O4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100n2001120000121124125Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fWfVO4fUO4O2O3Q1aQ1bQ11fVO2Q1bQ11fYO2O2pB112<pB112@f0Q10Q12O1Q10Q11O1Q13Q20Q1LQ1MQ1Nf;O1Q1@O2f:O2Q19Q1KQ1:Q10Q12O1Q10Q11O1f1f0O4O2S2<O3Q13Q18Q11Q18Q1Pf2Q1QO2Q14Q1KQ18Q1Sf2Q1MQ1MQ1NfPO1Q1UO2Q1MQ1NfFO1Q1<Q1=O1O2O2f1O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfSO1Q1UO2S2=f1O3S2>Q1TO2Q1PQ1[Q12Q2=f1O3S2?Q1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2>Q2?O4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fZfYO4fXO4O2O3Q1Pf3Q1QO2Q11Q11Q13Q18Q11Q18f0Q14Q1KQ18Q1Sf5Q1MQ2=Q1MQ1NfIO1Q1<Q1=O1O2O2f4O3S2@Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfVO1Q1UO2S2Af1O3S2BQ1TO2Q1PQ1[Q12Q2Af1O3S2CQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2BQ2CO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q1^n0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f]f\O4f[O4O2S2DO3Q1aQ1bQ11f\O2S2EQ1bQ11f_O2S2FO2S2GpB112<f0Q13Q18Q14Q1KQ18Q1Sf4Q1MQ29Q1MQ1NfHO1Q1<Q1=O1O2O2f3O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfUO1Q1UO2S2Hf1O3S2IQ1TO2Q1PQ1[Q12Q2Hf1O3S2JQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2IQ2JO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f\f[O4fZO4O2S2KO3Q2@Q20Q21Q13Q20Q1Sf6Q1MQ1MQ1NfTO1Q1UO2Q1MQ1NfJO1Q1<Q1=O1O2O2f5O3f0O3Q14Q1KQ13Q20Q1Sf8Q1MQ2AQ1MQ1NfLO1Q1<Q1=O1O2O2f7O3f0O3Q13Q18Q14Q1KQ18f1Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1WQ1PQ1XQ12Q1MQ1NfZO1Q1UO2S2Lf1O3S2MQ1TO2Q1PQ1[Q12Q2Lf1O3S2NQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2MQ2NO4f0O4O2Q1^n0100000020100n2001120000121121122Q1^n10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1faf`O4f_O4O2S2OO3Q1aQ1bQ11f`O2S2PQ1bQ11fcO2O2S2QpB112<i2A2E5pB112Af1Q1KQ15Q10Q12O1Q10Q11O1Q13Q20Q1Sf:Q1MQ1MQ1NfXO1Q1UO2Q1MQ1NfNO1Q1<Q1=O1O2O2f9O3Q28O3Q13Q18Q15Q10Q12O1Q10Q11O1Q18f1Q11Q18Q1WQ1PQ1XQ12Q1MQ1Nf[O1Q1UO2S2Rf1O3S2SQ1TO2Q1PQ1[Q12Q2Rf1O3S2TQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2SQ2TO4f0O4O2Q1^n0100000020100n2001120000121121122Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fcfbO4faO4O2O3Q1aQ1bQ11fbO2Q1bQ11feO2S2UO2pB112<pB112Af0Q10Q12O1Q10Q11O1Q13Q20Q1Sf=Q1MQ2RQ1MQ1NfQO1Q1<Q1=O1O2O2f<O3Q2<O3Q13Q18Q11Q18Q1WQ1PQ1XQ12Q1MQ1Nf\O1Q1UO2S2Vf2O3S2WQ1TO2Q1PQ1[Q12Q2Vf2O3S2XQ1TO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2WQ2XO4f1O4O2Q1^n0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fffeO4fdO4O2O3Q1WQ1PQ1XQ12Q1MQ1Nf]O1Q1UO2S2Yf3O3Q1TO2Q1PQ1[Q12Q2Yf3O3Q1TO2O2Q11Q11Q13Q18Q11Q18f0Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1Nf_O1Q1UO2S2Zf5O3Q1[Q12Q2Zf5O3O4f4O4O2S2[Q1^n0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fifhO4fgO4O2S2\O3Q1aQ1bQ11fhO2Q1bQ11fkO2S2]O2S2^pB112<f0Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1Nf^O1Q1UO2S2_f4O3Q1[Q12Q2_f4O3O4f3O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fhfgO4ffO4O2S2`O3Q13Q18Q2[Q13Q18f1Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fkfjO4fiO4O2S2aO3Q1aQ1bQ11fjO2S2bQ1bQ11fmO2S2cO2pB1000f0Q13Q18Q2[Q2\O3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1Nf`O1Q1UO2S2df6O3Q1[Q12Q2df6O3O4f5O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fjfiO4fhO4O2S2eO3g00ARS2fQ18Q10Q11O1Q18Q14Q17Q10Q11O1f0Q15Q16Q10Q11O1Q10Q11O1f0f0i2B1ln200112000012012012Bf7i2C1on10112C00021012000i2D1epB012DQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1NfaO1Q1UO2S2gf7O3Q1[Q12Q2gf7O3O4f6O4O2Q2af0O6Q13Q10Q11O1f6fiO3Q2fQ18Q10Q12O1Q18Q14Q17Q10Q12O1f0Q15Q16Q10Q11O1Q10Q12O1f0Q15Q10Q12O1Q10Q12O1Q10Q12O1f1f0n200112000012012B12Bn200112000012012012BQ12Q10Q12O1Q10Q12O1pB112Bi2E1npB112ES2hQ12Q10Q12O1Q12Q10Q12O1f1f0Q10Q12Q10Q12O1f1g00AoS2iQ12O1f5f2f0O2S2ji2F1an10112B0002002012F12Bn0112E0002001012EpB012BpB012Ei2G5skipnp?100012GQ12Q12Q12i2H1mpB112HpB112EQ12Q12Q12Q12f1f0Q1<f3f0f1O2O1n0112E00020010120pB012HpB012Ei2I3addp?100012IS2kQ1CQ12fcQ1=g00BOS2lf0O1Q1=i2J1zn0112J0003001012010120Q1UO2f9O2n10112C00021012001pB012DQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1NfbO1Q1UO2S2mf8O3Q1[Q12Q2mf8O3S2nO4f7O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1flfkO4fjO4O2f1O6Q13Q10Q12O1Q2nfkO3Q2fQ18Q10Q12O1Q18Q14Q17Q10Q12O1f0Q15Q16Q10Q11O1Q10Q12O1f0Q15Q10Q12O1Q10Q12O1Q10Q12O1f1f1n200112000012012B12Bn200112000012012012BQ2hQ12Q10Q12O1Q12Q10Q12O1f1Q2iQ12O1Q10Q12Q10Q12O1f1Q2iQ12O1g00C3S2oQ12f1Q2jO3n10112B0002002012F12Bn0112E0002001012EpB012BpB012Ei2K6firstnp?100012KQ2kQ1CQ12fdQ1=Q2lf0O1Q1=n0112J0003001012010120Q1UO2f:O2n10112C00021012001pB012DQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1NfcO1Q1UO2S2pf9O3S2qQ1[Q12Q2pf9O3O4f8O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fmflO4fkO4O2f2O6Q13Q10Q12O1Q2qfmO3Q13Q10Q12O1Q1XQ12Q1MQ1NfdO1Q1UO2f:O3fnO3f0Q13Q10Q12O1Q1XQ12Q1MQ1NfeO1Q1UO2f;O3foO3g00CSS2rQ10Q12O1Q1XQ12Q1MQ1NffO1Q1UO2S2sf<O3Q10Q12O1Q13Q10Q12O1Q1[Q12Q1MQ1NfgO1Q1UO2f=O3fpO3S2tQ13Q10Q11O1f=fpO3S2uQ1aQ1bQ11fqO2Q1bQ11ftO2S2vO2pB1000pB1000pB012BQ13Q10Q12O1Q1[Q12Q2sf<O3foO3f0Q2tQ2rQ10Q12O1Q1[Q12Q1MQ1NfhO1Q1UO2f>O3Q10Q12O1Q13Q10Q11O1f>fqO3S2wQ1aQ1bQ11frO2Q1bQ11fuO2S2xO2pB1000pB012BQ2uf0Q2wg00CoS2yQ10Q11O1frQ10Q11O1Q1aQ1bQ11fsO2Q1bQ11fvO2S2zO2pB012BQ2rQ10Q12O1Q1XQ12Q1MQ1NfjO1Q1UO2S2{f@O3S2|Q10Q12O1Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1NfkO1Q1UO2S2}fAO3Q1[Q12Q2}fAO3S2~O4S30f@O4O2S31Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f0ftO4fsO4O2O3Q1aQ2vQ1bQ11fwO2S32O2pB112<i2L3litpB012LQ13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2|Q1[Q12Q2{f@O3O4f?O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2|fsO4frO4O2O3Q2rQ10Q12O1Q2~Q10Q12O1Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1NflO1Q1UO2S33fBO3S34Q1[Q12Q33fBO3O4fAO4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q34f0O4ftO4O2O3Q1aQ2xQ1bQ11fxO2O2pB112<i2M3dstpB012MQ13Q18Q31Q19Q17Q1:Q16Q10Q11O1Q30fsO4O2O3Q2yQ10Q11O1ftQ10Q11O1Q13Q20Q1SfOQ1MQ1MQ1NfmO1Q1UO2S35Q1MQ1NfcO1Q1<Q1=O1O2O2fNO3Q19Q1KQ1:Q10Q12O1Q10Q11O1fCf0O4O2O3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q1MQ1NfnO1Q1UO2S36fDO3Q1[Q12Q36fDO3O4S37f1O4O2Q19Q17Q1:Q16Q10Q11O1Q37fvO4O2O3Q1aQ32Q1bQ11fzO2S38O2pB112<pB112ApB0122Q13Q20Q1SfNQ1MQ33Q1MQ1NfbO1Q1<Q1=O1O2O2fMO3Q19Q1KQ1:Q10Q12O1Q10Q11O1fBftO4O2O3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1XQ12Q35fCO3Q1[Q12Q35fCO3O4fuO4O2S39Q39O3g00DMS3:Q1AfyfnfmflO5Q1aQ2cQ1bQ11fyO2O2Q3:Q1AfnfefdfcO5Q1aQ1bQ11fdO2Q1bQ11fnO2O2Q3:Q1@fef\f[fZO5Q1aQ1bQ11f[O2Q2UO2g00F4Q1MQ1Nf]O1Q1@O2f\fSfRfQO5Q1aQ1bQ11fRO2Q2EO2g00GafTQ1MQ1MQ1NfrO1Q1UO2Q1MQ1NfhO1Q1<Q1=O1O2O2fSfHfzf5O6Q1aQ38Q1bQ11fSO2O2g00IKQ1aQ1bQ11f{O2S3;Q1bQ11f~O2S3<O2g00J6S3=g00JRS3>Q3;O1S3?Q3>Q3<O1S3@O2g00K2S3AQ12Q1CQ1aQ3>Q3=g00KWS3BQ3;Q3?Q1FQ1CQ3?O2S3CQ3<Q3@Q1FQ1CQ3@O2O<g00L9S3DQ1aQ3;Q26O2Q3=Q3?Q3>Q26O1S3EO2S3FQ3AQ12Q1CQ1aQ3>Q3=Q3BQ3;Q3?Q3CQ26Q3EQ1FQ1CQ3EO2O<f0O4Q3FQ3DQ1aQ1bQ11fUO2S3GQ2FO2Q3=Q3>Q3GO1S3HQ3>Q2FO1S3IO2S3JQ3AQ12Q1CQ1aQ3>Q3=Q3BQ3GQ3HQ1FQ1CQ3HO2Q2FQ3IQ1FQ1CQ3IO2O<f2O4Q3JQ3DQ1aQ2PQ2bO2Q3=Q3>Q2PO1S3KQ3>Q2bO1S3LO2S3MQ3AQ12Q1CQ1aQ3>Q3=Q3BQ2PQ3KQ1FQ1CQ3KO2Q2bQ3LQ1FQ1CQ3LO2O<f4O4Q3MQ3DQ1aQ2]Q2xO2Q3=Q3>Q2]O1S3NQ3>Q2xO1S3OO2S3PQ3AQ12Q1CQ1aQ3>Q3=Q3BQ2]Q3NQ1FQ1CQ3NO2Q2xQ3OQ1FQ1CQ3OO2O<f6O4Q3PQ3DQ1aQ2zQ1bQ11p+01CO2S3QO2Q3=Q3>Q2zO1S3RQ3>Q3QO1S3SO2S3TQ3AQ12Q1CQ1aQ3>Q3=Q3BQ2zQ3RQ1FQ1CQ3RO2Q3QQ3SQ1FQ1CQ3SO2O<f8O4Q3Tg00L`S3UQ32O1Q3=g00MES3VQ3>Q32O1O2Q3UQ1bQ11fZO2S3WO1Q3=Q3VQ3>Q3WO1O2Q3UQ3QO1Q3=Q3VQ3SO2Q3UQ1bQ11fpO2S3XO1Q3=Q3VQ3>Q3XO1O2Q3UQ1bQ11fgO2S3YO1Q3=Q3VQ3>Q3YO1O2Q3UQ1bQ11p+01IO2S3ZO1Q3=Q3VQ3>Q3ZO1O2Q1CQ1CQ1CQ1CQ1CQ1CQ2og00McS3[g00NOg00O;S3\Q1Cg00OdS3]Q1CQ1AO2Q3\Q1CQ3]Q1CQ1@O2Q3\Q1CQ3]Q1CQ1?O2Q3\Q1CQ3]Q1CQ1>O2Q3\Q1CQ3]Q1CQ1<Q1=O1O2Q3]Q1CQ1=O2O3O3O3O3O3g00PMO2Q2iQ3[O1O3Q10Q3[O1g00Q9S3^Q1CQ3^Q1Cg00QWS3_Q1Cf4O2f2Q3_Q1Cf6O2O4f1Q3^Q1CQ3_Q1Cf5O2f3g00R5Q1CO1O4O4g00RSQ1CO1g00S1S3`g00SUS3aQ1CO1g00T@S3bg00T_S3cQ3cg00U?S3dg00U_S3eQ3aQ1CO1Q3bQ3cQ3cQ3dg00VCS3fQ1Cg00VnS3gQ1Cg00WQS3hg00X6S3ig00X[S3jO1O1O2S3kg00Y@S3lQ3gQ1CQ3hQ3jO1O2S3mO4g00YgS3nO7Q1]Q3cO1Q3`Q3aQ1CO1Q3bQ3cQ3cQ3dQ3eQ3aQ1CO1Q3bQ3cQ3cQ3dQ3fQ1CQ3gQ1CQ3iQ3hQ3jO1O1O2S3oQ3lQ3kO4Q3nO7Q1]Q3cO1Q3`Q3aQ1CO1Q3bQ3cQ3cQ3dQ3eQ3aQ1CO1Q3bQ3cQ3cQ3dQ3fQ1CQ3gQ1CQ3hQ3hQ3jO1O1O2S3pQ3lQ3oO4Q3nO7Q1]Q3cO1Q3`Q3aQ1CO1Q3bQ3cQ3cQ3dQ3eQ3aQ1CO1Q3bQ3cQ3cQ3dQ3fQ1CQ3gQ1CQ3iQ3jO1O2S3qQ3lQ3pO4Q3nO7Q1]Q3cO1Q3`Q3aQ1CO1Q3bQ3cQ3cQ3dQ3eQ3aQ1CO1Q3bQ3cQ3cQ3dQ3fQ1CQ3gQ1CQ3jO2S3rQ3lQ3qO4Q3nO7Q1]Q3cO1Q3eQ3aQ1CO1Q3bQ3cQ3cQ3dQ3fQ1CQ3rQ3lQ3mO4Q3nO7O8O8O8O8O8g00ZGQ3aQ1CO1Q3dO2g00Zif0f2Q1FQ11g00[[S3sO2Q13Q11g00\;f0f2O2Q3sO3dg00\gQ1CQ3Vf1O3O4i2N4__ffpB212Ni2O8__varmappB212Oi2P5__witpB212Pi2Q4__x1pB012Qi2R4__x2pB012Ri2S4__x3pB012Si2T4__x4pB012Ti2U4__x5pB012Ui2V4__x6pB012VQ1CQ1CQ1CQ1CQ1CQ1CQ3=f5f1O2Q3=f5f6O2S3tQ3tQ3tQ3=f4f6O2Q3tpB1000pB1000pB1000pB1000pB1000pB112QpB112RpB112SpB112TpB112UpB112Vf0Q3@Q3>Q2vO1Q3LQ3KQ3>Q1bQ11p+01KO2O1Q3>Q1bQ11p+01HO2O1f7f8f9f:f;O;i2W7__arithpB212Wi2X5cstr4pB212Xi2Y5cstr3pB212Yi2Z5cstr2pB212Zi2[5cstr1pB212[i2\5cstr0pB212\i2]4cstrpB212]i2^2H5pB212^pB212^pB212^pB212^pB212^O4i2_2H4pB212_i2`2H3pB212`i2a2H2pB212ai2b2H1pB212bi2c2H0pB212cpB012<pB012AfAf3f@f0O8pB012<ftf4f0O7pB012<ftf5f;O7f?f0O6pB212_pB012`fqf0O6pB212`pB012afpf0O6pB212apB012bf0O1pB212bf0O1pB212bf0O1pB212bpB012cf0O1pB012cn201212C000010101Q18Q13Q18f0Q2eO3Q1aQ1bQ11fiO2Q1bQ11flO2O2pB1000pB012CQ2\O1f0Q1FQ18Q2eO2O1pB212cpB012<Q13Q18Q1^Q2`O3Q2rQ18Q1^Q18Q14Q17p-0f0g00]FS3ug00]cn10112C00021000000pB012DS3vg00^?S3wQ2\f0O6Q3ug00^[S3xQ2^f0O2pB212cpB012<i2d1bn0112d01020101f1O1pB212dpB012<pB012ApB0122pB0121f1f0O2n200112001012112B12BpB0120f0O1Q13Q20Q1Sf7Q1MQ2HQ1MQ1NfKO1Q1<Q1=O1O2O2f6O3Q1]Q1KO1S3yO3Q13Q18Q1^Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f`f_O4f^O4O2O3Q2rQ18Q1^Q3vQ3wQ2Of0O6Q3uQ3xQ2Qf0O2pB212cpB012<pB012An10112C01021112001f0f2O2pB212ApB212CpB012<Q13Q18Q1^Q2KO3Q2rQ18Q1^Q3vQ3wQ2Df0O6Q3uQ3xQ2Gf0O2pB212cpB012<n0112d01020101f1O1pB212dpB012<pB012@pB0125pB0124f1f0O2n200112001012112B12BpB0120f0O1Q13Q20Q1LQ1MQ1Nf5O1Q1@O2f4O2Q3yO3Q13Q18Q1^Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fTfSO4fRO4O2O3Q2rQ18Q1^Q3vQ3wQ25f0O6Q3uQ3xQ27f0O2pB212cpB012<pB012@n10112C01021112001f0f2O2pB212@pB212CpB012<pB012?pB0127pB0126f1f0O2n200112001012112J12BpB0120f0O1Q13Q1EQ1;Q1@f4O2Q1]Q1DO1S3zO3Q13Q18Q1^Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fJfIO4fHO4O2O3Q2rQ18Q1^Q3vQ3wQ1wf0O6Q3uQ3xQ1xf0O2pB212cpB012<pB012?n10112C01021112001f0f2O2pB212?pB212CpB012<pB012>pB0129pB0128f1f0O2n200112001012112J12BpB0120f0O1Q13Q1EQ1BQ3zO3Q13Q18Q1^Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f@f?O4f>O4O2O3Q2rQ18Q1^Q3vQ3wQ1lf0O6Q3uQ3xQ1mf0O2pB212cpB012<pB012>n10112C01021112001f0f2O2pB212>pB212CpB012<pB012=pB012;pB012:f1f0O2n200112001012112J12BpB0120f0O1Q13Q1EQ1;Q1Af6O2Q3zO3Q13Q18Q1^Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f6f5O4f4O4O2O3Q2rQ18Q1^Q3vQ3wQ1`f0O6Q3uQ3xQ1cf0O2pB212cpB012<pB012=n10112C01021112001f0f2O2pB212=pB212CpB012<i2e3rempB012epB012MpB012Li2f4bitspB012fo").
Qed.

(** THE postcondition the rest of the development needs: both trees that come
    out of a dynamic header are valid at [maxBits = 15], so
    [Huff.canonical_prefix_free] and [Huff.hdecode_code_for] apply to
    them. *)
Lemma decode_dynamic_tables_valid : forall bits lit dst rem,
  decode_dynamic_tables bits = Some (lit, dst, rem) ->
  ValidLengths lit 15%nat /\ ValidLengths dst 15%nat.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1p%2p%3p'2g0000S10g000PS11O1Q10g0010S12O1Q10Q12O1Q10Q11O1g001OS13g001iS14g002KS15Q15Q10Q12O1Q10Q12O1O2S16Q10Q11O1O2S17O1S18g002kf3O1g004[S19Q17g005=S1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f2f1O4f0O4O2O3g005]S1;g007:S1<Q1<Q1<Q1<Q1<g007YS1=O1O1O1O1S1>O1S1?f4O2Q14Q15g0088S1@Q10Q11O1O2S1AO1S1BQ14Q1AQ13Q18Q14Q1AQ18f0Q15Q1@Q10Q11O1Q18f0Q14Q1AQ18Q1;Q1?f0O2Q15Q1@Q10Q11O1Q18f0Q14Q1AQ18Q1;Q1>f0O2S1CQ15Q1@Q10Q11O1Q18f0Q14Q15Q10Q12O1Q10Q11O1O2S1DQ18g0090S1Eg00:ZS1Fg00;1S1Gf1O1Q1>O2f0O2S1HQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18g00;QS1If1Q1<Q1<Q1?O1O1S1JO2S1KQ14Q1DQ18g00=4S1Lf1Q1FQ1FQ1Gf:O1Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1JO1O1O1O1O1O1O1O1S1MO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1NO2Q1FQ1Gf7O1Q1<Q1=O1O2S1OO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18g00>[S1PQ1Ig00?9S1QQ12Q1FQ1Gf=O1Q1NO2S1Rf1O3S1SQ1MO2Q1Ig00?XS1TQ12Q1Rf1O3S1UQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1SQ1UO4f0O4O2g00@6Q17O1S1Vn0100000020100i201pi212lsi222r5n2001120000121121122Q1Vi231xn10112300021112000Q1Vn0100000020100i242cli252r4n2001120000121124125Q1Vn10112300021112000i265hcleni272r3n2001120000121126127Q1Vn10112300021112000i285hdisti292r2n2001120000121128129Q1Vn10112300021112000S1Wi2:4hliti2;2r1n200112000012112:12;S1XQ1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f5f4O4f3O4O2S1YO3g00_:S1Zg00_US1[f6Q1MO2Q1[f5Q1MO2O2S1\i2<1HpB112<f0Q1AQ15Q1@Q10Q11O1Q13Q18Q1XQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f7f6O4f5O4O2O3Q1ZQ1[f8Q1MO2Q1[f7Q1MO2O2pB112<f0Q1@Q10Q11O1Q13Q18Q1WQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f:f9O4f8O4O2O3Q1;Q1?f1O2Q1BQ14Q1AQ13Q18Q14Q1AQ18f0Q15Q1@Q10Q11O1Q18f0Q14Q1AQ18Q1CQ15Q1@Q10Q11O1Q18f0Q14Q1DQ18Q1HQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1RQ1OO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1Gf@O1Q1NO2S1]f1O3S1^Q1MO2Q1IQ1TQ12Q1]f1O3S1_Q1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1^Q1_O4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q1Vn10112300021112000n2001120000121126127Q1Vn10112300021112000n2001120000121128129Q1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f=f<O4f;O4O2S1`O3Q1ZQ1[f>Q1MO2Q1[f=Q1MO2O2S1apB112<f0Q1AQ15Q1@Q10Q11O1Q13Q18Q15Q1@Q10Q11O1Q18f0Q14Q1AQ18Q1CQ15Q1@Q10Q11O1Q18f0Q14Q1DQ18Q1HQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1FQ1Gf>O1Q1NO2Q1OO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfAO1Q1NO2S1bf1O3S1cQ1MO2Q1IQ1TQ12Q1bf1O3S1dQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1cQ1dO4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q1Vn10112300021112000n2001120000121126127Q1Vn10112300021112000n2001120000121128129Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f?f>O4f=O4O2O3Q1ZQ1[f@Q1MO2Q1[f?Q1MO2O2pB112<f0Q1@Q10Q11O1Q13Q18Q14Q1AQ18Q1CQ15Q1@Q10Q11O1Q18f0Q14Q1DQ18Q1HQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1FQ1Gf?O1Q1NO2Q1OO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfBO1Q1NO2S1ef1O3S1fQ1MO2Q1IQ1TQ12Q1ef1O3S1gQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1fQ1gO4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q1Vn10112300021112000n2001120000121126127Q1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fBfAO4f@O4O2O3Q1;Q1>f1O2Q1BQ14Q1AQ13Q18Q14Q1AQ18f0Q15Q1@Q10Q11O1Q18f0Q14Q1DQ18Q1HQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1eQ1FQ1Gf:O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfEO1Q1NO2S1hf1O3S1iQ1MO2Q1IQ1TQ12Q1hf1O3S1jQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1iQ1jO4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q1Vn10112300021112000n2001120000121126127Q1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fEfDO4fCO4O2S1kO3Q1ZQ1[fFQ1MO2Q1[fEQ1MO2O2S1lpB112<f0Q1AQ15Q1@Q10Q11O1Q13Q18Q15Q1@Q10Q11O1Q18f0Q14Q1DQ18Q1HQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1FQ1GfCO1Q1NO2Q1FQ1Gf;O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfFO1Q1NO2S1mf1O3S1nQ1MO2Q1IQ1TQ12Q1mf1O3S1oQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1nQ1oO4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q1Vn10112300021112000n2001120000121126127Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fGfFO4fEO4O2O3Q1ZQ1[fHQ1MO2Q1[fGQ1MO2O2pB112<f0Q1@Q10Q11O1Q13Q18Q14Q1DQ18Q1HQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1FQ1GfDO1Q1NO2Q1FQ1Gf<O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfGO1Q1NO2S1pf1O3S1qQ1MO2Q1IQ1TQ12Q1pf1O3S1rQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1qQ1rO4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fJfIO4fHO4O2O3Q1EQ1FQ1Gf2O1Q1>O2f1O2Q14Q1DO1S1sQ14Q1DQ13Q18Q14Q1DQ18f0Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1pQ1FQ1Gf?O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfJO1Q1NO2S1tf1O3S1uQ1MO2Q1IQ1TQ12Q1tf1O3S1vQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1uQ1vO4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fMfLO4fKO4O2S1wO3Q1ZQ1[fNQ1MO2Q1[fMQ1MO2O2S1xpB112<f0Q1DQ15Q10Q12O1Q10Q11O1Q13Q18Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1FQ1GfHO1Q1NO2Q1FQ1Gf@O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfKO1Q1NO2S1yf1O3S1zQ1MO2Q1IQ1TQ12Q1yf1O3S1{Q1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1zQ1{O4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100n2001120000121124125Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fOfNO4fMO4O2O3Q1ZQ1[fPQ1MO2Q1[fOQ1MO2O2pB112<f0Q10Q12O1Q10Q11O1Q13Q18Q11Q18Q1KQ14Q1DQ18Q1Lf1Q1FQ1FQ1GfIO1Q1NO2Q1FQ1GfAO1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfLO1Q1NO2S1|f1O3S1}Q1MO2Q1IQ1TQ12Q1|f1O3S1~Q1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1}Q1~O4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fRfQO4fPO4O2O3Q1If2Q1JO2Q11Q11Q13Q18Q11Q18f0Q14Q1DQ18Q1Lf4Q1FQ1|Q1FQ1GfDO1Q1<Q1=O1O2O2f3O3S20Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfOO1Q1NO2S21f1O3S22Q1MO2Q1IQ1TQ12Q21f1O3S23Q1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q22Q23O4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q1Vn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fUfTO4fSO4O2S24O3Q1ZQ1[fVQ1MO2Q1[fUQ1MO2O2S25pB112<f0Q13Q18Q14Q1DQ18Q1Lf3Q1FQ1yQ1FQ1GfCO1Q1<Q1=O1O2O2f2O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfNO1Q1NO2S26f1O3S27Q1MO2Q1IQ1TQ12Q26f1O3S28Q1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q27Q28O4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fTfSO4fRO4O2S29O3Q20Q1sQ14Q1DQ13Q18Q14Q1DQ18f0Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfQO1Q1NO2S2:f1O3S2;Q1MO2Q1IQ1TQ12Q2:f1O3S2<Q1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2;Q2<O4f0O4O2Q1Vn0100000020100n2001120000121121122Q1Vn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fWfVO4fUO4O2S2=O3Q1ZQ1[fXQ1MO2Q1[fWQ1MO2O2S2>pB112<f0Q1DQ15Q10Q12O1Q10Q11O1Q13Q18Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfRO1Q1NO2S2?f1O3S2@Q1MO2Q1IQ1TQ12Q2?f1O3S2AQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2@Q2AO4f0O4O2Q1Vn0100000020100n2001120000121121122Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fYfXO4fWO4O2O3Q1ZQ1[fZQ1MO2Q1[fYQ1MO2O2pB112<f0Q10Q12O1Q10Q11O1Q13Q18Q11Q18Q1PQ1IQ1QQ12Q1FQ1GfSO1Q1NO2S2Bf1O3S2CQ1MO2Q1IQ1TQ12Q2Bf1O3S2DQ1MO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2CQ2DO4f0O4O2Q1Vn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f\f[O4fZO4O2O3Q1PQ1IQ1QQ12Q1FQ1GfTO1Q1NO2S2Ef2O3Q1MO2Q1IQ1TQ12Q2Ef2O3Q1MO2O2Q11g008VS2FQ11f0O2Q13Q11Q1PQ1IQ1QQ12Q1FQ1GfUO1Q1NO2S2Gf3O3Q1MO2Q1IQ1TQ12Q2Gf3O3Q1MO2O2f0O3Q11Q13Q11Q1PQ1IQ1QQ12Q1FQ1GfWO1Q1NO2S2Hf5O3S2IQ1MO2Q1IQ1TQ12Q2Hf5O3S2JQ1MO2O2f0O3Q13Q18Q11Q18f1Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1QQ12Q1FQ1GfXO1Q1NO2S2Kf6O3Q1TQ12Q2Kf6O3O4f5O4O2Q1Vn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1faf`O4f_O4O2S2LO3Q1ZQ1[fbQ1MO2Q1[faQ1MO2O2S2MpB112<i2=2EvpB112=f1Q13Q11Q1PQ1IQ1QQ12Q1FQ1GfVO1Q1NO2S2Nf4O3Q1MO2Q1IQ1TQ12Q2Nf4O3Q1MO2O2S2Og00[[S2PO3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2IQ2JO4f4O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f`f_O4f^O4O2S2QO3Q11Q11Q1ZQ13Q11Q1Pf1f0O2Q2PO3Q1ZQ13Q11f2Q2PO3S2RQ13Q11f1Q2PO3S2SO2pB1000S2TQ1ZQ2SQ13Q11f0Q2PO3O2Q13Q11Q1Pf2f1O2Q2PO3S2UpB1000Q2UQ1ZQ13Q11f3Q2PO3Q2RO2pB1000g00a5f1f0O2f1n2001000000120000000i2>2b2pB012>i2?2b1pB012?Q11Q11Q2TpB112>pB112?f0Q1IQ1QQ12Q1FQ1GfYO1Q1NO2S2Vf7O3Q1MO2S2WQ1IQ1TQ12Q2Vf7O3Q1MO2S2Xf2O3Q1ZQ13Q11Q2WQ2PO3Q13Q11Q2XQ2PO3O2Q1ZQ13Q11Q1IQ1QQ12Q1FQ1GfZO1Q1NO2S2Yf8O3Q1MO2Q2PO3Q13Q11Q1IQ1TQ12Q2Yf8O3Q1MO2Q2PO3Q1ZQ1[fdQ1MO2Q1[fcQ1MO2O2f0Q13Q11Q1IQ1QQ12Q1FQ1Gf\O1Q1NO2f:O3Q1MO2Q2PO3Q13Q11Q1IQ1TQ12Q1FQ1Gf]O1Q1NO2f;O3Q1MO2Q2PO3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1QQ12Q1FQ1Gf^O1Q1NO2S2Zf<O3Q1TQ12Q2Zf<O3O4f;O4O2S2[Q13Q18f1Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fifhO4fgO4O2S2\O3Q1ZQ1[fjQ1MO2Q1[fiQ1MO2S2]O2pB1000f6Q13Q18Q2[Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fgffO4feO4O2S2^O3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1QQ12Q1FQ1Gf_O1Q1NO2S2_f=O3Q1TQ12Q2_f=O3O4f<O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fhfgO4ffO4O2S2`O3g00ARS2aQ18Q10Q11O1Q18Q14Q17Q10Q11O1f0Q15Q16Q10Q11O1Q10Q11O1f0f0i2@1ln200112000012012012@f>i2A1on10112A00021012000i2B1epB012BQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1QQ12Q1FQ1Gf`O1Q1NO2S2bf>O3Q1TQ12Q2bf>O3O4f=O4O2Q2\f0O6Q13Q10Q11O1f=fgO3Q2aQ18Q10Q12O1Q18Q14Q17Q10Q12O1f0Q15Q16Q10Q11O1Q10Q12O1f0Q15Q10Q12O1Q10Q12O1Q10Q12O1f1f0n200112000012012@12@n200112000012012012@Q12Q10Q12O1Q10Q12O1pB112@i2C1npB112CS2cQ12Q10Q12O1Q12Q10Q12O1f1f0Q10Q12Q10Q12O1f1g00AoS2dQ12O1f5f2f0O2S2ei2D1an10112@0002002012D12@n0112C0002001012CpB012@pB012Ci2E5skipnp?100012EQ12Q12Q12i2F1mpB112FpB112CQ12Q12Q12Q12f1f0Q1<f3f0f1O2O1n0112C00020010120pB012FpB012Ci2G3addp?100012GS2fQ1@Q12fbQ1=g00BOS2gf0O1Q1=i2H1zn0112H0003001012010120Q1NO2f@O2n10112A00021012001pB012BQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1QQ12Q1FQ1GfaO1Q1NO2S2hf?O3Q1TQ12Q2hf?O3S2iO4f>O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fjfiO4fhO4O2f1O6Q13Q10Q12O1Q2ifiO3Q2aQ18Q10Q12O1Q18Q14Q17Q10Q12O1f0Q15Q16Q10Q11O1Q10Q12O1f0Q15Q10Q12O1Q10Q12O1Q10Q12O1f1f1n200112000012012@12@n200112000012012012@Q2cQ12Q10Q12O1Q12Q10Q12O1f1Q2dQ12O1Q10Q12Q10Q12O1f1Q2dQ12O1g00C3Q12f1Q2eO3n10112@0002002012D12@n0112C0002001012CpB012@pB012Ci2I6firstnp?100012IQ2fQ1@Q12fcQ1=Q2gf0O1Q1=n0112H0003001012010120Q1NO2fAO2n10112A00021012001pB012BQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1QQ12Q1FQ1GfbO1Q1NO2S2jf@O3S2kQ1TQ12Q2jf@O3O4f?O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fkfjO4fiO4O2f2O6Q13Q10Q12O1Q2kfkO3Q13Q10Q12O1Q1QQ12Q1FQ1GfcO1Q1NO2fAO3flO3f0Q13Q10Q12O1Q1QQ12Q1FQ1GfdO1Q1NO2fBO3fmO3g00CSS2lQ10Q12O1Q1QQ12Q1FQ1GfeO1Q1NO2S2mfCO3Q10Q12O1Q13Q10Q12O1Q1TQ12Q1FQ1GffO1Q1NO2fDO3fnO3S2nQ13Q10Q11O1fDfnO3S2oQ1ZQ1[f2Q1MO2Q1[fpQ1MO2O2pB1000pB1000pB012@Q13Q10Q12O1Q1TQ12Q2mfCO3fmO3f0Q2nQ2lQ10Q12O1Q1TQ12Q1FQ1GfgO1Q1NO2fEO3Q10Q12O1Q13Q10Q11O1fEfoO3S2pQ1ZQ1[Q1QQ12Q1FQ1GfiO1Q1NO2S2qfGO3S2rQ1MO2Q1[f1Q1MO2O2pB1000pB012@Q2of0Q2pg00CoS2sQ10Q11O1fpQ10Q11O1Q1ZQ1[Q1QQ12Q1FQ1GfjO1Q1NO2S2tfHO3S2uQ1MO2Q1[Q1TQ12Q2tfHO3S2vQ1MO2O2pB012@Q2lQ10Q12O1Q2rQ10Q12O1Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2uQ2vO4S2wfGO4O2S2xQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f0frO4fqO4O2O3Q1ZQ1[Q1QQ12Q1FQ1GfkO1Q1NO2S2yfIO3S2zQ1MO2Q1[Q1TQ12Q2yfIO3S2{Q1MO2O2pB112<i2J3litpB012JQ13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2rQ1TQ12Q2qfGO3O4fFO4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2rfqO4fpO4O2O3Q2lQ10Q12O1Q2vQ10Q12O1Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2zQ2{O4S2|fHO4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2zf0O4frO4O2O3Q1ZQ1[Q1QQ12Q1FQ1GflO1Q1NO2S2}fJO3S2~Q1MO2S30Q1[Q1TQ12Q2}fJO3S31Q1MO2S32O2pB112<i2K3dstpB012KQ13Q18Q2xQ19Q17Q1:Q16Q10Q11O1Q2wfqO4O2O3Q2sQ10Q11O1frQ10Q11O1Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2~Q31O4S33f0O4O2Q19Q17Q1:Q16Q10Q11O1Q33fsO4O2O3Q1ZQ1[Q1QQ12Q1FQ1GfmO1Q1NO2S34fKO3Q1MO2Q1[Q1TQ12Q34fKO3Q1MO2O2pB112<pB0122Q13Q18Q19Q17Q1:Q16Q10Q11O1Q2|frO4O2S35Q35O3g00aVQ30Q32g00b1S36Q2~Q1Mf?O3Q36Q31Q1Mf>O3O4pB012<fHf3f0O7pB012<frf4f0O7pB012<frf5fAO7fFf0O6i2L2H4pB212Li2M2H3pB012Mfof0O6pB212Mi2N2H2pB012Nfnf0O6pB212Ni2O2H1pB012Of0O1pB212Of0O1pB212Of0O1pB212Oi2P2H0pB012Pf0O1pB012Pn201212A000010101Q18Q13Q18f0Q2`O3Q1ZQ2]Q1[fhQ1MO2O2pB1000pB012AQ2^O1f0Q2FQ18Q2`O2O1pB212Pi2Q2HdpB012Qi2R2HlpB012Rf1f0O2n2111000010121000000pB212=pB212PpB012<pB012=Q13Q11Q2Og00cYO3Q13Q18Q1VQ2QO3Q2lQ18Q1VQ18Q14Q17p-0f0g00]FS37g00]cn10112A00021000000pB012BS38g00^?S39Q2Lf0O6Q37g00^[S3:Q2Mf0O2pB212PpB012<pB012=i2S1bn0112S01020101f0f2O2pB212=pB212SpB012<pB0122pB0121f1f0O2n200112001012112@12@pB0120f0O1Q13Q18Q1VQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fVfUO4fTO4O2O3Q2lQ18Q1VQ38Q39Q2=f0O6Q37Q3:Q2>f0O2pB212PpB012<n10112A01021112001f1O1pB212ApB012<Q13Q18Q1VQ29O3Q2lQ18Q1VQ38Q39Q24f0O6Q37Q3:Q25f0O2pB212PpB012<n0112S01020101f1O1pB212SpB012<pB0125pB0124f1f0O2n200112001012112@12@pB0120f0O1Q13Q18Q1VQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fLfKO4fJO4O2O3Q2lQ18Q1VQ38Q39Q1wf0O6Q37Q3:Q1xf0O2pB212PpB012<n10112A01021112001f1O1pB212ApB012<pB0127pB0126f1f0O2n200112001012112H12@pB0120f0O1Q13Q18Q1VQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fDfCO4fBO4O2O3Q2lQ18Q1VQ38Q39Q1kf0O6Q37Q3:Q1lf0O2pB212PpB012<n10112A01021112001f1O1pB212ApB012<pB0129pB0128f1f0O2n200112001012112H12@pB0120f0O1Q13Q18Q1VQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f<f;O4f:O4O2O3Q2lQ18Q1VQ38Q39Q1`f0O6Q37Q3:Q1af0O2pB212PpB012<n10112A01021112001f1O1pB212ApB012<pB012;pB012:f1f0O2n200112001012112H12@pB0120f0O1Q13Q18Q1VQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f4f3O4f2O4O2O3Q2lQ18Q1VQ38Q39Q1Yf0O6Q37Q3:Q1\f0O2pB212PpB012<n10112A01021112001f1O1pB212ApB012<i2T3rempB012TpB012KpB012Ji2U4bitspB012Uo").
Qed.

(** The RFC's HLIT/HDIST offsets, visible in the output shape.  257..288
    literal/length lengths and 1..32 distance lengths. *)
Lemma decode_dynamic_tables_sizes : forall bits lit dst rem,
  decode_dynamic_tables bits = Some (lit, dst, rem) ->
  (257 <= length lit <= 288)%nat /\ (1 <= length dst <= 32)%nat.
Proof.
  ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1p%2p%3p%4p%5p'2g0000S10g000PS11O1Q10g0010S12O1Q10Q12O1Q10Q11O1g001OS13g001iS14g002KS15Q15Q10Q12O1Q10Q12O1O2S16Q10Q11O1O2S17O1S18g002kf3O1g004[S19Q17g005=S1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f2f1O4f0O4O2O3g005]S1;g007:S1<Q1<Q1<Q1<Q1<g007YS1=O1O1S1>O1S1?O1S1@O1S1Af4O2S1BQ14Q15g0088S1CQ10Q11O1O2S1DO1S1Eg008VS1FQ1Ef0O2S1GQ13Q1EQ1;Q1Af5O2f0O3S1HQ14Q1DQ13Q1EQ1;Q1Af7O2S1If0O3Q13Q18Q14Q1DQ18f1Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1;Q1Af0O2Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1;Q1@f0O2S1JQ15Q1CQ10Q11O1Q18f0Q14Q15Q10Q12O1Q10Q11O1O2S1KQ18g0090S1Lg00:ZS1Mg00;1S1Nf1O1Q1@O2f0O2S1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18g00;QS1Pf1Q1<Q1<Q1AO1S1QO1S1RO2S1SQ14Q1KQ18g00=4S1Tf1Q1MQ1MQ1Nf:O1Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1RO1S1UO1S1VO1O1O1O1O1O1S1WO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1XO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1YO2Q1MQ1Nf7O1Q1<Q1=O1O2S1ZO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18g00>[S1[Q1Pg00?9S1\Q12Q1MQ1Nf=O1Q1YO2S1]f1O3S1^Q1WO2Q1Pg00?XS1_Q12Q1]f1O3S1`Q1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1^Q1`O4f0O4O2g00@6S1aQ17O1S1bn0100000020100i201pi212lsi222r5n2001120000121121122Q1bi231xn10112300021112000Q1bn0100000020100i242cli252r4n2001120000121124125Q1bn10112300021112000i265hcleni272r3n2001120000121126127Q1bn10112300021112000i285hdisti292r2n2001120000121128129Q1bn10112300021112000S1ci2:4hliti2;2r1n200112000012112:12;Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f7f6O4f5O4O2S1dO3g00_:S1eQ1eg00@XS1fQ1Yg00A2S1gQ12f8O2S1hO2Q1fQ1hQ1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<Q1YO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12f7O2S1jO2Q1fQ1jQ1XO2O2O2S1ki2<1HpB112<i2=2E1pB112=f1Q1DQ15Q1CQ10Q11O1Q13Q1EQ1;Q1Af9O2Q19Q1Df0O2S1lO3Q13Q18Q15Q1CQ10Q11O1Q18f1Q1cn200112000012112:12;Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f9f8O4f7O4O2O3Q1eQ1eQ1fQ1YQ1gQ12f:O2S1mO2Q1fQ1mQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12f9O2S1nO2Q1fQ1nQ1XO2O2O2pB112<pB112=f0Q1CQ10Q11O1Q13Q1EQ1;Q1Af<O2Q19Q1DQ1:Q1CQ10Q11O1f1f0O4O2S1oO3Q13Q18Q14Q1DQ18Q1;Q1Af1O2Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1JQ15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1Nf;O1Q1YO2Q1ZO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1Nf>O1Q1YO2S1pf1O3S1qQ1WO2Q1PQ1_Q12Q1pf1O3S1rQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1qQ1rO4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000n2001120000121126127Q1bn10112300021112000n2001120000121128129Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f<f;O4f:O4O2O3Q1;Q1Af2O2Q1EQ1GQ13Q1EQ1;Q1Af3O2f0O3Q14Q1DQ1HQ13Q18Q14Q1DQ18f1Q15Q1CQ10Q11O1Q18f0Q14Q1DQ18Q1JQ15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1Nf@O1Q1YO2Q1ZO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfCO1Q1YO2S1sf1O3S1tQ1WO2Q1PQ1_Q12Q1sf1O3S1uQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1tQ1uO4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000n2001120000121126127Q1bn10112300021112000n2001120000121128129Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fAf@O4f?O4O2S1vO3Q1eQ1eQ1fQ1YQ1gQ12fBO2S1wO2Q1fQ1wQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fAO2S1xO2Q1fQ1xQ1XO2O2O2S1ypB112<i2>2E2pB112>f1Q1DQ15Q1CQ10Q11O1Q13Q1EQ1IQ1lO3Q13Q18Q15Q1CQ10Q11O1Q18f1Q14Q1DQ18Q1JQ15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1NfAO1Q1YO2Q1ZO2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfDO1Q1YO2S1zf1O3S1{Q1WO2Q1PQ1_Q12Q1zf1O3S1|Q1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1{Q1|O4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000n2001120000121126127Q1bn10112300021112000n2001120000121128129Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fCfBO4fAO4O2O3Q1eQ1eQ1fQ1YQ1gQ12fDO2S1}O2Q1fQ1}Q1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fCO2S1~O2Q1fQ1~Q1XO2O2O2pB112<pB112>f0Q1CQ10Q11O1Q13Q1EQ1;Q1Af:O2Q1oO3Q13Q18Q14Q1DQ18Q1;Q1@f1O2Q15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1NfBO1Q1YO2Q1MQ1Nf8O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfEO1Q1YO2S20f1O3S21Q1WO2Q1PQ1_Q12Q20f1O3S22Q1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q21Q22O4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000n2001120000121126127Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fFfEO4fDO4O2O3Q1;Q1@f2O2Q1EQ14Q1DQ13Q18Q14Q1DQ18f0Q15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ20Q1MQ1Nf;O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfHO1Q1YO2S23f1O3S24Q1WO2Q1PQ1_Q12Q23f1O3S25Q1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q24Q25O4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000n2001120000121126127Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fIfHO4fGO4O2S26O3Q1eQ1eQ1fQ1YQ1gQ12fJO2S27O2Q1fQ27Q1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fIO2S28O2Q1fQ28Q1XO2O2O2S29pB112<f0Q1DQ15Q1CQ10Q11O1Q13Q18Q15Q1CQ10Q11O1Q18f0Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1NfFO1Q1YO2Q1MQ1Nf<O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfIO1Q1YO2S2:f1O3S2;Q1WO2Q1PQ1_Q12Q2:f1O3S2<Q1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2;Q2<O4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000n2001120000121126127Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fKfJO4fIO4O2O3Q1eQ1eQ1fQ1YQ1gQ12fLO2S2=O2Q1fQ2=Q1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fKO2S2>O2Q1fQ2>Q1XO2O2O2pB112<f0Q1CQ10Q11O1Q13Q18Q14Q1KQ18Q1OQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1NfGO1Q1YO2Q1MQ1Nf=O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfJO1Q1YO2S2?f1O3S2@Q1WO2Q1PQ1_Q12Q2?f1O3S2AQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2@Q2AO4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fNfMO4fLO4O2O3Q1LQ1MQ1Nf2O1Q1@O2f1O2Q14Q1KO1S2BQ14Q1KQ13Q18Q14Q1KQ18f0Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ2?Q1MQ1Nf@O1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfMO1Q1YO2S2Cf1O3S2DQ1WO2Q1PQ1_Q12Q2Cf1O3S2EQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2DQ2EO4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fQfPO4fOO4O2S2FO3Q1eQ1eQ1fQ1YQ1gQ12fRO2S2GO2Q1fQ2GQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fQO2S2HO2Q1fQ2HQ1XO2O2O2S2IpB112<f0Q1KQ15Q10Q12O1Q10Q11O1Q13Q18Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1NfKO1Q1YO2Q1MQ1NfAO1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfNO1Q1YO2S2Jf1O3S2KQ1WO2Q1PQ1_Q12Q2Jf1O3S2LQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2KQ2LO4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100n2001120000121124125Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fSfRO4fQO4O2O3Q1eQ1eQ1fQ1YQ1gQ12fTO2S2MO2Q1fQ2MQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fSO2S2NO2Q1fQ2NQ1XO2O2O2pB112<f0Q10Q12O1Q10Q11O1Q13Q18Q11Q18Q1SQ14Q1KQ18Q1Tf1Q1MQ1MQ1NfLO1Q1YO2Q1MQ1NfBO1Q1<Q1=O1O2O2f0O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfOO1Q1YO2S2Of1O3S2PQ1WO2Q1PQ1_Q12Q2Of1O3S2QQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2PQ2QO4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fVfUO4fTO4O2O3Q1Pf2Q1RO2Q11Q11Q13Q18Q11Q18f0Q14Q1KQ18Q1Tf4Q1MQ2OQ1MQ1NfEO1Q1<Q1=O1O2O2f3O3S2RQ15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfRO1Q1YO2S2Sf1O3S2TQ1WO2Q1PQ1_Q12Q2Sf1O3S2UQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2TQ2UO4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q1bn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fYfXO4fWO4O2S2VO3Q1eQ1eQ1fQ1YQ1gQ12fZO2S2WO2Q1fQ2WQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fYO2S2XO2Q1fQ2XQ1XO2O2O2S2YpB112<f0Q13Q18Q14Q1KQ18Q1Tf3Q1MQ2JQ1MQ1NfDO1Q1<Q1=O1O2O2f2O3Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfQO1Q1YO2S2Zf1O3S2[Q1WO2Q1PQ1_Q12Q2Zf1O3S2\Q1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2[Q2\O4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fXfWO4fVO4O2S2]O3Q2RQ2BQ1FQ2Bf0O2Q13Q2BQ1Tf5Q1MQ1MQ1NfPO1Q1YO2Q1MQ1NfFO1Q1<Q1=O1O2O2f4O3f0O3Q14Q1KQ13Q2BQ1Tf7Q1MQ2SQ1MQ1NfHO1Q1<Q1=O1O2O2f6O3f0O3Q13Q18Q14Q1KQ18f1Q15Q10Q12O1Q10Q11O1Q18f0Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfVO1Q1YO2S2^f1O3S2_Q1WO2Q1PQ1_Q12Q2^f1O3S2`Q1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2_Q2`O4f0O4O2Q1bn0100000020100n2001120000121121122Q1bn10112300021112000Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f]f\O4f[O4O2S2aO3Q1eQ1eQ1fQ1YQ1gQ12f^O2S2bO2Q1fQ2bQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12f]O2S2cO2Q1fQ2cQ1XO2O2O2S2dpB112<i2?2E5pB112?f1Q1KQ15Q10Q12O1Q10Q11O1Q13Q2BQ1Tf9Q1MQ1MQ1NfTO1Q1YO2Q1MQ1NfJO1Q1<Q1=O1O2O2f8O3Q19Q1Kf0O2O3Q13Q18Q15Q10Q12O1Q10Q11O1Q18f1Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfWO1Q1YO2S2ef1O3S2fQ1WO2Q1PQ1_Q12Q2ef1O3S2gQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2fQ2gO4f0O4O2Q1bn0100000020100n2001120000121121122Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f_f^O4f]O4O2O3Q1eQ1eQ1fQ1YQ1gQ12f`O2S2hO2Q1fQ2hQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12f_O2S2iO2Q1fQ2iQ1XO2O2O2pB112<pB112?f0Q10Q12O1Q10Q11O1Q13Q2BQ1Tf<Q1MQ2eQ1MQ1NfMO1Q1<Q1=O1O2O2f;O3Q19Q1KQ1:Q10Q12O1Q10Q11O1f1f0O4O2O3Q13Q18Q11Q18Q1[Q1PQ1\Q12Q1MQ1NfXO1Q1YO2S2jf2O3S2kQ1WO2Q1PQ1_Q12Q2jf2O3S2lQ1WO2O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q2kQ2lO4f1O4O2Q1bn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fbfaO4f`O4O2O3Q1[Q1PQ1\Q12Q1MQ1NfYO1Q1YO2S2mf3O3Q1WO2Q1PQ1_Q12Q2mf3O3Q1WO2O2Q11Q11Q13Q18Q11Q18f0Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1\Q12Q1MQ1Nf[O1Q1YO2S2nf5O3Q1_Q12Q2nf5O3O4f4O4O2S2oQ1bn0100000020100Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fefdO4fcO4O2S2pO3Q1eQ1eQ1fQ1YQ1gQ12ffO2S2qO2Q1fQ2qQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12feO2S2rO2Q1fQ2rQ1XO2O2O2S2spB112<f0Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1\Q12Q1MQ1NfZO1Q1YO2S2tf4O3Q1_Q12Q2tf4O3O4f3O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fdfcO4fbO4O2S2uO3Q13Q18Q2oQ13Q18f1Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fgffO4feO4O2S2vO3Q1eQ1eQ1fQ1YQ1gQ12fhO2S2wO2Q1fQ2wQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fgO2S2xO2Q1fQ2xQ1XO2O2O2pB1000f0Q13Q18Q2oQ2pO3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1\Q12Q1MQ1Nf\O1Q1YO2S2yf6O3Q1_Q12Q2yf6O3O4f5O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fffeO4fdO4O2S2zO3g00ARS2{Q18Q10Q11O1Q18Q14Q17Q10Q11O1f0Q15Q16Q10Q11O1Q10Q11O1f0f0i2@1ln200112000012012012@f7i2A1on10112A00021012000i2B1epB012BQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1\Q12Q1MQ1Nf]O1Q1YO2S2|f7O3Q1_Q12Q2|f7O3O4f6O4O2Q2vf0O6Q13Q10Q11O1f6feO3Q2{Q18Q10Q12O1Q18Q14Q17Q10Q12O1f0Q15Q16Q10Q11O1Q10Q12O1f0Q15Q10Q12O1Q10Q12O1Q10Q12O1f1f0n200112000012012@12@n200112000012012012@Q12Q10Q12O1Q10Q12O1pB112@i2C1npB112CS2}Q12Q10Q12O1Q12Q10Q12O1f1f0Q10Q12Q10Q12O1f1g00AoS2~Q12O1f5f2f0O2S30i2D1an10112@0002002012D12@n0112C0002001012CpB012@pB012Ci2E5skipnp?100012EQ12Q12Q12i2F1mpB112FpB112CQ12Q12Q12Q12f1f0Q1<f3f0f1O2O1n0112C00020010120pB012FpB012Ci2G3addp?100012GS31Q1CQ12f_Q1=g00BOS32f0O1Q1=i2H1zn0112H0003001012010120Q1YO2f9O2n10112A00021012001pB012BQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1\Q12Q1MQ1Nf^O1Q1YO2S33f8O3Q1_Q12Q33f8O3S34O4f7O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fhfgO4ffO4O2f1O6Q13Q10Q12O1Q34fgO3Q2{Q18Q10Q12O1Q18Q14Q17Q10Q12O1f0Q15Q16Q10Q11O1Q10Q12O1f0Q15Q10Q12O1Q10Q12O1Q10Q12O1f1f1n200112000012012@12@n200112000012012012@Q2}Q12Q10Q12O1Q12Q10Q12O1f1Q2~Q12O1Q10Q12Q10Q12O1f1Q2~Q12O1g00C3S35Q12f1Q30O3n10112@0002002012D12@n0112C0002001012CpB012@pB012Ci2I6firstnp?100012IQ31Q1CQ12f`Q1=Q32f0O1Q1=n0112H0003001012010120Q1YO2f:O2n10112A00021012001pB012BQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1\Q12Q1MQ1Nf_O1Q1YO2S36f9O3S37Q1_Q12Q36f9O3O4f8O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fifhO4fgO4O2f2O6Q13Q10Q12O1Q37fiO3Q13Q10Q12O1Q1\Q12Q1MQ1Nf`O1Q1YO2f:O3fjO3f0Q13Q10Q12O1Q1\Q12Q1MQ1NfaO1Q1YO2f;O3fkO3g00CSS38Q10Q12O1Q1\Q12Q1MQ1NfbO1Q1YO2S39f<O3Q10Q12O1Q13Q10Q12O1Q1_Q12Q1MQ1NfcO1Q1YO2f=O3flO3S3:Q13Q10Q11O1f=flO3S3;Q1eQ1eQ1fQ1YQ1gQ12f2O2S3<O2Q1fQ3<Q1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12fnO2S3=O2Q1fQ3=Q1XO2O2O2pB1000pB1000pB012@Q13Q10Q12O1Q1_Q12Q39f<O3fkO3f0Q3:Q38Q10Q12O1Q1_Q12Q1MQ1NfdO1Q1YO2f>O3Q10Q12O1Q13Q10Q11O1f>fmO3S3>Q1eQ1eQ1fQ1YQ1gQ12Q1\Q12Q1MQ1NffO1Q1YO2S3?f@O3S3@O2S3AO2Q1fQ3AQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12f1O2S3BO2Q1fQ3BQ1XO2O2O2pB1000pB012@Q3;f0Q3>g00CoS3CQ10Q11O1fnQ10Q11O1Q1eQ1eQ1fQ1YQ1gQ12Q1\Q12Q1MQ1NfgO1Q1YO2S3DfAO3S3EO2S3FO2Q1fQ3FQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12Q1_Q12Q3DfAO3S3GO2S3HO2Q1fQ3HQ1XO2O2O2pB012@Q38Q10Q12O1Q3@Q10Q12O1Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q3EQ3GO4S3If@O4O2S3JQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f0fpO4foO4O2O3Q1eQ1eQ1fQ1YQ1gQ12Q1\Q12Q1MQ1NfhO1Q1YO2S3KfBO3S3LO2S3MO2Q1fQ3MQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12Q1_Q12Q3KfBO3S3NO2S3OO2Q1fQ3OQ1XO2O2O2pB112<i2J3litpB012JQ13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q3@Q1_Q12Q3?f@O3O4f?O4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q3@foO4fnO4O2O3Q38Q10Q12O1Q3GQ10Q12O1Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q3LQ3NO4fAO4O2Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q3Lf0O4fpO4O2O3Q1eQ1eQ1fQ1YQ1gQ12Q1\Q12Q1MQ1NfiO1Q1YO2S3PfCO3S3QO2S3RO2Q1fQ3RQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12Q1_Q12Q3PfCO3S3SO2S3TO2Q1fQ3TQ1XO2O2O2pB112<i2K3dstpB012KQ13Q18Q3JQ19Q17Q1:Q16Q10Q11O1Q3IfoO4O2O3Q3CQ10Q11O1fpQ10Q11O1Q13Q2BQ1TfNQ1MQ3PQ1MQ1Nf_O1Q1<Q1=O1O2O2fMO3Q19Q1KQ1:Q10Q12O1Q10Q11O1fCf0O4O2O3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q1\Q12Q1MQ1NfjO1Q1YO2S3UfDO3Q1_Q12Q3UfDO3O4S3Vf1O4O2Q19Q17Q1:Q16Q10Q11O1Q3VfrO4O2O3Q1eQ1eQ1fQ1YQ1gQ12Q1\Q12Q1MQ1NfkO1Q1YO2S3WfEO3O2S3XO2Q1fQ3XQ1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12Q1_Q12Q3WfEO3O2S3YO2Q1fQ3YQ1XO2O2O2pB112<pB112?pB0122Q13Q2BQ1TfMQ1MQ3KQ1MQ1Nf^O1Q1<Q1=O1O2O2fLO3Q19Q1KQ1:Q10Q12O1Q10Q11O1fBfpO4O2O3Q13Q18Q19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1Q3QQ3SO4fqO4O2S3ZQ3ZO3g00d9S3[Q1AfufjfifhO5Q1eg00J6S3\g00MES3]fjO2g00e\S3^fjg00f8g00fUS3_g00WQS3`g00X[S3aO1O1g00JRS3bQ1AO1O2S3cO2O2Q3[Q1Afjfaf`f_O5Q1eQ3\Q3]faO2Q3^faQ3cO2O2g00g3fQQ1MQ1MQ1NflO1Q1YO2Q1MQ1NfbO1Q1<Q1=O1O2O2S3dfPfFftf3O6Q13Q12Q1gQ12fFO2Q3dO3Q3CQ12g00haS3eQ1MQ1NfmO1Q1YO2S3fQ1gQ12fGO2S3gO2Q12Q1eQ1eQ1fQ1Yf0O2Q1ff0Q1iO2O2Q1eQ1fQ1<Q1=O1Q1gQ12Q1_Q12Q1MQ1NfnO1Q1YO2S3hfHO3O2S3iO2Q1fQ3iQ1XO2O2O2pB012CQ3CQ12g00i8S3jQ3gQ3fO2Q12Q1eQ1eQ1fQ1YQ3eQ3hQ1gQ12fHO2S3kO2S3lO2Q1fQ3lQ1iO2O2Q1eQ1fQ1<Q1=O1f0O2Q1ff0Q1XO2O2O2pB012CQ3CQ12Q1MQ3fQ1MQ1NfcO1Q1<Q1=O1O2S3mO2S3nQ12Q1eQ1eQ1fQ1YQ3eQ3hf0O2S3oO2Q1fQ3oQ1iO2O2Q1eQ1fQ1<Q1=O1Q3jf0Q3hO2S3pO2Q1fQ3pQ1XO2O2O2pB012Cg00IKQ1eQ1eQ1fQ1YQ3eQ3fQ3nO2S3qO2S3rQ1fQ3qQ1iO2S3sO2S3tQ1eQ1fQ1<Q1=O1Q3jQ3nQ3fO2S3uO2S3vQ1fQ3uQ1XO2S3wO2S3xO2Q1eQ1eQ3\Q3_g00X6S3yQ3`Q3`Q3`Q3`Q3`Q3`Q3`Q3aO1O1S3zO1O1O1S3{O1O1O1O1S3|g00iOS3}g00ilS3~g00jIS40Q3]fmO2S41Q3|O2S42Q3~Q42Q3~Q40Q3]fcO2S43Q3_Q3aO1O2S44O2S45O2S46O2S47Q3\Q46Q3_Q3`Q3`Q3`Q3`Q3`Q3yQ3zO1O1O1O1O1O1O1S48O2S49O2S4:Q1eQ3\Q3_Q3aO1Q40Q3]g00jfS4;Q45Q42O2O2S4<O2S4=Q3\Q4<Q3_Q3{O1S4>O2S4?O2S4@O2g00kCS4AQ3tQ3xQ4:Q4@Q4AQ3rQ3sQ47Q49g00K2S4BQ12Q1CQ1fQ3bQ3\g00KWS4CQ1YQ3|Q1FQ1CQ3|O2S4DQ3qQ46g00klS4EQ12Q12Q12Q1CQ1CQ1Cg00lRQ3bQ3bQ3bQ3}g00m2Q3fQ42Q4EQ12Q12Q12Q1CQ1CQ1Cg00mUS4FQ3bQ3bQ3bQ3~g00n5S4GQ1NfmO1Q41g00nXS4HQ1CQ12Q1CQ1CQ1NQ1Cf0pB0123Q3bQ1CQ40Q3]f0O2pB0123S4Ig00o=S4JfmfmQ1FQ1CfmO2O<S4KQ1YQ3|Q4DOBS4LQ3nQ45Q4EQ12Q12Q12Q1CQ1CQ1CQ4FQ3bQ3bQ3bQ3~Q4GQ3fQ42Q4LQ3mQ44Q4EQ12Q12Q12Q1CQ1CQ1CQ4FQ3bQ3bQ3bQ3~Q4GQ1NfcO1Q43Q4HQ1CQ12Q1CQ1CQ1NQ1Cf0pB0123Q3bQ4IQ4JfcfcQ1FQ1CfcO2O<S4MQ1<Q1=O1Q3_Q3aO1Q1FQ1CQ3_Q3aO1O2S4NOBOBS4OOBS4PO<Q4BQ12Q1CQ1fQ3bQ3\Q4CQ3qQ46Q4PQ1iQ48Q1FQ1CQ48O2O<O6Q4AQ3vQ3wQ4=Q4?Q4BQ12Q1CQ1fQ3bQ3\Q4CQ1<Q1=O1Q3_Q3aO1Q4NQ3uQ4<Q4EQ12Q12Q12Q1CQ1CQ1Cg00ojQ3bQ3bQ3bQ1CQ1CQ40Q3]Q4;f1f0O2O2pB012FpB012Cg010JQ3nQ45Q4OQ3fQ42Q4LOBS4QO<Q4BQ12Q1CQ1fQ3bQ3\Q4CQ3uQ4<Q4QQ1XQ4>Q1FQ1CQ4>O2O<O6O6g00L9Q13Q12Q3gQ3nO3Q13Q1CQ3bQ3gO1S4RQ45O3S4SQ4BQ12Q1CQ13Q12O1Q3bQ13Q1CO1Q12Q12g0111Q13Q1CQ3bf1O1Q3bf0O1O3Q13Q12f1f0O3g011Nf1f0O2O3i2L1ypB012LpB0123Q3gQ4RQ1FQ1CQ4RO2Q3nQ3~Q3~Q4IfmO1S4TQ3|O2S4UQ3~Q4IfcO1S4VQ3_Q3aO1O2S4WO2Q4EQ12Q12Q12Q1CQ1CQ1CQ4FQ3bQ3bQ3bQ3~Q4GQ3fQ4UQ4EQ12Q12Q12Q1CQ1CQ1CQ4FQ3bQ3bQ3bQ3~Q4GQ1NfmO1Q4TQ4KQ1YQ3|Q4DOBQ3mQ4WQ4EQ12Q12Q12Q1CQ1CQ1CQ4FQ3bQ3bQ3bQ3~Q4GQ1NfcO1Q4VQ4MQ1<Q1=O1Q3_Q3aO1Q4NOBOBO<f0O4Q4Sg00L`Q3kO1Q3\Q3]Q3bQ3kO1O2g0121S4XQ3]foO2g012SS4YQ1eQ3^Q3]foO2Q13Q1CQ40Q3]foO2S4ZfoO3O2Q1eQ3\foQ3]O2Q13Q1CQ4ZQ3]O3O2O2Q40Q3]fpO2Q1CQ4XQ3]fgO2Q4YQ1eQ3^Q3]fgO2Q13Q1CQ40Q3]fgO2S4[fgO3O2Q1eQ3\fgQ3]O2Q13Q1CQ4[Q3]O3O2O2Q40Q3]fhO2Q1CQ4XQ3]Q4;Q3~Q3~f2Q3|O2S4\Q3~f0Q3_Q3aO1O2O2Q4\O2S4]O2Q4YQ1eQ3^Q3]Q4]O2Q13Q1CQ40Q3]Q4]O2S4^Q4]O3O2Q1eQ3\Q4]Q3]O2Q13Q1CQ4^Q3]O3O2O2Q40Q3]Q4;Q3~Q3~f3Q3|O2S4_Q3~f1Q3_Q3aO1O2O2Q4_O2O2Q1Cg012mQ3~f4Q3|O2S4`Q3~Q4`Q3~f2Q3_Q3aO1O2O2S4aO2Q4YQ1eQ3^Q4`Q4aO2Q13Q1CQ3}Q4`Q4aO2S4bQ4`O3O2Q1eQ3\Q4aQ4`O2Q13Q1CQ4bQ4aO3O2O2Q3}Q3~f5Q3|O2S4cQ3~Q4cQ3~f3Q3_Q3aO1O2O2O2Q1Cp-0p-0p-0p-0Q1CQ1CQ1CQ1CQ1CQ1CQ35g00McS4dg00NOS4eg00O;S4fQ1Cg00OdS4gQ1CQ1RO2S4hQ4fQ1CQ4gQ1CQ1@O2S4iQ4fQ1CQ4gQ1CQ1?O2S4jQ4gQ1CQ1=O2S4kO3S4lO3O3g00PMS4mO2Q35Q4dQ4eQ4fQ1Cg013OS4nQ1Cg0148Q1Cg014YQ3aO1O2S4oQ4hO3S4pQ4fQ1CQ4nQ1CQ4oQ4iO3S4qQ4fQ1CQ4nQ1CQ4oQ4jO3Q4kO3S4rO3O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4gQ1CQ1QO2S4sQ4qO3Q4mO2Q35Q4dQ4eQ4fQ1CQ4hQ4nQ1CQ4oQ4gQ1CQ1AO2S4tO3S4uO3Q4mO2S4vQ35Q4dQ4vQ35Q4dQ4vQ35Q4dQ4eQ4fQ1CQ4gQ1CQ1UO2S4wQ4fQ1CQ4sQ4uO3O3Q4mO2S4xQ35Q4dQ4xQ35Q4dQ4xQ35Q4dQ4eQ4fQ1CQ4hQ4fQ1CQ4tQ4qO3O3Q4mO2S4yQ35Q4dQ4yQ35Q4dQ4yQ35Q4dQ4eQ4fQ1CQ4hQ4lO3Q4mO2Q35Q4dQ4eQ4fQ1CQ4pQ4rO3Q4mO2Q35Q4dQ4eQ4fQ1CQ4uQ4fQ1CQ4qQ4kO3S4zO3Q4mO2Q35Q4dQ4eQ4fQ1CQ4tQ4fQ1CQ4iQ4kO3O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4sQ4fQ1CQ4tQ4kO3O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4nQ1CQ4oQ4sO3S4{Q4fQ1CQ4uQ4kO3S4|O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4nQ1CQ4oQ4wO3S4}Q4fQ1CQ4iQ4rO3S4~O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4wQ4fQ1CQ4jQ4fQ1CQ4gQ1CQ1<Q1=O1O2Q4kO3O3S50O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4gQ1CQ1VO2S51Q50O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4nQ1CQ4oQ51O3Q4~O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4pQ4fQ1CQ4sQ4|O3O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4hQ4fQ1CQ4tQ4fQ1CQ4gQ1CQ1>O2Q4kO3S52O3O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4sQ4fQ1CQ4iQ52O3O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4{Q4fQ1CQ4tQ4zO3O3Q4mO2Q35Q4dQ4eQ4fQ1CQ4}Q4rO3Q4mO2Q35Q4dQ4eQ4fQ1CQ4wQ4lO3Q4mO2Q2~Q4dO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q10Q4dO1g00Q9S53Q1CQ53Q1Cg00QWS54Q1Cf4O2f2Q54Q1Cf5O2O4f1Q53Q1Cg00R5Q1CO1f3Q54Q1Cf6O2O4O4g00RSQ1CO1g00S1S55g00SUS56Q1CO1g00T@S57g00T_S58Q58g00U?S59g0157S5:Q56Q1CO1Q57Q58Q58Q59g015[S5;Q56Q1CO1Q57Q58Q58Q59g00U_S5<Q56Q1CO1Q57Q58Q58Q59g00VCS5=Q1Cg016?S5>Q1Cg00VnS5?Q1CQ3`Q3yQ3aO1O1O2S5@g016bS5AQ1CQ3|O2S5BO3S5Cg017ES5DQ5>Q1CQ5CQ5>Q1CQ5?Q1CQ3yQ3yQ3aO1O1O2S5EQ5AQ1CQ3_Q3aO1O2S5FO3O3S5GO4g00YgS5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5?Q1CQ3aO2S5Ig017lS5JQ5CO4Q5HO7O7Q5;Q56Q1CO1Q57Q58Q58Q59Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5Gg00Y@S5KQ5CO4Q5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5IQ5JQ5GO4Q5HO7O7O7Q1aQ58O1Q55Q56Q1CO1Q57Q58Q58Q59Q5:Q56Q1CO1Q57Q58Q58Q59Q5;Q56Q1CO1Q57Q58Q58Q59Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5AQ1CQ3]O2S5LQ5Dg018SQ1CQ5GQ5CO3S5MO4Q5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5?Q1CQ3`Q3aO1O2S5NQ5JQ5MO4Q5HO7O7Q5;Q56Q1CO1Q57Q58Q58Q59Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5MQ5KQ5LO4Q5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5NQ5JQ5LO4Q5HO7O7O7Q1aQ58O1Q55Q56Q1CO1Q57Q58Q58Q59Q5:Q56Q1CO1Q57Q58Q58Q59Q5;Q56Q1CO1Q57Q58Q58Q59Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5LQ5DQ5?Q1CQ3zO2S5OO4Q5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5EQ5JQ5OO4Q5HO7O7Q5;Q56Q1CO1Q57Q58Q58Q59g0196S5PQ56Q1CO1Q57Q58Q58Q59f8O6Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5EQ5JQ5LO4Q5HO7O7O7Q1aQ58O1Q55Q56Q1CO1Q57Q58Q58Q59Q5:Q56Q1CO1Q57Q58Q58Q59Q5;Q56Q1CO1Q57Q58Q58Q59Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5LQ5DQ5?Q1CQ3yQ3aO1O2S5QO4Q5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5@Q5JQ5QO4Q5HO7O7Q5;Q56Q1CO1Q57Q58Q58Q59Q5PQ56Q1CO1Q57Q58Q58Q59f9O6Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5@Q5JQ5LO4Q5HO7O7O7Q1aQ58O1Q55Q56Q1CO1Q57Q58Q58Q59Q5;Q56Q1CO1Q57Q58Q58Q59Q5PQ56Q1CO1Q57Q58Q58Q59f:O6Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5OQ5DQ5AQ1CQ4>O2S5RO4Q5HO7O7Q1aQ58O1Q55Q56Q1CO1Q57Q58Q58Q59Q5;Q56Q1CO1Q57Q58Q58Q59Q5PQ56Q1CO1Q57Q58Q58Q59f;O6Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5QQ5DQ5RO4Q5HO7O7Q1aQ58O1Q5;Q56Q1CO1Q57Q58Q58Q59Q5;Q56Q1CO1Q57Q58Q58Q59Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5BQ5KQ5IO4Q5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5IQ5KQ5AQ1CQ48O2O4Q5HO7O7Q5;Q56Q1CO1Q57Q58Q58Q59Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5FQ5KQ5NO4Q5HO7Q5<Q56Q1CO1Q57Q58Q58Q59Q5=Q1CQ5NQ5KQ5RO4Q5HO7O7O7O8O8O8O8O8O8g00ZGQ56Q1CO1Q59O2g00Zif0f2Q1FQ11g00[[S5SO2Q13Q11g00\;f0f2O2Q5SO3dg00\gQ1CQ3]f1O3O4i2M4__ffpB212Mi2N8__varmappB212Ni2O5__witpB212Oi2P4__x1pB012Pi2Q4__x2pB012Qi2R4__x3pB012Ri2S4__x4pB012Si2T4__x5pB012Ti2U4__x6pB012Ui2V4__p1pB012Vi2W4__p2pB012Wi2X4__p3pB012Xi2Y4__p4pB012Yp-0p-0p-0p-0Q1CQ1CQ1CQ1CQ1CQ1CQ4YQ1eQ3^Q4`Q3~Q4`Q3~f5Q3_Q3aO1O2O2S5TO2Q13Q1Cf0Q4`O3O2Q1eQ3\Q5TQ4`O2Q13Q1Cf0Q5TO3O2O2Q4YQ1eQ3^Q3]Q4;Q3~Q4cQ3~f6Q3_Q3aO1O2O2Q4cO2S5UO2Q13Q1Cf2Q5UO3O2Q1eQ3\Q5UQ3]O2Q13Q1Cf2Q3]O3O2O2Q4YQ1eQ3^Q3]f5O2Q13Q1Cf7f5O3O2S5VQ1ef8Q13Q1Cf7Q3]O3S5WO2O2Q4YQ5VQ1ef:Q5WO2O2Q1ef<Q3^f7Q4>O2S5XO2Q1ef>Q5XO2Q1eQ1eQ3\Q3|f6O2Q3\f6Q48O2O2Q1eQ3\Q3_Q3aO1f7O2Q3\f7Q4>O2O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB112PpB112QpB112RpB112SpB112TpB112UpB112VpB112WpB112XpB112Yf0Q3\Q3]fxO2Q3\Q3]fnO2Q3\fxQ3]O2Q3\fnQ3]O2f5f7fnfxf3f1f2f4f6f8f<f=O@i2Z7__arithpB212Zi2[2z9pB212[i2\2H9pB212\i2]2z8pB212]i2^2H8pB212^i2_2z7pB212_i2`2H7pB212`i2a2z6pB212ai2b2H6pB212bi2c4cstrpB212ci2d2E0pB212dO4Q3gf0O6Q1gQ12Q1_Q12Q3ffGO3O2g019ZQ12Q3ffGO3O6Q1gQ12Q1\Q12Q3ffGO3O2g01:;Q12Q3ffGO3O6pB212?i2e3Hb2pB212ei2f3Hb1pB212fpB012<pB012?fAf3f@f0O8pB012<fpf4f0O7pB012<fpf5f;O7f?f0O6i2g2H4pB212gi2h2H3pB012hfmf0O6pB212hi2i2H2pB012iflf0O6pB212ii2j2H1pB012jf0O1pB212jf0O1pB212jf0O1pB212ji2k2H0pB012kf0O1pB012kn201212A000010101Q18Q13Q18f0Q2zO3Q1eQ1eQ1fQ1YQ2xO2Q1fQ2xQ1iO2O2Q1eQ1fQ1<Q1=O1Q2qO2Q1fQ2qQ1XO2O2O2pB1000pB012AQ2pO1f0Q1FQ18Q2zO2O1pB212kpB012<Q13Q18Q1bQ2uO3Q38Q18Q1bQ18Q14Q17p-0f0g00]FS5Yg00]cn10112A00021000000pB012BS5Zg00^?S5[Q2pf0O6Q5Yg00^[S5\Q2sf0O2pB212kpB012<i2l1bn0112l01020101f1O1pB212lpB012<pB012?pB0122pB0121f1f0O2n200112001012112@12@pB0120f0O1Q13Q2BQ1Tf6Q1MQ2ZQ1MQ1NfGO1Q1<Q1=O1O2O2f5O3Q1aQ1KO1O3Q13Q18Q1bQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f\f[O4fZO4O2O3Q38Q18Q1bQ5ZQ5[Q2af0O6Q5YQ5\Q2df0O2pB212kpB012<pB012?n10112A01021112001f0f2O2pB212?pB212ApB012<Q13Q18Q1bQ2]O3Q38Q18Q1bQ5ZQ5[Q2Vf0O6Q5YQ5\Q2Yf0O2pB212kpB012<n0112l01020101f1O1pB212lpB012<pB0125pB0124f1f0O2n200112001012112@12@pB0120f0O1Q13Q18Q1bQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fPfOO4fNO4O2O3Q38Q18Q1bQ5ZQ5[Q2Ff0O6Q5YQ5\Q2If0O2pB212kpB012<n10112A01021112001f1O1pB212ApB012<pB0127pB0126f1f0O2n200112001012112H12@pB0120f0O1Q13Q18Q1bQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1fHfGO4fFO4O2O3Q38Q18Q1bQ5ZQ5[Q26f0O6Q5YQ5\Q29f0O2pB212kpB012<n10112A01021112001f1O1pB212ApB012<pB012>pB0129pB0128f1f0O2n200112001012112H12@pB0120f0O1Q13Q1EQ1BQ1aQ1DO1S5]O3Q13Q18Q1bQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f@f?O4f>O4O2O3Q38Q18Q1bQ5ZQ5[Q1vf0O6Q5YQ5\Q1yf0O2pB212kpB012<pB012>n10112A01021112001f0f2O2pB212>pB212ApB012<pB012=pB012;pB012:f1f0O2n200112001012112H12@pB0120f0O1Q13Q1EQ1;Q1Af6O2Q5]O3Q13Q18Q1bQ19Q17Q1:Q16Q10Q11O1Q1:Q10Q12O1Q10Q12O1f6f5O4f4O4O2O3Q38Q18Q1bQ5ZQ5[Q1df0O6Q5YQ5\Q1kf0O2pB212kpB012<pB012=n10112A01021112001f0f2O2pB212=pB212ApB012<i2m3rempB012mpB012KpB012Ji2n4bitspB012no").
Qed.

(** ** 8. Blocks and streams

    [dec_blk] decodes ONE block against the output produced so far and
    returns BFINAL, the EXTENDED output, and the rest of the stream.  The
    accumulator is threaded because DEFLATE's LZ77 window crosses block
    boundaries: a match in block [n] may reach back into block [n-1].
    [dec_blk_extends] states that the accumulator is only ever extended.

    [dec_stream_from] is the ONE stream recursion.  The blueprint defines a
    remainder-returning and a remainder-discarding version and then proves
    they agree; here the second is [option_map fst] of the first, so there
    is nothing to prove.

    FORWARD-ONLY.  BTYPE = 11 is [None] (the RFC reserves it), as are all
    the failures inherited from the three block decoders. *)
Definition dec_blk (bits : list bool) (acc : list Z)
  : option (bool * list Z * list bool) :=
  match read_bits 1%nat bits with
  | None => None
  | Some (bfinal, r1) =>
      match read_bits 2%nat r1 with
      | None => None
      | Some (btype, r2) =>
          let fin := Z.eqb bfinal 1 in
          if Z.eqb btype 0 then
            match decode_stored r2 with
            | None => None
            | Some (payload, r3) => Some (fin, acc ++ payload, r3)
            end
          else if Z.eqb btype 1 then
            match decode_symbols fixed_lit_lengths fixed_dist_lengths r2 with
            | None => None
            | Some (syms, r3) =>
                match resolve_lz syms acc with
                | None => None
                | Some out => Some (fin, out, r3)
                end
            end
          else if Z.eqb btype 2 then
            match decode_dynamic_tables r2 with
            | None => None
            | Some (lit, dst, r3) =>
                match decode_symbols lit dst r3 with
                | None => None
                | Some (syms, r4) =>
                    match resolve_lz syms acc with
                    | None => None
                    | Some out => Some (fin, out, r4)
                    end
                end
            end
          else None
      end
  end.

(** A block always consumes at least its own three header bits, so the
    stream recursion below terminates.  All three BTYPEs, one lemma. *)
Lemma dec_blk_shorter : forall bits acc fin out rem,
  dec_blk bits acc = Some (fin, out, rem) ->
  (length rem < length bits)%nat.
Proof.
  intros bits acc fin out rem H. unfold dec_blk in H.
  destruct (read_bits 1%nat bits) as [[bfinal r1]|] eqn:E1; [|discriminate].
  pose proof (read_bits_pos_shorter 1%nat bits bfinal r1 E1 ltac:(lia)) as H1.
  destruct (read_bits 2%nat r1) as [[btype r2]|] eqn:E2; [|discriminate].
  pose proof (read_bits_le _ _ _ _ E2) as H2.
  destruct (Z.eqb btype 0).
  { destruct (decode_stored r2) as [[payload r3]|] eqn:E3; [|discriminate].
    inversion H; subst. pose proof (decode_stored_le _ _ _ E3). lia. }
  destruct (Z.eqb btype 1).
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2)
      as [[syms r3]|] eqn:E3; [|discriminate].
    pose proof (decode_symbols_shorter _ _ _ _ _ E3).
    destruct (resolve_lz syms acc) as [o|]; [|discriminate].
    inversion H; subst. lia. }
  destruct (Z.eqb btype 2).
  { destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|] eqn:E3;
      [|discriminate].
    pose proof (decode_dynamic_tables_le _ _ _ _ E3).
    destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E4;
      [|discriminate].
    pose proof (decode_symbols_shorter _ _ _ _ _ E4).
    destruct (resolve_lz syms acc) as [o|]; [|discriminate].
    inversion H; subst. lia. }
  discriminate.
Qed.

(** The window is append only: a block never rewrites earlier output. *)
Lemma dec_blk_extends : forall bits acc fin out rem,
  dec_blk bits acc = Some (fin, out, rem) -> exists ext, out = acc ++ ext.
Proof.
  intros bits acc fin out rem H. unfold dec_blk in H.
  destruct (read_bits 1%nat bits) as [[bfinal r1]|]; [|discriminate].
  destruct (read_bits 2%nat r1) as [[btype r2]|]; [|discriminate].
  destruct (Z.eqb btype 0).
  { destruct (decode_stored r2) as [[payload r3]|]; [|discriminate].
    inversion H; subst. exists payload. reflexivity. }
  destruct (Z.eqb btype 1).
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2)
      as [[syms r3]|]; [|discriminate].
    destruct (resolve_lz syms acc) as [o|] eqn:Er; [|discriminate].
    inversion H; subst. exact (resolve_lz_extends _ _ _ Er). }
  destruct (Z.eqb btype 2).
  { destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|]; [|discriminate].
    destruct (decode_symbols lit dst r3) as [[syms r4]|]; [|discriminate].
    destruct (resolve_lz syms acc) as [o|] eqn:Er; [|discriminate].
    inversion H; subst. exact (resolve_lz_extends _ _ _ Er). }
  discriminate.
Qed.

Fixpoint dec_stream_fuel (fuel : nat) (bits : list bool) (acc : list Z)
  : option (list Z * list bool) :=
  match fuel with
  | O => None
  | S f =>
      match dec_blk bits acc with
      | None => None
      | Some (fin, acc', rem) =>
          if fin then Some (acc', rem) else dec_stream_fuel f rem acc'
      end
  end.

Definition dec_stream_from (bits : list bool) (acc : list Z)
  : option (list Z * list bool) :=
  dec_stream_fuel (S (length bits)) bits acc.

(** THE remainder-returning stream decoder. *)
Definition dec_stream_rem (bits : list bool) : option (list Z * list bool) :=
  dec_stream_from bits [].

(** ...and the remainder-discarding one, derived rather than defined. *)
Definition dec_stream (bits : list bool) : option (list Z) :=
  option_map fst (dec_stream_rem bits).

Lemma dec_stream_from_shorter : forall bits acc out rem,
  dec_stream_from bits acc = Some (out, rem) ->
  (length rem <= length bits)%nat.
Proof.
  intros bits acc out rem. unfold dec_stream_from.
  generalize (S (length bits)) as f. revert bits acc out rem.
  intros bits acc out rem f. revert bits acc out rem.
  induction f as [|f IH]; intros bits acc out rem H; [discriminate|].
  cbn [dec_stream_fuel] in H.
  destruct (dec_blk bits acc) as [[[fin acc'] r]|] eqn:E; [|discriminate].
  pose proof (dec_blk_shorter _ _ _ _ _ E) as Hs.
  destruct fin.
  - inversion H; subst. lia.
  - apply IH in H. lia.
Qed.

Lemma dec_stream_fuel_indep : forall f1 f2 bits acc,
  (length bits < f1)%nat -> (length bits < f2)%nat ->
  dec_stream_fuel f1 bits acc = dec_stream_fuel f2 bits acc.
Proof.
  induction f1 as [|f1 IH]; intros f2 bits acc H1 H2; [lia|].
  destruct f2 as [|f2]; [lia|].
  cbn [dec_stream_fuel].
  destruct (dec_blk bits acc) as [[[fin acc'] r]|] eqn:E; [|reflexivity].
  pose proof (dec_blk_shorter _ _ _ _ _ E) as Hs.
  destruct fin; [reflexivity|].
  apply IH; lia.
Qed.

(** THE EXPORT.  No guard, no fuel; one recursion. *)
Lemma dec_stream_from_unfold : forall bits acc,
  dec_stream_from bits acc =
    match dec_blk bits acc with
    | None => None
    | Some (fin, acc', rem) =>
        if fin then Some (acc', rem) else dec_stream_from rem acc'
    end.
Proof.
  intros bits acc. unfold dec_stream_from at 1.
  cbn [dec_stream_fuel].
  destruct (dec_blk bits acc) as [[[fin acc'] r]|] eqn:E; [|reflexivity].
  pose proof (dec_blk_shorter _ _ _ _ _ E) as Hs.
  destruct fin; [reflexivity|].
  unfold dec_stream_from.
  rewrite (dec_stream_fuel_indep (length bits) (S (length r)) r acc') by lia.
  reflexivity.
Qed.

Lemma dec_stream_from_extends : forall bits acc out rem,
  dec_stream_from bits acc = Some (out, rem) -> exists ext, out = acc ++ ext.
Proof.
  intros bits acc out rem. unfold dec_stream_from.
  generalize (S (length bits)) as f. revert bits acc out rem.
  intros bits acc out rem f. revert bits acc out rem.
  induction f as [|f IH]; intros bits acc out rem H; [discriminate|].
  cbn [dec_stream_fuel] in H.
  destruct (dec_blk bits acc) as [[[fin acc'] r]|] eqn:E; [|discriminate].
  destruct (dec_blk_extends _ _ _ _ _ E) as [ext1 ->].
  destruct fin.
  - inversion H; subst. exists ext1. reflexivity.
  - apply IH in H as [ext2 ->]. exists (ext1 ++ ext2). now rewrite app_assoc.
Qed.

(** The two stream decoders agree by construction. *)
Lemma dec_stream_rem_dec_stream : forall bits out rem,
  dec_stream_rem bits = Some (out, rem) -> dec_stream bits = Some out.
Proof. intros bits out rem H. unfold dec_stream. now rewrite H. Qed.

(** ** 9. [maxBits] for the code-length tree: an honest non-test

    The [maxBits] argument is load bearing in general — [Huff]'s
    [maxbits_matters_9]/[maxbits_matters_7] show a code that is valid at 9
    and invalid at 7.  But for the CODE-LENGTH tree specifically, the
    lengths come from 3-bit fields ([read_3bit_vals_bound]), and on such a
    vector the 7 and the 15 give literally the same answer: the Kraft sum
    scales by a uniform [2 ^ (m2 - m1)] and the bound scales with it.

    So NO test can pin the 7, and writing one that appears to would be
    exactly the kind of always-passing test [Huff.v]'s [nc] incident warns
    about.  A lemma is stated instead. *)

Lemma kraft_at_scale : forall m1 m2 len,
  (len <= m1)%nat -> (m1 <= m2)%nat ->
  kraft_at m2 0 len = (2 ^ (m2 - m1) * kraft_at m1 0 len)%nat.
Proof.
  intros m1 m2 len Hl Hm. unfold kraft_at. cbn [Nat.leb].
  destruct len as [|k]; cbn [kraft_term]; [lia|].
  rewrite <- Nat.pow_add_r. f_equal. lia.
Qed.

Lemma kraft_sum_scale : forall l m1 m2,
  (forall len, In len l -> (len <= m1)%nat) -> (m1 <= m2)%nat ->
  kraft_sum l m2 = (2 ^ (m2 - m1) * kraft_sum l m1)%nat.
Proof.
  induction l as [|x l IH]; intros m1 m2 Hall Hm.
  - unfold kraft_sum. rewrite !kraft_sum_from_nil. lia.
  - unfold kraft_sum in *. rewrite !kraft_sum_from_cons.
    rewrite (kraft_at_scale m1 m2 x (Hall x (or_introl eq_refl)) Hm).
    rewrite (IH m1 m2 (fun len H => Hall len (or_intror H)) Hm). lia.
Qed.

Theorem valid_lengths_maxbits_irrelevant : forall l m1 m2,
  (forall len, In len l -> (len <= m1)%nat) -> (m1 <= m2)%nat ->
  (ValidLengths l m1 <-> ValidLengths l m2).
Proof.
  intros l m1 m2 Hall Hm.
  pose proof (kraft_sum_scale l m1 m2 Hall Hm) as Hs.
  assert (Hpow : (2 ^ (m2 - m1) * 2 ^ m1 = 2 ^ m2)%nat).
  { rewrite <- Nat.pow_add_r. f_equal. lia. }
  pose proof (two_pow_pos (m2 - m1)) as Hp.
  unfold ValidLengths. split.
  - intros [_ Hk]. split; [intros len Hin; specialize (Hall len Hin); lia|].
    rewrite Hs, <- Hpow. apply Nat.mul_le_mono_l. exact Hk.
  - intros [_ Hk]. split; [exact Hall|].
    rewrite Hs, <- Hpow in Hk. nia.
Qed.

Corollary valid_lengths_b_maxbits_irrelevant : forall l m1 m2,
  (forall len, In len l -> (len <= m1)%nat) -> (m1 <= m2)%nat ->
  valid_lengths_b l m1 = valid_lengths_b l m2.
Proof.
  intros l m1 m2 Hall Hm.
  pose proof (valid_lengths_maxbits_irrelevant l m1 m2 Hall Hm) as Hiff.
  destruct (valid_lengths_reflect l m1) as [H1|H1];
    destruct (valid_lengths_reflect l m2) as [H2|H2]; try reflexivity.
  - exfalso. apply H2. apply Hiff. exact H1.
  - exfalso. apply H1. apply Hiff. exact H2.
Qed.

(** The concrete statement: on any code-length vector this file can
    actually produce, [7] and [15] are interchangeable. *)
Corollary cl_valid_7_15 : forall n bits cl rem,
  read_cl_lengths n bits = Some (cl, rem) ->
  valid_lengths_b cl 7%nat = valid_lengths_b cl 15%nat.
Proof.
  intros n bits cl rem H.
  apply valid_lengths_b_maxbits_irrelevant; [|lia].
  exact (read_cl_lengths_bound n bits cl rem H).
Qed.

(** By contrast the 15 in [decode_lit_len] IS observable, because
    literal/length codes really do reach 9 bits (the fixed tree does).
    [fixed_lit_valid_b_7] in section 11 is the pin, and mutation testing
    confirms [fixed_block_decodes] fails if the 15 is changed to 7.

    Section 11.2 records a second, independently discovered
    unobservability of the same shape: the 32 in [fixed_dist_lengths]. *)

(** ** 10. Validity predicates

    What the capstone quantifies over.

    [DecodesTo] is the loose form: the stream decodes and we do not care
    what is left.  [IsValidStreamFor] is the EXACTNESS variant: the byte
    list is consumed to within one byte, so no whole trailing byte is
    ignored.  Section 11's [stored_spare_byte_not_exact] shows the two
    really differ. *)

Definition DecodesTo (bits : list bool) (out : list Z) : Prop :=
  exists rem, dec_stream_rem bits = Some (out, rem).

Definition IsValidStreamFor (bytes : list Z) (out : list Z) : Prop :=
  exists rem, dec_stream_rem (bytes_bits bytes) = Some (out, rem)
           /\ (length rem < 8)%nat.

Definition IsValidStream (bytes : list Z) : Prop :=
  exists out, IsValidStreamFor bytes out.

Lemma IsValidStreamFor_DecodesTo : forall bytes out,
  IsValidStreamFor bytes out -> DecodesTo (bytes_bits bytes) out.
Proof. intros bytes out [rem [H _]]. exists rem. exact H. Qed.

(** Decoding is deterministic — it is a function, and both predicates say
    so.  Trivial, and stated because the capstone's uniqueness argument
    should cite a lemma rather than re-derive it. *)
Lemma DecodesTo_det : forall bits o1 o2,
  DecodesTo bits o1 -> DecodesTo bits o2 -> o1 = o2.
Proof.
  intros bits o1 o2 [r1 H1] [r2 H2]. rewrite H1 in H2. congruence.
Qed.

Lemma IsValidStreamFor_det : forall bytes o1 o2,
  IsValidStreamFor bytes o1 -> IsValidStreamFor bytes o2 -> o1 = o2.
Proof.
  intros bytes o1 o2 H1 H2.
  apply (DecodesTo_det (bytes_bits bytes));
    apply IsValidStreamFor_DecodesTo; assumption.
Qed.

(** ** 11. Computational pins

    Each test below says what wrong implementation it would catch.  A test
    that only restates a table would catch nothing and is not written. *)

(** *** 11.1 The RFC 1951 §3.2.5 tables, checked STRUCTURALLY

    Each length/distance code's range starts exactly where the previous
    one's ends: [base[i] + 2 ^ extra[i] = base[i+1]].  A typo in ANY base
    or extra entry breaks one of these equations (two, if it is a base in
    the interior), so this catches transposed digits, dropped entries and
    off-by-one extra widths — none of which a restatement of the table
    would catch. *)
Definition table_contiguous (base extra : list nat) (n : nat) : bool :=
  forallb (fun i => Nat.eqb (nth i base 0 + 2 ^ nth i extra 0)%nat
                            (nth (S i) base 0%nat))
          (seq 0 n).

Example length_table_contiguous :
  table_contiguous length_base length_extra 27 = true.
Proof. vm_compute. reflexivity. Qed.

Example dist_table_contiguous :
  table_contiguous dist_base dist_extra 29 = true.
Proof. vm_compute. reflexivity. Qed.

(** RFC 1951's one deliberate discontinuity, pinned to its exact index:
    code 284 (index 27) has 5 extra bits over base 227, which would reach
    259, but 258 is reserved to code 285, so 284 stops at 257.  The
    contiguity check therefore MUST fail at 28 — a "fix" that made it pass
    would be a wrong spec. *)
Example length_table_284_anomaly :
  table_contiguous length_base length_extra 28 = false.
Proof. vm_compute. reflexivity. Qed.

(** The endpoints: max match length 258, max match distance 32768 (the
    DEFLATE window). *)
Example length_max : nth 28 length_base 0%nat = 258%nat.
Proof. reflexivity. Qed.

(** Stated as a boolean rather than as an equation between [nat]s: 32769 in
    unary is 32769 constructors, and the kernel's structural comparison of
    two terms that deep overflows its stack.  [Nat.eqb] normalises to
    [true] and does not. *)
Example dist_max :
  Nat.eqb (nth 29 dist_base 0 + 2 ^ nth 29 dist_extra 0)%nat 32769%nat = true.
Proof. vm_compute. reflexivity. Qed.

(** [cl_order] is a permutation of 0..18: nineteen entries covering every
    symbol.  Catches a duplicated or dropped entry.  It does NOT catch a
    transposition — [dyn_block_decodes] does, because it depends on 18
    sitting at index 2 and 1 at index 17. *)
Example cl_order_covers :
  forallb (fun j => existsb (Nat.eqb j) cl_order) (seq 0 19) = true.
Proof. reflexivity. Qed.

(** *** 11.2 The fixed trees, against RFC 1951 §3.2.6's own code values

    The RFC prints the codes, not the lengths, so this checks
    [count_len] -> [nc] -> [code_offset] -> [code_bits] end to end against
    the standard.  It catches a wrong ORDER of the four length blocks,
    which the Kraft check below cannot see. *)
Example fixed_lit_rfc_codes :
  map (code_for fixed_lit_lengths 15%nat) [0; 143; 144; 255; 256; 279; 280; 287]%nat
  = [ Some (code_bits 48 8%nat);  Some (code_bits 191 8%nat);
      Some (code_bits 400 9%nat); Some (code_bits 511 9%nat);
      Some (code_bits 0 7%nat);   Some (code_bits 23 7%nat);
      Some (code_bits 192 8%nat); Some (code_bits 199 8%nat) ].
Proof. vm_compute. reflexivity. Qed.

(** The fixed literal/length code is complete: Kraft is an EQUALITY here,
    so a mis-sized [repeat] block changes the sum and this fails.  (The
    same test at 7 fails because the tree has 9-bit codes — which is the
    pin that [decode_lit_len]'s 15 is load bearing.) *)
Example fixed_lit_valid_b : valid_lengths_b fixed_lit_lengths 15%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example fixed_lit_valid_b_7 : valid_lengths_b fixed_lit_lengths 7%nat = false.
Proof. vm_compute. reflexivity. Qed.

Example fixed_dist_valid_b : valid_lengths_b fixed_dist_lengths 15%nat = true.
Proof. vm_compute. reflexivity. Qed.

(** A SECOND HONEST NON-TEST: the 32
    in [fixed_dist_lengths] is UNOBSERVABLE.  Distance codes 30 and 31 can
    never occur (RFC 1951 §3.2.6), [dist_base] has only 30 entries so
    [decode_lit_len] rejects them anyway, and trimming the tree to 30
    entries leaves every code for symbols 0..29 byte identical — [nc 5] is
    0 either way and [code_offset] is just the symbol index.  Kraft is an
    inequality, so even [valid_lengths_b] cannot see the difference.

    So [fixed_dist_lengths_length] above is a RESTATEMENT of the table and
    catches nothing on its own; it is kept because the RFC states 32, and
    the unobservability is pinned here rather than left as a comment. *)
Example fixed_dist_32_unobservable :
  map (code_for fixed_dist_lengths 15%nat) (seq 0 30)
  = map (code_for (repeat 5%nat 30) 15%nat) (seq 0 30).
Proof. vm_compute. reflexivity. Qed.

(** What IS observable: [dist_base] stopping at 30 entries, so a stream
    that names distance code 30 is rejected.  This catches a [dist_base]
    padded out to 32 with invented values. *)
Example fixed_dist_code_30_rejected :
  decode_lit_len fixed_lit_lengths fixed_dist_lengths
                 (code_bits 1 7%nat ++ code_bits 30 5%nat ++ repeat false 8)
  = None.
Proof. ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1g008Vg001ig002Kg01:]g0000g000PS10O1O2S11O1S12g00@6Q11O1S13O2g001OQ12g01<9g01=bg01?Ng01A;S14Q10g01AXS15g00fUS16g00X[S17O1g007:S18Q18Q18Q18Q18Q18Q18g007YO1O1O1O1O1S19O1O1S1:O2Q14Q10Q15Q16g00WQg00X6S1;Q1;Q1;Q17O1O1O1O1O1Q19O2g01C5Q10g00cYQ18Q1:O1O3O3O3O3Q13O3do").
Qed.

(** NON-VACUITY, and the form the encoder half consumes: the fixed trees
    discharge [Huff]'s [ValidLengths] hypothesis, so
    [Huff.hdecode_code_for] applies to them. *)
Lemma fixed_lit_valid : ValidLengths fixed_lit_lengths 15%nat.
Proof. apply valid_lengths_b_true. vm_compute. reflexivity. Qed.

Lemma fixed_dist_valid : ValidLengths fixed_dist_lengths 15%nat.
Proof. apply valid_lengths_b_true. vm_compute. reflexivity. Qed.

(** *** 11.3 [scatter_cl]

    Three transmitted values put a 1 at CL symbol [cl_order[2] = 18] and
    nowhere else.  Catches a scatter written as a gather (the inverse
    permutation), which would place nothing anywhere here, and catches a
    wrong [cl_order[2]]. *)
Example scatter_cl_third :
  scatter_cl [0; 0; 1]%nat
  = [0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 1]%nat.
Proof. vm_compute. reflexivity. Qed.

(** *** 11.4 A stored block, end to end

    Header byte 1 = BFINAL 1, BTYPE 00, five pad bits; then LEN = 2 and
    NLEN = 0xFFFD little endian; then the payload "HI".

    Catches: a missing [align_byte] (LEN would be read five bits early and
    the complement check would fail), LEN/NLEN swapped, a wrong complement
    constant, and a payload read in the wrong bit order. *)
Definition stored_bytes : list Z := [1; 2; 0; 253; 255; 72; 73].

Example stored_decodes :
  dec_stream_rem (bytes_bits stored_bytes) = Some ([72; 73], []).
Proof. vm_compute. reflexivity. Qed.

Example stored_valid : IsValidStreamFor stored_bytes [72; 73].
Proof. exists []. split; [vm_compute; reflexivity | cbn; lia]. Qed.

(** EXACTNESS IS LOAD BEARING.  Append one spare byte: the stream still
    decodes to the same output, but a whole byte is left over, so
    [IsValidStreamFor] must reject it.  If the [< 8] were dropped (or
    written [<= 8]) this would pass and the predicate would be the loose
    one under a different name. *)
Example stored_spare_byte_decodes :
  DecodesTo (bytes_bits (stored_bytes ++ [0])) [72; 73].
Proof. exists (bytes_bits [0]). vm_compute. reflexivity. Qed.

Example stored_spare_byte_not_exact :
  ~ IsValidStreamFor (stored_bytes ++ [0]) [72; 73].
Proof.
  intros [rem [H Hlt]]. vm_compute in H. inversion H; subst.
  cbn [length] in Hlt. lia.
Qed.

(** *** 11.5 A fixed-Huffman block, end to end, with a real LZ77 match

    Literal 'A' (65), literal 'B' (66), then a match of length 12 at
    distance 2 — an OVERLAPPING copy, so it exercises [Huff.lz_copy]'s
    closed form — then end of block.

    Codes: 65 -> [code_bits 113 8] and 66 -> [code_bits 114 8] (fixed
    literals are [48 + sym] at 8 bits); length 12 is code 265
    ([length_base[8] = 11], one extra bit set) whose fixed code is
    [code_bits 9 7]; distance 2 is code 1 ([dist_base[1] = 2], no extra
    bits) whose fixed code is [code_bits 1 5]; end of block is
    [code_bits 0 7].

    Catches: BFINAL/BTYPE read in the wrong bit order, the wrong fixed
    tree, MSB/LSB confusion between codewords and extra fields, a wrong
    [length_base[8]] or [length_extra[8]], a wrong [dist_base[1]], the
    [sym - 257] index shift, and a broken [decode_symbols] recursion (the
    block has four symbols, so the fuel path is genuinely iterated). *)
Definition fixed_block_bits : list bool :=
  [true]                                   (* BFINAL = 1 *)
  ++ write_bits 2%nat 1                    (* BTYPE  = 01, fixed *)
  ++ code_bits 113 8%nat                   (* literal 'A' *)
  ++ code_bits 114 8%nat                   (* literal 'B' *)
  ++ code_bits 9 7%nat                     (* length code 265 *)
  ++ write_bits 1%nat 1                    (* + 1 extra bit -> length 12 *)
  ++ code_bits 1 5%nat                     (* distance code 1 -> distance 2 *)
  ++ code_bits 0 7%nat                     (* end of block *)
  ++ [false].                              (* pad to 40 bits *)

Example fixed_block_decodes :
  dec_stream_rem fixed_block_bits
  = Some ([65; 66; 65; 66; 65; 66; 65; 66; 65; 66; 65; 66; 65; 66], [false]).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1g008Vg001ig002Kg0000S10g0088S11O1Q10g000PS12O1O2S13O1S14g004[Q13g005=Q10Q11O1Q10Q12O1g00C3S15Q11g00fUS16g00X6S17g00WQS18Q18Q18Q18Q18g00X[O1O1O1O1S19O1O1O1S1:Q15Q11Q16Q18Q17Q19O1O1O1S1;Q15Q11Q1:Q15Q11Q1;Q15Q11Q1:Q15Q11Q1;Q15Q11Q1:Q15Q11Q1;Q15Q11Q1:Q15Q11Q1;Q15Q11Q1:Q15Q11Q1;Q15Q11Q1:Q15Q11Q1;g00AoS1<Q11O1O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q15Q12g00cYQ1<Q12O1O3O4O2S1=O2g001OQ14g01CTg01E=O1Q1=O3do").
Qed.

(** The same block one symbol at a time, so a failure localises. *)
Example fixed_block_first_symbol :
  decode_lit_len fixed_lit_lengths fixed_dist_lengths
                 (code_bits 113 8%nat ++ [true; false])
  = Some (LzLit 65, [true; false]).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1g008Vg001ig002Kg01:]S10g0000S11g000PS12O1O2S13O1S14g004[Q13g005=Q10Q11Q12O1g01Fhg00fUS15g00X6S16g00WQS17Q17Q17Q17Q17g00X[S18O1O1O1O1O1O1O1O1g00C3S19Q12g00[[Q19Q12g00cYg00AoQ12O1O3O3S1:O4O2S1;O2g001OQ14g01<9g01=bg01?Ng01A;Q12g01AXQ15Q16Q17Q17Q17Q16Q16Q18O1O1O1O1O1O1O1g007:S1<Q1<Q1<Q1<Q1<Q1<Q1<Q1<g007YO1O1O1O1O1O1O1O1O2Q1:O3O3Q1;O3do").
Qed.

Example fixed_block_match_symbol :
  decode_lit_len fixed_lit_lengths fixed_dist_lengths
                 (code_bits 9 7%nat ++ write_bits 1%nat 1
                  ++ code_bits 1 5%nat ++ [true])
  = Some (LzRef 12 2, [true]).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1g008Vg001ig002Kg01:]S10g0000S11g000PS12O1O2S13O1S14g004[Q13g005=Q10Q11Q12O1g01HDg007:S15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15g007YS16O1O1S17O1O1O1S18O1O1S19O1O1O1O1O1Q17O2g00C3Q12g00[[g00AoQ12O1O3S1:O4O2S1;O2g001OQ14g01<9g01=bg01?Ng01A;S1<Q12g01AXS1=g00fUS1>g00X6g00WQS1?Q1?g00X[S1@O1O1O1O1Q19O2Q1<Q12g01I`Q15Q16O1Q1>Q1@O1O2Q1<Q12Q1=Q1>Q1@O1Q18O2Q1:O3O3O3O3Q1;O3do").
Qed.

(** *** 11.6 A dynamic block, end to end

    The one test that exercises §3.2.7.  HLIT = 0 (257 literal lengths),
    HDIST = 0 (1 distance length), HCLEN = 14 (18 transmitted code-length
    lengths, enough to reach [cl_order[17] = 1]).  The code-length tree
    gives symbols 1 and 18 one bit each, so CL symbol 1 is [false] and CL
    symbol 18 is [true].  The 258 lengths are then run-length coded as
    65 zeros (18, extra 54), one 1, 138 zeros (18, extra 127), 52 zeros
    (18, extra 41), one 1, one 1 — putting a 1-bit code on literal 65 and
    on end-of-block 256, and a 1-bit distance code on distance symbol 0.
    The data is then literal 'A' followed by end of block.

    Catches: a wrong [cl_order] permutation, the HLIT +257 / HDIST +1 /
    HCLEN +4 offsets, a 3-bit field read at the wrong width, symbol 18's
    base 11 and its 7 extra bits, [scatter_cl]'s direction, and the
    [firstn]/[skipn] split between the literal and distance vectors. *)
Definition dyn_block_bits : list bool :=
  [true]                                   (* BFINAL = 1 *)
  ++ write_bits 2%nat 2                    (* BTYPE  = 10, dynamic *)
  ++ write_bits 5%nat 0                    (* HLIT  = 0  -> 257 *)
  ++ write_bits 5%nat 0                    (* HDIST = 0  -> 1 *)
  ++ write_bits 4%nat 14                   (* HCLEN = 14 -> 18 *)
  ++ flat_map (write_bits 3%nat)
       [0; 0; 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 1]
  ++ ([true] ++ write_bits 7%nat 54)       (* 18: 11 + 54 = 65 zeros *)
  ++ [false]                               (* 1: literal 65 gets length 1 *)
  ++ ([true] ++ write_bits 7%nat 127)      (* 18: 11 + 127 = 138 zeros *)
  ++ ([true] ++ write_bits 7%nat 41)       (* 18: 11 + 41 = 52 zeros *)
  ++ [false]                               (* 1: literal 256 gets length 1 *)
  ++ [false]                               (* 1: distance 0 gets length 1 *)
  ++ [false]                               (* data: literal 'A' *)
  ++ [true]                                (* data: end of block *)
  ++ repeat false 7.

Example dyn_block_decodes :
  dec_stream_rem dyn_block_bits = Some ([65], repeat false 7).
Proof. vm_compute. reflexivity. Qed.

(** The header alone, so a failure localises to §3.2.7 rather than to the
    data.  257 literal lengths with a 1 at index 65 and at index 256; one
    distance length. *)
Example dyn_block_tables_shape :
  match decode_dynamic_tables
          (write_bits 5%nat 0 ++ write_bits 5%nat 0 ++ write_bits 4%nat 14
           ++ flat_map (write_bits 3%nat)
                [0; 0; 1; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 1]
           ++ ([true] ++ write_bits 7%nat 54)
           ++ [false]
           ++ ([true] ++ write_bits 7%nat 127)
           ++ ([true] ++ write_bits 7%nat 41)
           ++ [false] ++ [false]) with
  | None => None
  | Some (lit, dst, _) =>
      Some (length lit, nth 65 lit 0%nat, nth 256 lit 0%nat, dst)
  end = Some (257%nat, 1%nat, 1%nat, [1]%nat).
Proof. vm_compute. reflexivity. Qed.

(** *** 11.7 Two blocks, and the window that crosses between them

    A stored block carrying "HI" (BFINAL = 0) followed by a fixed block
    whose only symbol is a match of length 2 at distance 2 — reaching back
    into the PREVIOUS block's output.  Catches an accumulator that is
    reset per block, which every other test here would pass. *)
Definition two_block_bits : list bool :=
  bytes_bits [0; 2; 0; 253; 255; 72; 73]
  ++ [true]                                (* BFINAL = 1 *)
  ++ write_bits 2%nat 1                    (* BTYPE  = 01, fixed *)
  ++ code_bits 1 7%nat                     (* length code 257 -> length 3 *)
  ++ code_bits 1 5%nat                     (* distance code 1 -> distance 2 *)
  ++ code_bits 0 7%nat                     (* end of block *)
  ++ repeat false 2.                       (* pad to 80 bits *)

Example two_block_window_crosses :
  dec_stream_rem two_block_bits
  = Some ([72; 73; 72; 73; 72], repeat false 2).
Proof. ltac2:(KReplay.run1 (kr_t_DeflateSpec ()) [] "p%1g008Vg001ig002Kg0000S10g0088S11O1Q10g000PS12O1O2S13O1S14g004[S15Q13g005=S16Q10Q11O1Q10Q12O1g00C3S17Q11g00fUS18g00WQS19Q19Q19g00X6S1:Q19Q19g00X[O1O1O1O1O1S1;O1O1S1<Q17Q11Q18Q1:Q1;O1O1S1=Q17Q11Q1<Q17Q11Q1=Q17Q11Q1<g00AoS1>Q11O1O3O3O3O3O3S1?Q17Q12g00cYS1@Q17Q12Q1@Q1>Q12O1O3O3O4O2O2g001OQ14g01CTg01K>O1Q15Q13Q16Q10Q11O1Q10Q12O1Q1?g01C5Q12Q1@g007:S1AQ1Ag007YO1O1O3O4O2O3do").
Qed.

(** *** 11.8 The reserved block type

    BTYPE = 11 is reserved; the decoder must not accept it. *)
Example reserved_btype_rejected :
  dec_stream_rem ([true] ++ write_bits 2%nat 3 ++ repeat false 21) = None.
Proof. vm_compute. reflexivity. Qed.
