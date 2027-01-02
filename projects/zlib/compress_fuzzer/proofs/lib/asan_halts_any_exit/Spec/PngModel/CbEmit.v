(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.CbEmit — the seam: zlib's [compress_block] emits what the
      declarative encoder says it does (the round-trip emit layer, with EmitSym.v and BwStream.v).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    This is the file the other two were built for.  [EmitSym.v] proved the
    declarative per-symbol inverse over [list bool]; [BwStream.v] gave the
    transcribed bit writer an abstraction into [list bool]; this joins them
    to [Trees.v]'s [cb_step], which is zlib's [compress_block] loop body
    ([trees.c:906-946]) transcribed bug for bug.  It is therefore the only
    file of the three whose statement says anything about the reference
    BINARY, and the only one that has to reconcile two vocabularies.

    TWO VOCABULARIES FOR ONE RFC TABLE, and the trap in it.
    [Trees.v:188-240] carries zlib's tables as [zarr] (functions [Z -> Z]):
    [base_length], [extra_lbits], [base_dist], [extra_dbits], indexed by
    code number.  [DeflateSpec.v:93-111] carries RFC 1951 §3.2.5's as
    [list nat]: [length_base], [length_extra], [dist_base], [dist_extra].
    Same tables, two representations, and names that differ only by word
    order — the shape of hazard seen for the two [Code]
    records.  Every crossing below is discharged by COMPUTATION over the
    full index range, never by an import and never by eyeball.

    AND THE TABLES DO NOT MATCH ENTRY FOR ENTRY.  This is the finding that
    shaped the file.  zlib's tables are OFFSET — [base_length] is relative
    to [MIN_MATCH] ([base_length[i] = length_base[i] - 3]) and [base_dist]
    to a distance of one ([base_dist[i] = dist_base[i] - 1]) — which is
    expected.  What is NOT expected is that the offset FAILS at one entry:
    zlib's [base_length[28] = 0], a SENTINEL, where RFC's
    [length_base[28] = 258].  Length code 285 has zero extra bits, so zlib
    never reads that entry, and [compress_block] skips the send entirely
    ([if Z.eqb ex 0]).  The two sides still agree — but they agree because
    the WIDTH is zero and [write_bits 0] is [[]] on both sides, NOT because
    the bases agree.  A table-agreement lemma stated as
    "[Z.of_nat length_base[i] = base_length i + 3] for all i" is FALSE, and
    it is false at exactly the index RFC 1951 made anomalous, i = 28,
    where the table holds 0 (see below).

    AND THAT 0 IS DELIBERATE — DO NOT "REPAIR" IT.  A [.rodata]
    diff (all ten deflate tables byte-for-byte)
    confirms the binary carries 0 there, and the reason is that zlib's
    [tr_static_init] loop runs [code = 0 .. LENGTH_CODES-2], i.e. 0..27, so
    index 28 is a slot it NEVER WRITES and nothing ever reads (code 285 has
    no extra bits).  [Trees.v] transcribes the uninitialised slot rather
    than tidying it to 255 — bug-for-bug fidelity at a value no proof can
    see.  A model that "fixed" it would still satisfy every length bound and
    every round-trip theorem, and only a [.rodata] diff would catch the
    divergence.  So the crossing is stated at
    the level of the BITS EMITTED ([lextra_agree] below), which is what the
    seam actually needs and which is true at every index including 28.

    WHAT IS ASSUMED, and it is one interface with a named supplier.
    [tree_codes t lengths] says a zlib [ct_data] tree agrees with [Huff]'s
    canonical construction ON THE STREAM: for every symbol the length vector
    codes, the tree's stored code written LSB-first by [send_bits] is the
    canonical codeword.  That is the code-construction layer's job (the
    [gen_codes]/[bi_reverse] work), and it is where the bit REVERSAL is
    discharged — see [BwStream.v]'s header.

    BUT FOR THE STATIC TREES IT IS NOT ASSUMED, IT IS PROVED.
    [static_ltree_codes] and [static_dtree_codes] below discharge
    [tree_codes_upto] for zlib's PRECOMPUTED static trees ([Trees.static_ltree] / [static_dtree]) by
    computation over all 288 and 30 symbols.  So for static-Huffman blocks
    this file needs nothing from the code-construction layer, and the corollary
    [cb_step_emits_static] is unconditional in that parameter.  It is also
    an independent cross-check of both artefacts: zlib's hand-computed
    bit-reversed table and [Huff.v]'s [nc]/[code_offset] construction from
    the RFC length vector are two unrelated derivations of the same 318
    codewords, and they agree bit for bit. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff DeflateSpec ZBitsOut Trees BwStream EmitSym.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_CbEmit () := "K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib5Lists4List7forallbI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit;dcode_hi_atC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit4zseqK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmitBtree_codes_reflectC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees<static_ltreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpecAfixed_lit_lengthsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit<tree_codes_bC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4Tree00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4CbSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit?tree_codes_uptoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream5bw_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4c_bwC47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit7cb_distC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4c_sxI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit5cb_lcC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit:DcodeRangeC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;length_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees8LITERALSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6d_codeI47Corelib4Init5Logic2ex00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff8code_forK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream9bw_streamC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit6cb_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees7cb_stepC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7EmitSym7EmitsToC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit9cb_sym_ofC56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit;lcode_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit4znthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec;length_baseC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec<length_extraI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6CbStep00C56Stdlib6ZArith6BinInt1Z3ltbK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6CbStep01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees4CbSt01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_send_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6t_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;extra_dbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;extra_lbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees;base_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees9base_distK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Trees6CbStep02I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff6lz_sym00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff6lz_sym01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Huff6lz_sym02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec9dist_baseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel;DeflateSpec:dist_extraC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStream6zwriteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit<lextra_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7EmitSym:emit_extraC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit<dextra_agreeC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00K47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith4Znat5Z2Nat2idK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8ZBitsOut8Buf_sizeC47Corelib5Lists7ListDef3nthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit:lext_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit:dext_agreeK46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit;lbase_agreeK46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmit;dbase_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8BwStreamCbw_send_bits_streamC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel6CbEmitAsend_extra_streamK47Corelib4Init5Logic2ex01C46Stdlib5Lists4List9app_assocC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7EmitSym8emit_symC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init3Nat3addC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega5Tauto8GFormula06".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Enumerating a [Z] range without quadratic cost

    [seq 0 32768 : list nat] builds 32768 UNARY numerals and is quadratic;
    the distance check below runs over the whole DEFLATE window, so it
    matters.  [zseq] uses [nat] only as fuel, one constructor per step. *)

Fixpoint zseq (n : nat) (start : Z) : list Z :=
  match n with O => [] | S k => start :: zseq k (start + 1) end.

Lemma In_zseq : forall n start x,
  start <= x < start + Z.of_nat n -> In x (zseq n start).
Proof.
  induction n as [|n IH]; intros start x H; cbn [zseq].
  - cbn in H. lia.
  - rewrite Nat2Z.inj_succ in H.
    destruct (Z.eq_dec x start) as [->|Hne]; [now left|].
    right. apply IH. lia.
Qed.

Lemma forallb_zseq : forall (f : Z -> bool) n start x,
  forallb f (zseq n start) = true ->
  start <= x < start + Z.of_nat n -> f x = true.
Proof.
  intros f n start x Hb Hx.
  rewrite forallb_forall in Hb. apply Hb, In_zseq, Hx.
Qed.

(** The form every check below uses: the bound as a [Z] literal, with the
    [Z.of_nat] of the fuel discharged by computation once. *)
Lemma forallb_zseq' : forall (f : Z -> bool) (n : nat) (m : Z) x,
  Z.of_nat n = m -> forallb f (zseq n 0) = true -> 0 <= x < m -> f x = true.
Proof. intros f n m x Hm Hb Hx. apply (forallb_zseq f n 0 x Hb). lia. Qed.

(** Same, from an arbitrary start.  BOTH must be applied with [_] for [f]:
    writing the predicate out by hand at the call site makes unification
    compare two lambdas up to conversion, and it does that by EVALUATING the
    [forallb] — slow for a 254-element range, versus instant
    when [f] is left to be read off the boolean lemma's own type by delta. *)
Lemma forallb_zseq'' : forall (f : Z -> bool) (n : nat) (lo hi : Z) x,
  lo + Z.of_nat n = hi -> forallb f (zseq n lo) = true -> lo <= x < hi -> f x = true.
Proof. intros f n lo hi x Hm Hb Hx. apply (forallb_zseq f n lo x Hb). lia. Qed.

(** [znth] reads a [list nat] table at a [Z] index, in [Z]. *)
Definition znth (l : list nat) (i : Z) : Z := Z.of_nat (nth (Z.to_nat i) l 0%nat).

Lemma nth_error_znth : forall l i,
  0 <= i -> (Z.to_nat i < length l)%nat ->
  nth_error l (Z.to_nat i) = Some (Z.to_nat (znth l i)).
Proof.
  intros l i Hi Hlen. unfold znth.
  rewrite Nat2Z.id. now apply nth_error_nth'.
Qed.

(** ** 2. The two vocabularies, reconciled by computation *)

(** *** 2.1 Extra-bit WIDTHS agree exactly, at every index *)

Lemma lext_agree : forall li, 0 <= li < 29 -> znth length_extra li = extra_lbits li.
Proof.
  intros li H. apply Z.eqb_eq.
  apply (forallb_zseq' (fun i => Z.eqb (znth length_extra i) (extra_lbits i)) 29 29);
    [vm_compute; reflexivity | vm_compute; reflexivity | lia].
Qed.

Lemma dext_agree : forall di, 0 <= di < 30 -> znth dist_extra di = extra_dbits di.
Proof.
  intros di H. apply Z.eqb_eq.
  apply (forallb_zseq' (fun i => Z.eqb (znth dist_extra i) (extra_dbits i)) 30 30);
    [vm_compute; reflexivity | vm_compute; reflexivity | lia].
Qed.

(** *** 2.2 BASES agree only where the width is non-zero

    The sentinel.  Stated with its guard, because without the guard it is
    false at [li = 28] — see the header. *)

Lemma lbase_agree : forall li,
  0 <= li < 29 -> 0 < extra_lbits li -> znth length_base li = base_length li + 3.
Proof.
  intros li H Hex.
  assert (Hb : (if Z.ltb 0 (extra_lbits li)
                then Z.eqb (znth length_base li) (base_length li + 3)
                else true) = true).
  { apply (forallb_zseq' (fun i => if Z.ltb 0 (extra_lbits i)
                                   then Z.eqb (znth length_base i) (base_length i + 3)
                                   else true) 29 29);
      [vm_compute; reflexivity | vm_compute; reflexivity | lia]. }
  rewrite (proj2 (Z.ltb_lt 0 (extra_lbits li)) Hex) in Hb.
  now apply Z.eqb_eq.
Qed.

(** The distance side has NO sentinel: every one of the thirty entries is a
    true offset by one.  Checked, not assumed — the asymmetry with the
    length table is exactly the sort of thing that is invisible until
    somebody enumerates. *)
Lemma dbase_agree : forall di,
  0 <= di < 30 -> znth dist_base di = base_dist di + 1.
Proof.
  intros di H. apply Z.eqb_eq.
  apply (forallb_zseq' (fun i => Z.eqb (znth dist_base i) (base_dist i + 1)) 30 30);
    [vm_compute; reflexivity | vm_compute; reflexivity | lia].
Qed.

(** *** 2.3 zlib's index tables land inside the RFC ranges

    [_length_code] over all 256 legal [lc] values and [d_code] over the
    whole 32768-entry window.  These are the facts that make the
    declarative [emit_extra] SUCCEED, i.e. that zlib never names a code
    whose range excludes the value it is encoding. *)

Definition lcode_range_b : bool :=
  forallb (fun lc => let li := length_code lc in
    andb (andb (Z.leb 0 li) (Z.ltb li 29))
         (andb (andb (Z.leb (znth length_base li) (lc + 3))
                     (Z.ltb (lc + 3 - znth length_base li) (2 ^ znth length_extra li)))
               (Z.leb (znth length_extra li) 16)))
    (zseq 256 0).

Lemma lcode_range_ok : lcode_range_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lcode_range : forall lc, 0 <= lc < 256 ->
  0 <= length_code lc < 29
  /\ znth length_base (length_code lc) <= lc + 3
       < znth length_base (length_code lc) + 2 ^ znth length_extra (length_code lc)
  /\ znth length_extra (length_code lc) <= 16.
Proof.
  intros lc Hlc.
  pose proof (forallb_zseq' _ 256 256 lc ltac:(vm_compute; reflexivity)
                            lcode_range_ok ltac:(lia)) as H.
  cbv zeta in H.
  apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff in H1 as [Ha Hb].
  apply andb_true_iff in H2 as [H3 Hc].
  apply andb_true_iff in H3 as [Hd He].
  apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Z.leb_le in Hd. apply Z.ltb_lt in He. apply Z.leb_le in Hc.
  repeat split; lia.
Qed.

(** *** The distance-code range over the WHOLE 32768-entry window

    TWO RULES, both learned the hard way and both mechanical.

    (1) EVERY REFLECTED PREDICATE IS A NAMED CONSTANT, never an inline lambda.
    (2) EVERY BOOLEAN FACT IS STATED IN APPLIED FORM — [forallb f (zseq n b)
        = true], NOT [some_definition_b = true].

    Both exist to stop a CONVERSION from normalising the boolean.  When the
    kernel or the elaborator cannot match an argument's type syntactically it
    falls back to whnf, and whnf of a 32768-element [forallb] over a
    512-entry table lookup plus a [Z.pow] per element is very slow in the
    standard evaluator — [vm_compute]'s speed is available only where a
    TACTIC asks for it, never to a conversion check.  With a [_b] constant
    in the way, an [exact] of such a fact does not finish; stated applied
    ([dcode_lo_all], [dcode_hi_all]), the whole file is fast.  Any delta
    step that is genuinely wanted is taken explicitly by [unfold ... in H],
    where it is cheap and visible, instead of being left to unification. *)

Definition dcode_at (d1 : Z) : bool :=
  let dc := d_code d1 in
  andb (andb (Z.leb 0 dc) (Z.ltb dc 30))
       (andb (andb (Z.leb (znth dist_base dc) (d1 + 1))
                   (Z.ltb (d1 + 1 - znth dist_base dc) (2 ^ znth dist_extra dc)))
             (Z.leb (znth dist_extra dc) 16)).

(** THE SHIFT STRUCTURE, which is why 510 checks replace 32768.

    Above 255, [d_code dist] is [dist_code (256 + dist >> 7)] — it reads the
    distance only through its top bits.  So all 128 distances sharing a shift
    value get the same code, and checking that block's two ENDPOINTS covers it:
    the range test is monotone in [d1] on both sides, so if the code's window
    contains [q*128] and [q*128+127] it contains everything between.
    256 checks below the boundary plus 254 above it, against 32768.

    WHY THE SPLIT: the kernel re-check (coqchk) of a single
    whole-range version is far slower than this form.

    Both predicates are NAMED CONSTANTS and both facts are stated in APPLIED
    form, per the whnf law: a conversion that cannot match syntactically falls
    back to normalising the [forallb], and [vm_compute] is available only where
    a TACTIC asks for it, never to a conversion check. *)

Definition dcode_hi_at (i : Z) : bool :=
  let q := i + 2 in
  let dc := dist_code (256 + q) in
  andb (andb (Z.leb 0 dc) (Z.ltb dc 30))
       (andb (andb (Z.leb (znth dist_base dc) (q * 128 + 1))
                   (Z.ltb (q * 128 + 128 - znth dist_base dc)
                          (2 ^ znth dist_extra dc)))
             (Z.leb (znth dist_extra dc) 16)).

Lemma z128 : Z.of_nat 128 = 128. Proof. vm_compute. reflexivity. Qed.
Lemma z254 : Z.of_nat 254 = 254. Proof. vm_compute. reflexivity. Qed.
Lemma z256z : Z.of_nat 256 = 256. Proof. vm_compute. reflexivity. Qed.

(** Applied form on both: no [_b] constant for a conversion to unfold. *)
Lemma dcode_lo_all : forallb dcode_at (zseq 256 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dcode_hi_all : forallb dcode_hi_at (zseq 254 0) = true.
Proof. ltac2:(KReplay.run1 (kr_t_CbEmit ()) [] "p%1g0000g000JS10g000jS11O2g001JQ10g001dg002@g002^g004?g005YS12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g0068O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1g006WO2O3Q11O3do").
Qed.

Definition DcodeRange (d1 : Z) : Prop :=
  0 <= d_code d1 < 30
  /\ znth dist_base (d_code d1) <= d1 + 1
       < znth dist_base (d_code d1) + 2 ^ znth dist_extra (d_code d1)
  /\ znth dist_extra (d_code d1) <= 16.

Lemma DcodeRange_lo : forall d1, 0 <= d1 < 256 -> DcodeRange d1.
Proof.
  intros d1 Hd.
  pose proof (forallb_zseq' dcode_at 256 256 d1 z256z dcode_lo_all Hd) as H.
  unfold dcode_at in H. cbv beta zeta in H.
  apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff in H1 as [Ha Hb].
  apply andb_true_iff in H2 as [H3 Hc].
  apply andb_true_iff in H3 as [Hd2 He].
  apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Z.leb_le in Hd2. apply Z.ltb_lt in He. apply Z.leb_le in Hc.
  unfold DcodeRange. repeat split; lia.
Qed.

Lemma DcodeRange_hi : forall d1, 256 <= d1 < 32768 -> DcodeRange d1.
Proof.
  intros d1 [Hlo Hhi].
  assert (Hm : 0 <= d1 mod 128 < 128) by (apply Z.mod_pos_bound; lia).
  assert (Hdm : d1 = 128 * (d1 / 128) + d1 mod 128) by (apply Z.div_mod; lia).
  assert (Hq2 : 2 <= d1 / 128) by (apply Z.div_le_lower_bound; lia).
  assert (Hq256 : d1 / 128 < 256) by (apply Z.div_lt_upper_bound; lia).
  assert (Hi : 0 <= d1 / 128 - 2 < 254) by lia.
  pose proof (forallb_zseq' dcode_hi_at 254 254 (d1 / 128 - 2) z254 dcode_hi_all Hi) as H.
  unfold dcode_hi_at in H. cbv beta zeta in H.
  replace (d1 / 128 - 2 + 2) with (d1 / 128) in H by lia.
  apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff in H1 as [Ha Hb].
  apply andb_true_iff in H2 as [H3 Hc].
  apply andb_true_iff in H3 as [Hd2 He].
  apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Z.leb_le in Hd2. apply Z.ltb_lt in He. apply Z.leb_le in Hc.
  assert (Hdc : d_code d1 = dist_code (256 + d1 / 128)).
  { unfold d_code. rewrite (proj2 (Z.ltb_ge d1 256) Hlo).
    rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  unfold DcodeRange. rewrite Hdc. repeat split; lia.
Qed.

Lemma DcodeRange_all : forall d1, 0 <= d1 < 32768 -> DcodeRange d1.
Proof.
  intros d1 Hd.
  destruct (Z.ltb_spec d1 256) as [Hlt|Hge].
  - apply DcodeRange_lo; lia.
  - apply DcodeRange_hi; lia.
Qed.

(** *** 2.4 THE CROSSING THAT MATTERS: the extra-bit FIELDS agree as BITS

    Not as base values — see the header.  At [li = 28] the two bases differ
    (0 vs 258) and the fields are nonetheless equal, because the width is
    zero and [zwrite 0] is [[]] on both sides.  That case is the [else]
    branch below and it is why this lemma is stated over bits. *)

Lemma lextra_agree : forall lc, 0 <= lc < 256 ->
  emit_extra length_base length_extra
             (Z.to_nat (length_code lc)) (Z.to_nat (lc + 3))
  = Some (zwrite (extra_lbits (length_code lc))
                 (lc - base_length (length_code lc))).
Proof.
  intros lc Hlc.
  pose proof (lcode_range lc Hlc) as [Hli [Hrange Hw16]].
  set (li := length_code lc) in *.
  assert (Hlenb : (Z.to_nat li < length length_base)%nat)
    by (rewrite length_base_length; lia).
  assert (Hlene : (Z.to_nat li < length length_extra)%nat)
    by (rewrite length_extra_length; lia).
  unfold emit_extra.
  rewrite (nth_error_znth length_base li) by (lia || assumption).
  rewrite (nth_error_znth length_extra li) by (lia || assumption).
  assert (Hpe : 0 < 2 ^ znth length_extra li)
    by (apply Z.pow_pos_nonneg; [lia | unfold znth; lia]).
  replace (Nat.leb (Z.to_nat (znth length_base li)) (Z.to_nat (lc + 3))) with true
    by (symmetry; apply Nat.leb_le; unfold znth in *; lia).
  replace (Nat.ltb (Z.to_nat (lc + 3) - Z.to_nat (znth length_base li))%nat
                   (2 ^ Z.to_nat (znth length_extra li))%nat) with true.
  2:{ symmetry. apply Nat.ltb_lt.
      apply (proj2 (Nat2Z.inj_lt _ _)).
      rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
      rewrite <- two_pow_nat.
      rewrite !Z2Nat.id by (unfold znth in *; lia). lia. }
  cbn [andb].
  f_equal.
  rewrite <- (lext_agree li Hli).
  unfold zwrite.
  (* THE CASE SPLIT MUST COME BEFORE ANY [f_equal] ON THE VALUE.  At
     [li = 28] the two bases differ (0 vs 258), so the values are NOT equal
     and a proof that reduced [write_bits W a = write_bits W b] to [a = b]
     would be trying to prove something false.  What is true is that [W] is
     zero there, so both sides are [[]] whatever the values are. *)
  destruct (Z.eq_dec (znth length_extra li) 0) as [E0|Ene].
  - rewrite E0. reflexivity.
  - f_equal.
    assert (Hex : 0 < extra_lbits li)
      by (rewrite <- (lext_agree li Hli); unfold znth in *; lia).
    rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
    rewrite !Z2Nat.id by (unfold znth in *; lia).
    rewrite (lbase_agree li Hli Hex). lia.
Qed.

(** The distance side of the same crossing.  The distance table has no
    sentinel ([dbase_agree] is unconditional), so this one needs no case
    split on the width — the asymmetry with [lextra_agree] is the table's,
    not the proof's. *)
Lemma dextra_agree : forall dist,
  1 <= dist <= 32768 -> DcodeRange (dist - 1) ->
  emit_extra dist_base dist_extra
             (Z.to_nat (d_code (dist - 1))) (Z.to_nat dist)
  = Some (zwrite (extra_dbits (d_code (dist - 1)))
                 (dist - 1 - base_dist (d_code (dist - 1)))).
Proof.
  intros dist Hd [Hdc [Hrange Hw16]].
  set (dc := d_code (dist - 1)) in *.
  assert (Hlenb : (Z.to_nat dc < length dist_base)%nat)
    by (rewrite dist_base_length; lia).
  assert (Hlene : (Z.to_nat dc < length dist_extra)%nat)
    by (rewrite dist_extra_length; lia).
  unfold emit_extra.
  rewrite (nth_error_znth dist_base dc) by (lia || assumption).
  rewrite (nth_error_znth dist_extra dc) by (lia || assumption).
  replace (Nat.leb (Z.to_nat (znth dist_base dc)) (Z.to_nat dist)) with true
    by (symmetry; apply Nat.leb_le; unfold znth in *; lia).
  replace (Nat.ltb (Z.to_nat dist - Z.to_nat (znth dist_base dc))%nat
                   (2 ^ Z.to_nat (znth dist_extra dc))%nat) with true.
  2:{ symmetry. apply Nat.ltb_lt.
      apply (proj2 (Nat2Z.inj_lt _ _)).
      rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
      rewrite <- two_pow_nat.
      rewrite !Z2Nat.id by (unfold znth in *; lia). lia. }
  cbn [andb].
  f_equal.
  rewrite <- (dext_agree dc ltac:(lia)).
  unfold zwrite. f_equal.
  rewrite Nat2Z.inj_sub by (unfold znth in *; lia).
  rewrite !Z2Nat.id by (unfold znth in *; lia).
  rewrite (dbase_agree dc ltac:(lia)). lia.
Qed.

(** ** 3. The code-assignment interface, and its static-tree DISCHARGE

    [tree_codes t lengths] is the one thing this file takes from the code-construction layer:
    a zlib [ct_data] tree agrees with [Huff]'s canonical construction ON THE
    STREAM.  Note what the three conjuncts are for.  The bit equality alone
    is NOT enough: [zwrite n v] reads only the low [n] bits of [v], so it
    constrains neither the WIDTH nor the code's range, and
    [bw_send_bits_stream] needs both. *)

(** The bound [n] is NOT decoration.  RFC 1951 §3.2.6 declares THIRTY-TWO
    fixed distance codes and [fixed_dist_lengths] has 32 entries, but zlib's
    [static_dtree] materialises only THIRTY ([Trees.v:146-150]), so
    [t_len static_dtree 30] reads off the end of the array and returns 0.
    An unbounded [tree_codes static_dtree fixed_dist_lengths] is therefore
    FALSE, at exactly symbols 30 and 31.  It is the same unobservability [DeflateSpec.v] pins
    at [fixed_dist_32_unobservable] and the reason [dist_base] stops at 30:
    those two codes cannot occur, so the binary does not carry them. *)
Definition tree_codes_upto (t : Tree) (lengths : list nat) (n : nat) : Prop :=
  forall i cw, (i < n)%nat -> code_for lengths 15%nat i = Some cw ->
    0 < t_len t (Z.of_nat i) <= 16
    /\ 0 <= t_code t (Z.of_nat i) < 2 ^ t_len t (Z.of_nat i)
    /\ cw = zwrite (t_len t (Z.of_nat i)) (t_code t (Z.of_nat i)).

Definition tcode_ok_b (t : Tree) (lengths : list nat) (i : nat) : bool :=
  match code_for lengths 15%nat i with
  | None => true
  | Some cw =>
      let s := Z.of_nat i in
      andb (andb (Z.ltb 0 (t_len t s)) (Z.leb (t_len t s) 16))
           (andb (andb (Z.leb 0 (t_code t s)) (Z.ltb (t_code t s) (2 ^ t_len t s)))
                 (if list_eq_dec Bool.bool_dec cw (zwrite (t_len t s) (t_code t s))
                  then true else false))
  end.

Definition tree_codes_b (t : Tree) (lengths : list nat) (n : nat) : bool :=
  forallb (tcode_ok_b t lengths) (seq 0 n).

Lemma tree_codes_reflect : forall t lengths n,
  tree_codes_b t lengths n = true -> tree_codes_upto t lengths n.
Proof.
  intros t lengths n Hb i cw Hi Hcw.
  - unfold tree_codes_b in Hb. rewrite forallb_forall in Hb.
    specialize (Hb i ltac:(apply in_seq; lia)).
    unfold tcode_ok_b in Hb. rewrite Hcw in Hb. cbv zeta in Hb.
    apply andb_true_iff in Hb as [H1 H2].
    apply andb_true_iff in H1 as [Ha Hb1].
    apply andb_true_iff in H2 as [H3 Heq].
    apply andb_true_iff in H3 as [Hc Hd].
    apply Z.ltb_lt in Ha. apply Z.leb_le in Hb1.
    apply Z.leb_le in Hc. apply Z.ltb_lt in Hd.
    destruct (list_eq_dec Bool.bool_dec cw (zwrite (t_len t (Z.of_nat i))
                                                  (t_code t (Z.of_nat i))))
      as [E|]; [|discriminate].
    repeat split; assumption.
Qed.

(** NOT ASSUMED FOR THE STATIC TREES.  zlib's precomputed [static_ltree] and
    [static_dtree] (Trees.v) agree bit for bit with [Huff]'s
    canonical construction over RFC 1951 §3.2.6's fixed length vectors — all
    288 and 30 symbols, by computation.  Two consequences worth separating:
      * for static-Huffman blocks this file needs NOTHING from the code-construction layer;
      * it is an independent cross-check of both artefacts.  zlib's
        hand-computed, BIT-REVERSED table and [Huff.v]'s [nc]/[code_offset]
        construction from the length vector are two unrelated derivations of
        the same 318 codewords, written by different people decades apart,
        and they agree. *)

Lemma static_ltree_codes : tree_codes_upto static_ltree fixed_lit_lengths 288.
Proof. ltac2:(KReplay.run1 (kr_t_CbEmit ()) [] "p%1g0075g008]S10g00:>S11g005YS12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g0068O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S13g0000g000JS14g000jS15O2g001JQ14g00;jQ10Q11Q13O3Q15O3dO4o").
Qed.

Lemma static_dtree_codes : tree_codes_upto static_dtree fixed_dist_lengths 30.
Proof. apply tree_codes_reflect. vm_compute. reflexivity. Qed.

(** ** 4. What a [sym_buf] triple denotes

    [trees.c:906-914]: three bytes per entry, the distance low byte, the
    distance high byte, and the length code MINUS [MIN_MATCH] — or, when the
    distance is zero, a literal in the third slot. *)

Definition cb_dist (sym : zarr) (sx : Z) : Z :=
  Z.land (sym sx) 255 + Z.shiftl (Z.land (sym (sx + 1)) 255) 8.
Definition cb_lc (sym : zarr) (sx : Z) : Z := sym (sx + 2).

Definition cb_sym_of (sym : zarr) (sx : Z) : lz_sym :=
  if Z.eqb (cb_dist sym sx) 0
  then LzLit (cb_lc sym sx)
  else LzRef (Z.to_nat (cb_lc sym sx + 3)) (Z.to_nat (cb_dist sym sx)).

Definition cb_out (r : CbStep) : CbSt :=
  match r with CbCont s => s | CbDone s => s end.

(** Every literal 0..255 HAS a code in the fixed tree.  By reflection over
    the 288 symbols, for the same reason [tree_codes_b] is: an [In]-based
    argument over the four [repeat] blocks of [fixed_lit_lengths] is more
    fragile than computing. *)
Definition lit_coded_b : bool :=
  forallb (fun i => match code_for fixed_lit_lengths 15%nat i with
                    | Some _ => true | None => false end)
          (seq 0 288).

Lemma lit_coded_ok : lit_coded_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lit_coded : forall i, (i < 288)%nat ->
  exists cw, code_for fixed_lit_lengths 15%nat i = Some cw.
Proof.
  intros i Hi.
  pose proof lit_coded_ok as H. unfold lit_coded_b in H.
  rewrite forallb_forall in H.
  specialize (H i ltac:(apply in_seq; lia)).
  destruct (code_for fixed_lit_lengths 15%nat i) as [cw|];
    [now exists cw | discriminate].
Qed.

(** ** 5. THE SEAM, literal arm

    The [dist = 0] case needs no table at all: the emitted bits are exactly
    the tree's codeword, so this arm is unconditional in everything except
    the code assignment — and for the static tree that too is discharged
    (see [cb_step_emits_lit_static]). *)

Theorem cb_step_emits_lit : forall sym symnext lt dt ll dl n st,
  tree_codes_upto lt ll n ->
  (256 <= n)%nat ->
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) = 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  (exists cw, code_for ll 15%nat (Z.to_nat (cb_lc sym (c_sx st))) = Some cw) ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext lt dt st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo ll dl (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext lt dt st))).
Proof.
  intros sym symnext lt dt ll dl n st Hlt Hn Hwf Hd0 Hlc [cw Hcw].
  assert (Hid : Z.of_nat (Z.to_nat (cb_lc sym (c_sx st))) = cb_lc sym (c_sx st))
    by lia.
  assert (Hin : (Z.to_nat (cb_lc sym (c_sx st)) < n)%nat).
  { apply (Nat.lt_le_trans _ 256 _); [|exact Hn].
    apply (proj2 (Nat2Z.inj_lt _ _)). rewrite Hid.
    replace (Z.of_nat 256) with 256 by (vm_compute; reflexivity). lia. }
  destruct (Hlt _ _ Hin Hcw) as [Hlen [Hcode Hbits]].
  rewrite Hid in Hlen, Hcode, Hbits.
  exists cw. unfold cb_sym_of. rewrite Hd0. cbn [Z.eqb].
  assert (Hstep : c_bw (cb_out (cb_step sym symnext lt dt st))
                  = send_code (cb_lc sym (c_sx st)) lt (c_bw st)).
  { unfold cb_step, cb_out, cb_dist, cb_lc in *.
    rewrite Hd0. cbn [Z.eqb].
    destruct (Z.ltb (c_sx st + 3) symnext); reflexivity. }
  destruct (bw_send_bits_stream (t_code lt (cb_lc sym (c_sx st)))
                                (t_len lt (cb_lc sym (c_sx st))) (c_bw st)
                                Hwf ltac:(unfold Buf_size; lia) Hcode)
    as [Hs Hw].
  (* [split; [|split]] and NOT [repeat split]: [bw_wf] is itself a
     conjunction, and [repeat split] would take the goal apart past it. *)
  split; [|split].
  - rewrite Hstep. unfold send_code. rewrite Hs, Hbits. reflexivity.
  - exists 0%nat, 0%nat. cbn [emit_sym].
    replace (andb (Z.leb 0 (cb_lc sym (c_sx st))) (Z.ltb (cb_lc sym (c_sx st)) 256))
      with true
      by (symmetry; apply andb_true_iff; split;
          [apply Z.leb_le | apply Z.ltb_lt]; lia).
    exact Hcw.
  - rewrite Hstep. unfold send_code. exact Hw.
Qed.

Corollary cb_step_emits_lit_static : forall sym symnext dt st,
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) = 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext static_ltree dt st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo fixed_lit_lengths fixed_dist_lengths (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext static_ltree dt st))).
Proof.
  intros sym symnext dt st Hwf Hd0 Hlc.
  apply (cb_step_emits_lit sym symnext static_ltree dt
                           fixed_lit_lengths fixed_dist_lengths 288 st
                           static_ltree_codes ltac:(lia) Hwf Hd0 Hlc).
  apply (lit_coded (Z.to_nat (cb_lc sym (c_sx st)))).
  apply (Nat.lt_le_trans _ 256 _); [|lia].
  apply (proj2 (Nat2Z.inj_lt _ _)).
  rewrite Z2Nat.id by lia.
  replace (Z.of_nat 256) with 256 by (vm_compute; reflexivity). lia.
Qed.

(** ** 6. THE SEAM, match arm

    The [dist <> 0] case emits four fields in order: the length code's
    codeword, its extra bits, the distance code's codeword, its extra bits.
    Two of the four are CONDITIONAL in the transcription
    ([if Z.eqb ex 0 then b1 else ...]), and the uniform statement works
    because [zwrite 0 _] is [[]] — a skipped send and a zero-width send append
    the same thing.  That is the same fact [lextra_agree]'s sentinel case
    rests on, used a second time. *)

Lemma send_extra_stream : forall v n b,
  bw_wf b -> 0 <= n <= Buf_size -> (n = 0 \/ 0 <= v < 2 ^ n) ->
  bw_stream (if Z.eqb n 0 then b else bw_send_bits v n b) = bw_stream b ++ zwrite n v
  /\ bw_wf (if Z.eqb n 0 then b else bw_send_bits v n b).
Proof.
  intros v n b Hwf Hn Hv.
  destruct (Z.eqb_spec n 0) as [->|Hne].
  - rewrite zwrite_0, app_nil_r. split; [reflexivity | exact Hwf].
  - destruct Hv as [->|Hv]; [contradiction|].
    apply (bw_send_bits_stream v n b Hwf Hn Hv).
Qed.

Theorem cb_step_emits_ref : forall sym symnext lt dt ll dl nl nd st,
  tree_codes_upto lt ll nl -> tree_codes_upto dt dl nd ->
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) <> 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  1 <= cb_dist sym (c_sx st) <= 32768 ->
  DcodeRange (cb_dist sym (c_sx st) - 1) ->
  (Z.to_nat (length_code (cb_lc sym (c_sx st)) + LITERALS + 1) < nl)%nat ->
  (Z.to_nat (d_code (cb_dist sym (c_sx st) - 1)) < nd)%nat ->
  (exists cw, code_for ll 15%nat
                (Z.to_nat (length_code (cb_lc sym (c_sx st)) + LITERALS + 1)) = Some cw) ->
  (exists dw, code_for dl 15%nat
                (Z.to_nat (d_code (cb_dist sym (c_sx st) - 1))) = Some dw) ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext lt dt st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo ll dl (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext lt dt st))).
Proof.
  ltac2:(KReplay.run1 (kr_t_CbEmit ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g00=Lg002@S10g00>dS11Q11g00@?S12g00@_S13O1Q12Q13O1Q13Q13g00A>S14g00BYf6f4f2O3S15Q15g00D>S16g00E[S17f2O1O1g00G4S18g001JS19Q10g00GMS1:f;g00HjS1;f3O1O2g006WS1<O3O1g00JCS1=g00J^S1>Q1<g00K:S1?f<Q1;f4O1O2S1@O2g00LUS1AQ1@g00M1S1Bg00MOS1CQ1CQ1CQ1CQ1CQ1CQ1CQ1Cg00N4S1DO1O1S1EO1S1FO1S1GO1O1O1S1HO1S1IO1S1JO2O2Q1=Q1>Q1BQ1DO1Q1:f=Q1;f5O1O2S1KO2Q1>Q1KQ1BQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1IO1O1O1O1O1O1O1O1S1LO2O2g00NYg00P9S1MQ1:f>Q1;f6O1O2Q1BQ1DO1O2O1g00PVS1Ng00PnS1Og00QNS1PQ1Pg00QkS1QQ1?f?Q1;f7O1O2O1g00SKS1RO2Q1BQ1DO1O2O1f9O2Q1NQ1Og00ThS1SQ1MQ1:f@Q1;f8O1O2Q1BQ1DO1O2O1O1f9O2g00VCS1TQ12g000JS1UO1Q12Q1UO1Q19g00V]S1VQ12Q1UO1O1S1Wg00W?S1Xf>g005YS1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1Yg0068S1ZO1O1O1S1[O1O1O1O1O1S1\O1S1]O1S1^O1O1O1O1O1S1_Q1OQ1PQ1PQ1QQ1?fBQ1;f:O1O2O1Q1RO2Q1BQ1DO1O2O1O3g00X[S1`Q12Q1UO1f0O2S1aO3i202cwpB0120O2Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1Xf?Q1_Q1OQ1PQ1PQ1QQ1?fCQ1;f;O1O2O1Q1RO2Q1BQ1DO1O2O1O3Q1aO3pB0120Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1Xf?Q1_Q1OQ1SQ1MQ1:fDQ1;f<O1O2Q1BQ1DO1O2O1O1O3Q1aO3i212dwpB0121O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1g00Y=S1bQ17g00Z^S1cg00\:S1dfEfDfCfBf=O5O1O1S1eO1g00]VS1fQ1UQ1bQ17f=O1O1f0O3O3Q1=g00^3S1gfAf@g00_QS1hfEQ1;f=O1O2f0O4Q16Q1eO1O2O2i222bspB0122O2pB1000f0Q12Q1UO1Q19Q1WQ1XfAQ1_Q1OQ1PQ1PQ1QQ1?fEQ1;f=O1O2O1Q1RO2Q1BQ1DO1O2O1O3Q1aO3Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1XfBQ1_Q1OQ1SQ1MQ1:fGQ1;f?O1O2Q1BQ1DO1O2O1O1O3Q1aO3pB0121O2Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1XfCQ1_Q1OQ1SQ1MQ1:fHQ1;f@O1O2Q1BQ1DO1O2O1O1O3Q1aO3pB0121Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q1cQ1dfIfHfGfFfAO5O1O1S1iO1Q1fQ1UQ1bQ17fAO1O1f0O3O3Q1=Q1gfEfDQ1hfIQ1;fAO1O2f0O4Q16Q1iO1O2O2pB0122O2f0Q12Q1UO1Q19Q1WQ1XfEQ1_Q1OQ1SQ1MQ1:fJQ1;fBO1O2Q1BQ1DO1O2O1O1O3Q1aO3fKQ1PQ1;fCO1Q1BQ1CQ1DO1O1S1jO2O1Q10Q1Pg00a0S1kfLQ1;fDO1O1Q1Bg00aNS1lQ1lQ1lQ1lQ1lQ1lQ1lQ1DO1O1S1mO1S1nO1O1O1O1O1S1oO2g00b3S1pQ1kfLQ1PQ1;fDO1Q1BQ1DO1O2O1Q1oO2Q1BQ1FO1S1qO2O2Q10g00bSf1f@O2Q1=Q1=Q1>Q1<Q1Qf1O1O2Q1AQ1Qf1O1Q1BQ1lQ1CQ1mO1O1O1S1rO2O2Q1=Q1=Q1>g00d4S1sg00eNS1tQ1Qf1O1O2S1uQ1Pf1Q1BQ1lQ1DO1O1S1vO2S1wO2Q1AQ1wQ1PQ1ug00g4S1xQ1jQ1sg00gQS1yQ1Qf1O1O2S1zO2O2O2O2Q1>Q1zQ1BQ1GO1S1{O2O2O2Q1=Q1=Q1>Q1<Q1Qf2O1O2Q1AQ1Qf2O1Q1rO2O2Q1=Q1=Q1>Q1sQ1tQ1Qf2O1O2S1|Q1Pf2Q1vO2S1}O2Q1AQ1}Q1PQ1|Q1xQ1jQ1sQ1yQ1Qf2O1O2S1~O2O2O2O2Q1>Q1~Q1{O2O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17g00i8S20Q14Q1UQ20g00jUS21Q1PQ1;fHO1Q1vO2S22fOO2g00k2S23g00lOS24Q22Q1Ug00mjS25g00oFS26f3Q1<O2S27g00ocS28g011GS29fNf4O2g012bS2:fNf4O2Q17fHO1O3Q1UQ25Q26g014<S2;Q1SQ1Mf3Q1BQ1DO1O2S2<O1S2=O1S2>Q1<O2Q28Q29fMQ2=O2Q2:fMQ2=O2Q1UQ25Q26g015\S2?Q1Qf4O1O1S2@Q1<O2Q28Q29fNQ1PQ1PQ1Qf4O1Q1RO2Q1BQ1DO1O2S2AO2Q2:fNQ2AO2Q17fHO1O3S2BQ28Q1Mf4g017<S2CQ1Qf4O1O1O2Q2@Q2BO3n0100000020000O3S2DQ28Q1MQ2<g018\S2EQ2=O1O2Q2>Q2DO3n0100000020101n0100000020001O2S2FO1g01::S2GQ2FO1n0100000020101f0f0i231ri241sn0112300021012410124O1S2HO1Q1fQ1UQ1bQ17fHO1O1f0O3O3Q1=Q1gfLfKQ1Ug01;WS2IQ27g01=3S2Jf4O1g01>OS2KQ1OQ1Pf4Q1vO2O1Q1Of3O1O2n0100000020000f0O4Q16Q2HO1O2O2pB0122O2f0Q1=Q1>Q1<Q1Qf4O1O2Q1AQ1Qf4O1Q1rO2O2Q1=Q1=Q1>Q1sQ1tQ1Qf5O1O2S2LQ1Pf5Q1vO2S2MO2Q1AQ2MQ1PQ2LQ1xQ1jQ1sQ1yQ1Qf5O1O2S2NO2O2O2O2Q1>Q2NQ1{O2O2Q1=Q1=Q1>Q1sQ1tQ1Qf6O1O2S2OQ1Pf6Q1vO2S2PO2Q1AQ2PQ1PQ2OQ1xQ1jQ1sQ1yQ1Qf6O1O2S2QO2O2O2O2Q1>Q2QQ1{O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fLO1Q1vO2S2RfSO2Q23Q24Q2RQ1UQ25Q26f7Q1<O2S2SQ28Q29fRf8O2Q2:fRf8O2Q17fLO1O3Q1UQ25Q26Q2;Q1SQ1Mf7Q1BQ1DO1O2S2TO1S2UO1S2VQ1<O2Q28Q29fQQ2UO2Q2:fQQ2UO2Q1UQ25Q26Q2?Q1Qf8O1O1S2WQ1<O2Q28Q29fRQ1PQ1PQ1Qf8O1Q1RO2Q1BQ1DO1O2S2XO2Q2:fRQ2XO2Q17fLO1O3S2YQ28Q1Mf8Q2CQ1Qf8O1O1O2Q2WQ2YO3n0100000020000O3S2ZQ28Q1MQ2TQ2EQ2UO1O2Q2VQ2ZO3n0100000020101n0100000020001O2S2[O1Q2GQ2[O1n0100000020101f0f0n0112300021012410124O1S2\O1Q1fQ1UQ1bQ17fLO1O1f0O3O3Q1=Q1gfPfOQ1UQ2IQ2SQ2Jf8O1Q2KQ1OQ1Pf8Q1vO2S2]O1Q1Of7O1O2n0100000020000f0O4Q16Q2\O1O2O2pB0122O2f0Q1=Q1>Q1sQ1tQ1Qf8O1O2S2^Q2]O2Q1AQ2]Q1PQ2^Q1xQ1jQ1sQ1yQ1Qf8O1O2O2O2O2O2Q1>Q1sQ1yQ1Qf9O1O2Q1{O2Q1=Q1=Q1>Q1<Q1SQ1Mf9Q1BQ1DO1O2S2_O1S2`O2Q1AQ2`Q1BQ1CQ1nO1O1S2aO2O2Q1=Q1=Q1>Q1sg01?kS2bQ2`O2S2cQ1PQ2_Q1BQ1DO1O2S2dO2Q1AQ2dQ1PQ2cQ1xQ1jQ1sg01AOS2eQ2`O2S2fO2O2O2O2Q1>Q2fQ1{O2O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fPO1Q1vO2S2gfWO2Q23Q24Q2gQ1UQ25Q26f;Q1<O2S2hQ28Q29fVf<O2Q2:fVf<O2Q17fPO1O3Q1UQ25Q26Q2;Q1SQ1Mf;Q1BQ1DO1O2S2iO1S2jO1S2kQ1<O2Q28Q29fUQ2jO2Q2:fUQ2jO2Q1UQ25Q26Q2?Q1Qf<O1O1S2lQ1<O2Q28Q29fVQ1PQ1PQ1Qf<O1Q1RO2Q1BQ1DO1O2S2mO2Q2:fVQ2mO2Q17fPO1O3S2nQ28Q1Mf<Q2CQ1Qf<O1O1O2Q2lQ2nO3n0100000020000O3S2oQ28Q1MQ2iQ2EQ2jO1O2Q2kQ2oO3n0100000020101n0100000020001O2S2pO1Q2GQ2pO1n0100000020101f0f0n0112300021012410124O1S2qO1Q1fQ1UQ1bQ17fPO1O1f0O3O3Q1=Q1gfTfSQ1UQ2IQ2hQ2Jf<O1Q2KQ1OQ1Pf<Q1vO2O1Q1Of;O1O2n0100000020000f0O4Q16Q2qO1O2O2pB0122O2fGQ1=Q1>Q1<Q2jO2Q1AQ2jQ2aO2O2Q1=Q1=Q1>Q1sQ2bQ1SQ1Mf<Q1BQ1DO1O2S2rO1S2sO2S2tQ1PQ2rQ1BQ1DO1O2S2uO2Q1AQ2uQ1PQ2tQ1xQ1jQ1sQ2eQ2sO2S2vO2O2O2O2Q1>Q2vQ1{O2O2Q1=Q1=Q1>Q1sQ2bQ1SQ1Mf=Q1BQ1DO1O2S2wO1S2xO2S2yQ1PQ2wQ1BQ1DO1O2S2zO2Q1AQ2zQ1PQ2yQ1xQ1jQ1sQ2eQ2xO2S2{O2O2O2O2Q1>Q2{Q1{O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fTO1Q1vO2S2|f[O2Q23Q24Q2|Q1UQ25Q26f?Q1<O2S2}Q28Q29fZf@O2Q2:fZf@O2Q17fTO1O3Q1UQ25Q26Q2;Q1SQ1Mf?Q1BQ1DO1O2S2~O1S30O1S31Q1<O2Q28Q29fYQ30O2Q2:fYQ30O2Q1UQ25Q26Q2?Q1Qf@O1O1S32Q1<O2Q28Q29fZQ1PQ1PQ1Qf@O1Q1RO2Q1BQ1DO1O2S33O2Q2:fZQ33O2Q17fTO1O3S34Q28Q1Mf@Q2CQ1Qf@O1O1O2Q32Q34O3n0100000020000O3S35Q28Q1MQ2~Q2EQ30O1O2Q31Q35O3n0100000020101n0100000020001O2S36O1Q2GQ36O1n0100000020101f0f0n0112300021012410124O1S37O1Q1fQ1UQ1bQ17fTO1O1f0O3O3Q1=Q1gfXfWQ1UQ2IQ2}Q2Jf@O1Q2KQ1OQ1Pf@Q1vO2O1Q1Of?O1O2n0100000020000f0O4Q16Q37O1O2O2pB0122O2f0Q1=Q1>Q1sQ2bQ30O2S38Q1PQ2~Q1BQ1DO1O2S39O2Q1AQ39Q1PQ38Q1xQ1jQ1sQ2eQ30O2O2O2O2O2Q1>Q1sQ2eQ1SQ1Mf@Q1BQ1DO1O2O1O2Q1{O2fUQ1OQ1PQ1PQ1QfBO1Q1RO2Q1BQ1DO1O2O1S3:fIfNfHO4Q1=Q1=Q1AQ1<Q2:f\g01C4S3;Q3:O1S3<O2S3=O2Q1>Q3=Q1{O2O2Q1=Q1=Q1>Q1<Q29f\Q3<O2S3>O2Q1AQ3>Q1xQ1jQ3=O2O2O2Q19Q12Q1UO1fIg01CTS3?Q3=Q3>O2O3O2O2Q1=Q1=Q1AQ1<Q2:f]Q3;Q1OQ1PQ1PQ1QfCO1Q1RO2Q1BQ1DO1O2O1O1S3@O2S3AO2Q1>Q3AQ1{O2O2Q1=Q1=Q1>Q1<Q29f]Q3@O2S3BO2Q1AQ3BQ1xQ1jQ3AO2O2O2Q19Q12Q1UO1fJQ3?Q3AQ3BO2O3O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fYO1Q1vO2S3Cf`O2Q23Q24Q3CQ1UQ25Q26fDQ1<O2S3DQ28Q29f_fEO2Q2:f_fEO2Q17fYO1O3Q1UQ25Q26Q2;Q1SQ1MfDQ1BQ1DO1O2S3EO1S3FO1S3GQ1<O2Q28Q29f^Q3FO2Q2:f^Q3FO2Q1UQ25Q26Q2?Q1QfEO1O1S3HQ1<O2Q28Q29f_Q1PQ1PQ1QfEO1Q1RO2Q1BQ1DO1O2S3IO2Q2:f_Q3IO2Q17fYO1O3S3JQ28Q1MfEQ2CQ1QfEO1O1O2Q3HQ3JO3n0100000020000O3S3KQ28Q1MQ3EQ2EQ3FO1O2Q3GQ3KO3n0100000020101n0100000020001O2S3LO1Q2GQ3LO1n0100000020101f0f0n0112300021012410124O1S3MO1Q1fQ1UQ1bQ17fYO1O1f0O3O3Q1=Q1gf]f\Q1UQ2IQ3DQ2JfEO1Q2KQ1OQ1PfEQ1vO2O1Q1OfDO1O2n0100000020000f0O4Q16Q3MO1O2O2pB0122O2f0Q1=Q1AQ1<Q2:f_Q3;Q1OQ3IO1O1O2S3NO2Q1>Q3NQ1{O2O2Q1=Q1=Q1>Q1<Q29f`Q3;Q1OQ1PQ1PQ1QfFO1Q1RO2Q1BQ1DO1O2O1O1S3OO2S3PO2Q1AQ3PQ1xQ1jQ2:f`Q3OO2S3QO2O2O2Q19Q12Q1UO1fMQ3?Q3QQ3PO2O3O2Q1=Q1=Q1>Q1<Q29faQ3;Q1OQ1PQ1PQ1QfGO1Q1RO2Q1BQ1DO1O2O1O1S3RO2S3SO2Q1AQ3SQ1xQ1jQ2:faQ3RO2S3TO2O2O2Q19Q12Q1UO1fNQ3?Q3TQ3SO2O3Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;f]O1Q1vO2S3UfdO2Q23Q24Q3UQ1UQ25Q26fHQ1<O2S3VQ28Q29fcfIO2Q2:fcfIO2Q17f]O1O3Q1UQ25Q26Q2;Q1SQ1MfHQ1BQ1DO1O2S3WO1S3XO1S3YQ1<O2Q28Q29fbQ3XO2Q2:fbQ3XO2Q1UQ25Q26Q2?Q1QfIO1O1S3ZQ1<O2Q28Q29fcQ1PQ1PQ1QfIO1Q1RO2Q1BQ1DO1O2S3[O2Q2:fcQ3[O2Q17f]O1O3S3\Q28Q1MfIQ2CQ1QfIO1O1O2Q3ZQ3\O3n0100000020000O3S3]Q28Q1MQ3WQ2EQ3XO1O2Q3YQ3]O3n0100000020101n0100000020001O2S3^O1Q2GQ3^O1n0100000020101f0f0n0112300021012410124O1S3_O1Q1fQ1UQ1bQ17f]O1O1f0O3O3Q1=Q1gfaf`Q1UQ2IQ3VQ2JfIO1Q2KQ1OQ1PfIQ1vO2O1Q1OfHO1O2n0100000020000f0O4Q16Q3_O1O2O2pB0122O2f0Q1=Q1>Q1<Q29fcQ3;Q1OQ3[O1O1S3`O2S3aO2Q1AQ3aQ1xQ1jQ2:fcQ3`O2O2O2O2Q19Q12Q1UO1fQQ3?Q2:fdQ3;Q1OQ1PQ1PQ1QfJO1Q1RO2Q1BQ1DO1O2O1O1S3bO2Q29fdQ3bO2O2O3f]Q1OQ1SQ1MfJQ1BQ1DO1O2O1O1S3cfMfVfLO4Q1=Q1=Q1AQ1<Q2:fdQ3;Q3cO1S3dO2S3eO2Q1>Q3eQ1{O2O2Q1=Q1=Q1>Q1<Q29fdQ3dO2S3fO2Q1AQ3fQ1xQ1jQ3eO2O2O2Q19Q12Q1UO1fMQ3?Q3eQ3fO2O3O2O2Q1=Q1=Q1AQ1<Q2:feQ3;Q1OQ1SQ1MfKQ1BQ1DO1O2O1O1O1S3gO2S3hO2Q1>Q3hQ1{O2O2Q1=Q1=Q1>Q1<Q29feQ3gO2S3iO2Q1AQ3iQ1xQ1jQ3hO2O2O2Q19Q12Q1UO1fNQ3?Q3hQ3iO2O3O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fbO1Q1vO2S3jfiO2Q23Q24Q3jQ1UQ25Q26fMQ1<O2S3kQ28Q29fhfNO2Q2:fhfNO2Q17fbO1O3Q1UQ25Q26Q2;Q1SQ1MfMQ1BQ1DO1O2S3lO1S3mO1S3nQ1<O2Q28Q29fgQ3mO2Q2:fgQ3mO2Q1UQ25Q26Q2?Q1QfNO1O1S3oQ1<O2Q28Q29fhQ1PQ1PQ1QfNO1Q1RO2Q1BQ1DO1O2S3pO2Q2:fhQ3pO2Q17fbO1O3S3qQ28Q1MfNQ2CQ1QfNO1O1O2Q3oQ3qO3n0100000020000O3S3rQ28Q1MQ3lQ2EQ3mO1O2Q3nQ3rO3n0100000020101n0100000020001O2S3sO1Q2GQ3sO1n0100000020101f0f0n0112300021012410124O1S3tO1Q1fQ1UQ1bQ17fbO1O1f0O3O3Q1=Q1gfffeQ1UQ2IQ3kQ2JfNO1Q2KQ1OQ1PfNQ1vO2O1Q1OfMO1O2n0100000020000f0O4Q16Q3tO1O2O2pB0122O2f0Q1=Q1AQ1<Q2:fgQ3;Q1OQ3mO1O1O2S3uO2Q1>Q3uQ1{O2O2Q1=Q1=Q1>Q1<Q29fhQ3;Q1OQ1SQ1MfNQ1BQ1DO1O2O1O1O1S3vO2S3wO2Q1AQ3wQ1xQ1jQ2:fhQ3vO2S3xO2O2O2Q19Q12Q1UO1fQQ3?Q3xQ3wO2O3O2Q1=Q1=Q1>Q1<Q29fiQ3;Q1OQ1SQ1MfOQ1BQ1DO1O2O1O1O1S3yO2S3zO2Q1AQ3zQ1xQ1jQ2:fiQ3yO2S3{O2O2O2Q19Q12Q1UO1fRQ3?Q3{Q3zO2O3Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;ffO1Q1vO2S3|fmO2Q23Q24Q3|Q1UQ25Q26fQQ1<O2S3}Q28Q29flfRO2Q2:flfRO2Q17ffO1O3Q1UQ25Q26Q2;Q1SQ1MfQQ1BQ1DO1O2S3~O1S40O1S41Q1<O2Q28Q29fkQ40O2Q2:fkQ40O2Q1UQ25Q26Q2?Q1QfRO1O1S42Q1<O2Q28Q29flQ1PQ1PQ1QfRO1Q1RO2Q1BQ1DO1O2S43O2Q2:flQ43O2Q17ffO1O3S44Q28Q1MfRQ2CQ1QfRO1O1O2Q42Q44O3n0100000020000O3S45Q28Q1MQ3~Q2EQ40O1O2Q41Q45O3n0100000020101n0100000020001O2S46O1Q2GQ46O1n0100000020101f0f0n0112300021012410124O1S47O1Q1fQ1UQ1bQ17ffO1O1f0O3O3Q1=Q1gfjfiQ1UQ2IQ3}Q2JfRO1Q2KQ1OQ1PfRQ1vO2O1Q1OfQO1O2n0100000020000f0O4Q16Q47O1O2O2pB0122O2f0Q1=Q1>Q1<Q29fkQ3;Q1OQ40O1O1S48O2S49O2Q1AQ49Q1xQ1jQ2:fkQ48O2O2O2O2Q19Q12Q1UO1fUQ3?Q2:flQ3;Q1OQ1SQ1MfRQ1BQ1DO1O2O1O1O1S4:O2Q29flQ4:O2O2O3g01E2fTfcO2Q19Q1Wg01FTS4;Q1tQ1yQ1OQ1QfTO1O1Q1OQ1PfTQ1vO2O1O4Q1`Q12Q1UO1Q3?Q2?Q1QfTO1O1Q1MfTQ2CQ1QfTO1O1O2O2O2O3g01H5fTg0000S4<Q10fqQ1PQ1;fiO1Q1jO2O1S4=O2Q19Q10fUQ4=O3S4>eQ4>Q4<Q10Q1PQ1kfrQ1;fjO1O1Q1oO2Q1pQ1kfrQ1PQ1;fjO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S4?O2Q19Q10fUQ4?O3S4@eQ4@g01IWS4AQ1NQ1OQ1SQ1MfVQ1BQ1DO1O2O1S4BO1S4CflO2Q1Ag01J>S4DQ1<Q4BO2Q3;flO1O2S4Eg01J[S4FQ13Q10Q1NQ3;Q1Ag01K@S4GQ4CQ10Q4DQ1<f0O2i251xpB0125S4HQ4BO1g01KbS4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4Hg01LGS4JQ4BQ4BQ4<Q10Q4BO2O<flQ3;flO1Q4<Q10Q3;flO1O2O<fbO4Q4EQ4AQ1NQ1OQ1PQ1PQ1QfXO1Q1RO2Q1BQ1DO1O2S4KO1S4LfnO2Q1AQ4DQ1<Q4KO2Q3;fnO1O2S4MQ4FQ13Q10Q1NQ3;Q1AQ4GQ4LQ4HQ4KO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ4KQ4KQ4<Q10Q4KO2O<fnQ3;fnO1Q4<Q10Q3;fnO1O2O<fdO4Q4Mg01M4S4NfnO1Q1>Q1<Q3;fnO1O2Q4NfpO1Q1>Q1<Q3;fpO1O2g01MYS4OQ1<Q1PQ1PQ1Qf[O1Q1RO2Q1BQ1DO1O2S4PO2g01N;S4QQ1=Q1AQ1<Q4PO2Q19Q10Q4DQ1<Q4PO2S4RQ4PO3O2Q1=Q1>Q4PQ1<O2Q19Q10Q4RQ1<O3O2O2Q4DQ1<Q1PQ1PQ1Qf\O1Q1RO2Q1BQ1DO1O2O2Q10Q4OQ1<Q1SQ1Mf\Q1BQ1DO1O2S4SO1S4TO2Q4QQ1=Q1AQ1<Q4TO2Q19Q10Q4DQ1<Q4TO2S4UQ4TO3O2Q1=Q1>Q4TQ1<O2Q19Q10Q4UQ1<O3O2O2Q4DQ1<Q1SQ1Mf]Q1BQ1DO1O2O1S4VO2Q10g01NUS4WQ1jQ1sQ2eQ1SQ1Mf^Q1BQ1DO1O2O1S4XO2O2Q1AQ1<Q1jO2S4YQ1>Q1<Q1sQ2eQ1SQ1Mf_Q1BQ1DO1O2O1S4ZO2O2Q1AQ1<Q1xQ1jQ1sQ2eQ1SQ1Mf`Q1BQ1DO1O2O1S4[O2O2O2pB1000pB1000Q1>Q1<Q1jO2S4\g01O=S4]g01OYS4^Q1jQ1sQ2eQ1SQ1MfaQ1BQ1DO1O2O1S4_O2S4`f1O3pB0000i262HapB0126Q4\Q4]Q1>Q1<Q1xQ1jQ4`O2O2pB1000pB1126Q4WQ1jQ2:fzQ3;Q1OQ4[O1O1O2O2Q4YQ1>Q1<Q2:f{Q3;Q1OQ4_O1O1O2O2Q1AQ1<Q1xQ1jQ2:f|Q3;Q1OQ1SQ1MfbQ1BQ1DO1O2O1S4aO1O1O2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:f}Q3;Q1OQ1SQ1MfcQ1BQ1DO1O2O1S4bO1O1O2S4cf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ4cO2O2pB1000pB1126Q4WQ1jQ1sQ1yQ1QfcO1O2O2Q4YQ1>Q1<Q1sQ1yQ1QfdO1O2O2Q1AQ1<Q1xQ1jQ1sQ1yQ1QfeO1O2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yQ1QffO1O2S4df1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ4dO2O2pB1000pB1126Q4WQ1jQ2:p+01@Q3;Q1OQ1PQ1PQ1QfeO1Q1RO2Q1BQ1DO1O2O1O1O2O2Q4YQ1>Q1<Q2:p+01AQ3;Q1OQ1PQ1PQ1QffO1Q1RO2Q1BQ1DO1O2O1O1O2O2Q1AQ1<Q1xQ1jQ2:p+01BQ3;Q1OQ1PQ1PQ1QfgO1Q1RO2Q1BQ1DO1O2O1O1O2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01CQ3;Q1OQ1PQ1PQ1QfhO1Q1RO2Q1BQ1DO1O2O1O1O2S4ef1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ4eO2O2pB1000pB1126Q10g01P=S4fg01P]S4gO1Q12Q4gO1g01QIS4hQ10f1O2g01QgS4iQ10O1g01RES4jg01RiS4kQ10O1g01STS4lg01T3S4mQ4mg01TSS4ng01U3S4oQ4kQ10O1Q4lQ4mQ4mQ4ng01UWS4pQ4kQ10O1Q4lQ4mQ4mQ4ng01V;S4qQ10g01VfS4rQ10Q1BQ1DO1O2S4sg01WIS4tg01X0S4uQ10Q1DO2S4vO4g01XSS4wO7S4xQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4vQ4tQ4rQ10Q1LO2O4Q4wO7O7S4yg01Y3S4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4ng01YUS4{Q4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4vg01Z9S4|Q4rQ10Q1<O2S4}O4Q4wO7O6S4~Q4zQ4mO1Q4yO8O8g01Z`Q4kQ10O1Q4nO2S50g01[BS51f0f2Q4<Q1Ug000jS52O2S53Q19Q1Ug01\4f0f2O2Q52O3dg01\`Q10Q1<f1O3S54O4S55i274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:Q10Q1=Q1>Q1BQ1DO1f0O2Q1>f0Q1LO2O2Q19Q10f1Q1<O3g01]?S56pB1000Q1=Q1>Q1BQ1DO1f2O2S57Q1>f2Q1LO2O2pB1000pB1000pB112:f0fgfvfxO3i2;7__arithpB212;i2<7__sat19pB212<i2=7__sat20pB212=i2>7__sat21pB212>i2?7__sat22pB212?i2@7__sat23pB212@i2A7__sat24pB212Ai2B7__sat25pB212Bi2C7__sat26pB212Ci2D3z18pB212Di2E3H18pB212Ei2F3z17pB212Fi2G3H17pB212Gi2H5cstr0pB212Hi2I4cstrpB212Ii2J4Hnl0pB212Ji2K4Hnd0pB212Ki2L8heq_distpB212Li2M6heq_lcpB212Mg01]\S58Q1=Q1>Q1<Q1SQ1MfTQ1BQ1DO1O2S59O1S5:O2Q1AQ5:Q2aO2O2Q1=Q1=Q1>Q1sQ2bQ5:O2S5;Q1PQ59Q1BQ1DO1O2S5<O2Q1AQ5<Q1PQ5;Q1xQ1jQ1sQ2eQ5:O2S5=O2O2O2O2S5>Q1>Q5=Q1{O2S5?O2fHQ58Q5>Q5?fDfCO4O4O3Q19Q1WQ4;Q2bQ2eQ1OQ5:O1Q1OfTO1O4Q1`Q12Q1UO1Q3?Q2;Q5:O1Q1MQ59Q2EQ5:O1O2O2O2O3Q1QfVO1Q10Q4BQ10g01^7fWQ1<O2g01^YS5@Q19Q10fWQ1<O3Q26fWQ1<O2O2Q26fXQ1<O2Q1UQ5@Q19Q10fYQ1<O3Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fqO1Q1vO2S5AfxO2S5BQ23Q24Q5AQ1UQ25f2Q28Q29fwf]O2Q2:fwf]O2Q17fqO1O3S5CQ1UQ25Q26Q2;f5O1Q1<O2Q28Q29fvf5O2Q2:fvf5O2Q1UQ25Q26Q2?f6O1Q1<O2Q28Q29fwQ1PQ1Pf6Q1RO2Q1BQ1DO1O2S5DO2S5EQ2:fwQ5DO2S5FQ17fqO1O3S5GQ28Q1Mf]Q2Cf6O1O2Q2?f6O1Q5GO3n0100000020000O3S5HQ28Q1MQ4SQ2Ef5O1O2Q2;f5O1Q5HO3n0100000020101S5In0100000020001O2S5JO1Q2GQ5JO1n0100000020101f0f0n0112300021012410124O1S5KO1Q1fQ1UQ1bQ17fqO1O1f0O3S5LO3Q1=Q1gfuftQ1UQ2If2Q2Jf]O1Q2KQ1OQ1Pf]Q1vO2O1Q1Of\O1O2S5Mn0100000020000f0O4Q16Q5KO1O2O2pB0122O2f1Q19Q10fZQ1<O3S5Ng01_<Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q5BQ23Q24Q5AQ5CO2S5OO1Q2GQ5OO1n0100000020000f0f0n0112300021012410124O1S5PO1Q5LO3Q1=Q1gfuftQ2Jf]O1f0O4Q16Q5PO1O2O2pB0122O2flf0O1O2i2N1EpB012Nf0O1Q18Q5NO1g01_[S5QQ10Q3;Q1OQ1PQ1Pf5Q1RO2Q1BQ1DO1O2S5RO1O1Q10Q1=Q1AQ1<Q2:fwf0O2S5SO2Q1>Q5SQ1{O2O2i2O1zpB012OfFQ5Rg01`7S5TQ5RQ4<Q10Q1Qf\O1O2Q19Q10f5Q1Qf\O1O3S5UeQ5UQ4<Q10Q4TO2Q19Q10f5Q4TO3S5VeQ5VQ4<Q10fzQ1PQ1;frO1Q1jO2O1S5WO2Q19Q10f^Q5WO3S5XeQ5XQ4<Q10Q1PQ1kf{Q1;fsO1O1Q1oO2Q1pQ1kf{Q1PQ1;fsO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S5YO2Q19Q10f^Q5YO3S5ZeQ5ZQ4AQ1NQ1Of8O1fuO2Q1AQ4DQ1<f8O2Q3;fuO1O2S5[Q4FQ13Q10Q1NQ3;Q1AQ4GQ1Of8O1Q4Hf8O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf8f8Q4<Q10f8O2O<fuQ3;fuO1Q4<Q10Q3;fuO1O2O<fkO4Q5[Q4AQ1NQ1OQ1PQ1Pf:Q1RO2Q1BQ1DO1O2S5\O1S5]fwO2Q1AQ4DQ1<Q5\O2Q3;fwO1O2S5^Q4FQ13Q10Q1NQ3;Q1AQ4GQ5]Q4HQ5\O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5\Q5\Q4<Q10Q5\O2O<fwQ3;fwO1Q4<Q10Q3;fwO1O2S5_O<fmO4Q5^Q4NfwO1Q1>Q1<Q3;fwO1O2Q4NfyO1Q1>Q1<Q3;fyO1O2S5`Q4OQ1<Q1PQ1Pf=Q1RO2Q1BQ1DO1O2S5aO2Q4QQ1=Q1AQ1<Q5aO2Q19Q10Q4DQ1<Q5aO2S5bQ5aO3O2Q1=Q1>Q5aQ1<O2Q19Q10Q5bQ1<O3O2O2Q4DQ1<Q1PQ1Pf>Q1RO2Q1BQ1DO1O2S5cO2S5dQ10Q4OQ1<f>O2Q4QQ1=Q1AQ1<f>O2Q19Q10Q4DQ1<f>O2S5ef>O3O2Q1=Q1>f>Q1<O2Q19Q10Q5eQ1<O3O2O2Q4DQ1<f?O2S5fQ10Q4WQ1jQ1sQ1yfAO2S5gO2Q4YQ1>Q1<Q1sQ1yfBO2S5hO2Q1AQ1<Q1xQ1jQ1sQ1yfCO2S5iO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfDO2S5jf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ5jO2S5kO2pB1000pB1126Q4WQ1jQ2:p+01EQ3;Q1OQ1PQ1PfCQ1RO2Q1BQ1DO1O2S5lO1S5mO1O2O2Q4YQ1>Q1<Q2:p+01FQ3;Q1OQ1PQ1PfDQ1RO2Q1BQ1DO1O2S5nO1S5oO1O2S5pO2Q1AQ1<Q1xQ1jQ2:p+01GQ3;Q1OQ1PQ1PfEQ1RO2Q1BQ1DO1O2S5qO1O1O2S5rO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01HQ3;Q1OQ1PQ1PfFQ1RO2Q1BQ1DO1O2S5sO1O1O2S5tf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ5tO2S5uO2pB1000pB1126Q4WQ1jQ2:p+01FQ3;Q1OfDO1O1O2O2S5vQ4YQ1>Q1<Q2:p+01GQ3;Q1OfEO1O1O2S5wO2Q1AQ1<Q1xQ1jQ2:p+01HQ3;Q1OfFO1O1O2S5xO2O2pB1000pB1000S5yQ4\Q4]Q4^Q1jQ2:p+01IQ3;Q1OfGO1O1O2S5zf1O3pB0000pB0126S5{Q4\Q4]Q1>Q1<Q1xQ1jQ5zO2S5|O2pB1000pB1126S5}Q4WQ1jQ1sQ2efFO2O2Q4YQ1>Q1<Q1sQ2efGO2S5~O2Q1AQ1<Q1xQ1jQ1sQ2efHO2S60O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efIO2S61f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ61O2S62O2pB1000pB1126p-0p-0Q10Q10Q4fQ4gO1Q12Q4gO1g01`US63Q10Q4hQ10f2O2S64f1g01a3S65Q10O1O4S66Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q4tQ4vO4Q4wO7S67g01aQS68Q4kQ10O1Q4lQ4mQ4mQ4nf4O6S69O7S6:Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4sQ4tQ4uQ10Q1CQ1DO1O2S6;O4Q4wO7S6<Q68Q4kQ10O1Q4lQ4mQ4mQ4nf5O6S6=O7S6>Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4{Q4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q6;Q4|Q4}O4Q4wO7S6?O6S6@Q4zQ4mO1Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q4tg01b5S6AQ10Q6AQ10Q4vQ4rQ10Q1JO2S6BO3Q4sO3O4Q4wO7O8O8O8Q50Q55pB2127pB2128pB2129pB012:i2P4__x2pB012Pi2Q4__p1pB012Qi2R4__p2pB012RS6Cp-0p-0Q10Q10Q1=Q1>Q1<f0O2S6Df2O2S6EQ1=Q57f4O2S6FQ19Q10f3Q1<O3Q56pB1000S6GQ1>Q1<Q1PQ1Pf3Q1JO2Q1BQ1DO1O2S6HO2pB1000pB1000pB1000pB112:pB112PpB112QpB112RS6If0Q1>fpQ1LO2Q1AfJQ1rO2fpfJflp+01@p+01BO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212Mi2S6heq_dcpB212Si2T6heq_lipB212TQ1>Q1<Q5RO2eO2O6Q1=Q1AQ1<Q2:fvQ5RO2S6JO2Q1>Q6JQ1{O2O2Q5QQ10Q3;Q1OQ5DO1O1Q10Q1=Q1>Q1<Q29fxf0O2S6KO2Q1AQ6KQ1xQ1jQ2:fxf0O2O2O2O2pB012OfCQ5DQ5TQ5DQ4<Q10Q1Qf]O1O2Q19Q10f6Q1Qf]O1O3S6LeQ6LQ4<Q10Q4VO2Q19Q10f6Q4VO3S6MeQ6MQ4<Q10f{Q1PQ1;fsO1Q1jO2O1S6NO2Q19Q10f_Q6NO3S6OeQ6OQ4<Q10Q1PQ1kf|Q1;ftO1O1Q1oO2Q1pQ1kf|Q1PQ1;ftO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S6PO2Q19Q10f_Q6PO3S6QeQ6QQ4AQ1NQ1Of9O1fvO2Q1AQ4DQ1<f9O2Q3;fvO1O2S6RQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of9O1Q4Hf9O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf9f9Q4<Q10f9O2O<fvQ3;fvO1Q4<Q10Q3;fvO1O2O<flO4Q6RQ4AQ1NQ1OQ1PQ1Pf;Q1RO2Q1BQ1DO1O2S6SO1S6TfxO2Q1AQ4DQ1<Q6SO2Q3;fxO1O2S6UQ4FQ13Q10Q1NQ3;Q1AQ4GQ6TQ4HQ6SO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6SQ6SQ4<Q10Q6SO2O<fxQ3;fxO1Q4<Q10Q3;fxO1O2S6VO<fnO4Q6UQ4NfxO1Q1>Q1<Q3;fxO1O2Q4NfzO1Q1>Q1<Q3;fzO1O2S6WQ4OQ1<Q5cO2Q4QQ1=Q1AQ1<Q5cO2Q19Q10Q5dQ5cO3O2Q1=Q1>Q5cQ1<O2Q19Q10Q5dQ1<O3O2O2Q4DQ1<Q1PQ1Pf?Q1RO2Q1BQ1DO1O2S6XO2S6YQ10Q4OQ1<f?O2Q4QQ1=Q1AQ1<f?O2Q19Q10Q5ff?O3O2Q1=Q1>f?Q1<O2Q19Q10Q5fQ1<O3O2O2Q4DQ1<f@O2S6ZQ10Q4WQ1jQ5hO2Q4YQ1>Q1<Q5iO2Q1AQ1<Q5kO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfEO2S6[f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ6[O2S6\O2pB1000pB1126Q4WQ1jQ5pO2Q4YQ1>Q1<Q5rO2Q1AQ1<Q5uO2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01IQ3;Q1OQ1PQ1PfGQ1RO2Q1BQ1DO1O2S6]O1S6^O1O2S6_f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ6_O2O2pB1000pB1126Q4WQ1jQ5wO2S6`Q4YQ1>Q1<Q5xO2Q1AQ1<Q5|O2pB1000pB1000S6aQ4\Q4]Q4^Q1jQ2:p+01JQ3;Q1OfHO1O1O2S6bf1O3pB0000pB0126S6cQ4\Q4]Q1>Q1<Q1xQ1jQ6bO2S6dO2pB1000pB1126S6eQ4WQ1jQ5~O2Q4YQ1>Q1<Q60O2Q1AQ1<Q62O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efJO2S6ff1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ6fO2S6gO2pB1000pB1126Q6CQ6If0Q1>fqQ1LO2Q1AfKQ1rO2fqfKfmp+01Ap+01CO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1>Q1<Q5DO2eO2O6Q1=Q1>Q1<Q5EO2Q1AQ5EQ1xQ1jQ5FO2O2O2Q5QQ10Q3;Q1OQ1PQ1Pf7Q1RO2Q1BQ1DO1O2S6hO1O1Q10Q19Q12Q1UO1ffQ3?Q2:fyf0O2S6iQ29fyf0O2O2O3pB012OfCQ6hQ5TQ6hQ4<Q10Q1Qf^O1O2Q19Q10f7Q1Qf^O1O3S6jeQ6jQ4<Q10Q4XO2Q19Q10f7Q4XO3S6keQ6kQ4<Q10f|Q1PQ1;ftO1Q1jO2O1S6lO2Q19Q10f`Q6lO3S6meQ6mQ4<Q10Q1PQ1kf}Q1;fuO1O1Q1oO2Q1pQ1kf}Q1PQ1;fuO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S6nO2Q19Q10f`Q6nO3S6oeQ6oQ4AQ1NQ1Of:O1fwO2Q1AQ4DQ1<f:O2Q3;fwO1O2S6pQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of:O1Q4Hf:O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf:f:Q4<Q10f:O2O<fwQ3;fwO1Q5_O<fmO4Q6pQ4AQ1NQ1OQ1PQ1Pf<Q1RO2Q1BQ1DO1O2S6qO1S6rfyO2Q1AQ4DQ1<Q6qO2Q3;fyO1O2S6sQ4FQ13Q10Q1NQ3;Q1AQ4GQ6rQ4HQ6qO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6qQ6qQ4<Q10Q6qO2O<fyQ3;fyO1Q4<Q10Q3;fyO1O2S6tO<foO4Q6sQ4NfyO1Q5`Q4Nf{O1Q1>Q1<Q3;f{O1O2S6uQ4OQ1<Q6XO2Q4QQ1=Q1AQ1<Q6XO2Q19Q10Q6YQ6XO3O2Q1=Q1>Q6XQ1<O2Q19Q10Q6YQ1<O3O2O2Q4DQ1<Q1PQ1Pf@Q1RO2Q1BQ1DO1O2S6vO2S6wQ10Q4OQ1<f@O2Q4QQ1=Q1AQ1<f@O2Q19Q10Q6Zf@O3O2Q1=Q1>f@Q1<O2Q19Q10Q6ZQ1<O3O2O2Q4DQ1<fAO2S6xQ10Q4WQ1jQ5iO2Q4YQ1>Q1<Q5jO2Q1AQ1<Q6\O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfFO2S6yf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ6yO2S6zO2pB1000pB1126Q5vQ5yQ5{Q5}Q4WQ1jQ2:p+01IQ6]O2S6{O2Q4YQ1>Q1<Q2:p+01JQ1PQ1PfHQ1RO2Q1BQ1DO1O2S6|O2S6}O2Q1AQ1<Q1xQ1jQ2:p+01KQ1PQ1PfIQ1RO2Q1BQ1DO1O2S6~O2S70O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01LQ1PQ1PfJQ1RO2Q1BQ1DO1O2S71O2S72f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ72O2S73O2pB1000pB1126Q4WQ1jQ60O2Q4YQ1>Q1<Q61O2Q1AQ1<Q6gO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efKO2S74f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ74O2S75O2pB1000pB1126Q6CQ6If0Q1>frQ1LO2Q1AfLQ1rO2frfLfnp+01Bp+01DO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1>Q1<Q6hO2eO2O6Q19Q12Q1UO1feQ3?Q2:fxQ6hO2Q29fxQ6hO2O2O3Q5QQ10Q3;Q1Of7O1O1Q10Q1=Q1AQ1<Q6iO2Q1>Q6iQ1{O2O2pB012Of@f7Q5Tf7Q4<Q10Q1Qf_O1O2Q19Q10f8Q1Qf_O1O3S76eQ76Q4<Q10Q4ZO2Q19Q10f8Q4ZO3S77eQ77Q4<Q10f}Q1PQ1;fuO1Q1jO2O1S78O2Q19Q10faQ78O3S79eQ79Q4<Q10Q1PQ1kf~Q1;fvO1O1Q1oO2Q1pQ1kf~Q1PQ1;fvO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S7:O2Q19Q10faQ7:O3S7;eQ7;Q4AQ1NQ1Of;O1fxO2Q1AQ4DQ1<f;O2Q3;fxO1O2S7<Q4FQ13Q10Q1NQ3;Q1AQ4GQ1Of;O1Q4Hf;O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf;f;Q4<Q10f;O2O<fxQ3;fxO1Q6VO<fnO4Q7<Q4AQ1NQ1OQ5aO1S7=fzO2Q1AQ5bQ3;fzO1O2S7>Q4FQ13Q10Q1NQ3;Q1AQ4GQ7=Q4HQ5aO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5aQ5aQ4<Q10Q5aO2O<fzQ3;fzO1Q4<Q10Q3;fzO1O2S7?O<fpO4Q7>Q4NfzO1Q6WQ4Nf|O1Q1>Q1<Q3;f|O1O2S7@Q4OQ1<Q6vO2Q4QQ1=Q1AQ1<Q6vO2Q19Q10Q6wQ6vO3O2Q1=Q1>Q6vQ1<O2Q19Q10Q6wQ1<O3O2O2Q4DQ1<Q1PQ1PfAQ1RO2Q1BQ1DO1O2S7AO2S7BQ10Q4OQ1<fAO2Q4QQ1=Q1AQ1<fAO2Q19Q10Q6xfAO3O2Q1=Q1>fAQ1<O2Q19Q10Q6xQ1<O3O2O2Q4DQ1<fBO2S7CQ10Q4WQ1jQ5jO2Q4YQ1>Q1<Q6[O2Q1AQ1<Q6zO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfGO2S7Df1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7DO2S7EO2pB1000pB1126Q6`Q6aQ6cQ6eQ4WQ1jQ6}O2S7FQ4YQ1>Q1<Q70O2Q1AQ1<Q73O2pB1000pB1000S7GQ4\Q4]Q4^Q1jQ2:p+01MQ1PQ1PfKQ1RO2Q1BQ1DO1O2S7HO2S7If1O3pB0000pB0126S7JQ4\Q4]Q1>Q1<Q1xQ1jQ7IO2S7KO2pB1000pB1126S7LQ4WQ1jQ61O2Q4YQ1>Q1<Q6fO2Q1AQ1<Q75O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efLO2S7Mf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7MO2S7NO2pB1000pB1126p-0p-0Q10Q10Q4fQ4gO1Q12Q4gO1Q66Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6:Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6>Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6@Q4zQ4mO1Q67O8O8O8Q50Q55pB2127pB2128pB2129pB012:pB012PpB012QpB012RS7Op-0p-0Q10Q10Q6EQ6FQ6GQ1>Q1<f3O2S7PpB1000pB1000pB1000pB112:pB112PpB112QpB112RS7Qf0Q1>fsQ1LO2Q1AfLQ2aO2fsfLfgp+01Cp+01EO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1AQ1<Q2:fxf7O2S7RO2Q1>Q7RQ1{O2O2Q5QQ10Q3;Q1Of8O1O1Q10Q1=Q1>Q1<Q29fzf0O2S7SO2Q1AQ7SQ1xQ1jQ2:fzf0O2O2O2O2pB012Of=f8Q5Tf8Q4<Q10Q1Qf`O1O2Q19Q10f9Q1Qf`O1O3S7TeQ7TQ4<Q10Q4[O2Q19Q10f9Q4[O3S7UeQ7UQ4<Q10f~Q1PQ1;fvO1Q1jO2O1S7VO2Q19Q10fbQ7VO3S7WeQ7WQ4<Q10Q1PQ1kp+01@Q1;fwO1O1Q1oO2Q1pQ1kp+01@Q1PQ1;fwO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S7XO2Q19Q10fbQ7XO3S7YeQ7YQ4AQ1NQ1Of<O1fyO2Q1AQ4DQ1<f<O2Q3;fyO1O2S7ZQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of<O1Q4Hf<O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf<f<Q4<Q10f<O2O<fyQ3;fyO1Q6tO<foO4Q7ZQ4AQ1NQ1OQ5cO1S7[f{O2Q1AQ5dQ3;f{O1O2S7\Q4FQ13Q10Q1NQ3;Q1AQ4GQ7[Q4HQ5cO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5cQ5cQ4<Q10Q5cO2O<f{Q3;f{O1Q4<Q10Q3;f{O1O2S7]O<fqO4Q7\Q4Nf{O1Q6uQ4Nf}O1Q1>Q1<Q3;f}O1O2S7^Q4OQ1<Q7AO2Q4QQ1=Q1AQ1<Q7AO2Q19Q10Q7BQ7AO3O2Q1=Q1>Q7AQ1<O2Q19Q10Q7BQ1<O3O2O2Q4DQ1<Q1PQ1PfBQ1RO2Q1BQ1DO1O2S7_O2S7`Q10Q4OQ1<fBO2Q4QQ1=Q1AQ1<fBO2Q19Q10Q7CfBO3O2Q1=Q1>fBQ1<O2Q19Q10Q7CQ1<O3O2O2Q4DQ1<fCO2S7aQ10Q4WQ1jQ6[O2Q4YQ1>Q1<Q6yO2Q1AQ1<Q7EO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfHO2S7bf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7bO2S7cO2pB1000pB1126Q4WQ1jQ5xO2Q4YQ1>Q1<Q5zO2Q1AQ1<Q6dO2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01KQ3;Q1OfIO1O1O2S7df1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7dO2O2pB1000pB1126Q4WQ1jQ70O2Q4YQ1>Q1<Q72O2Q1AQ1<Q7KO2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01NQ1PQ1PfLQ1RO2Q1BQ1DO1O2S7eO2S7ff1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7fO2S7gO2pB1000pB1126Q4WQ1jQ6fO2Q4YQ1>Q1<Q74O2Q1AQ1<Q7NO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efMO2S7hf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7hO2S7iO2pB1000pB1126Q7OQ7Qf0Q1>ftQ1LO2Q1AfMQ2aO2ftfMfhp+01Dp+01FO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1>Q1<Q29fyf8O2S7jO2Q1AQ7jQ1xQ1jQ2:fyf8O2O2O2O2Q5QQ10Q3;Q1Of9O1O1Q10Q19Q12Q1UO1fdQ3?Q2:f{f0O2Q29f{f0O2O2O3pB012Of=f9Q5Tf9Q4<Q10Q1QfaO1O2Q19Q10f:Q1QfaO1O3S7keQ7kQ4<Q10Q4_O2Q19Q10f:Q4_O3S7leQ7lQ4<Q10p+01@Q1PQ1;fwO1Q1jO2O1S7mO2Q19Q10fcQ7mO3S7neQ7nQ4<Q10Q1PQ1kp+01AQ1;fxO1O1Q1oO2Q1pQ1kp+01AQ1PQ1;fxO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S7oO2Q19Q10fcQ7oO3S7peQ7pQ4AQ1NQ1Of=O1fzO2Q1AQ4DQ1<f=O2Q3;fzO1O2S7qQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of=O1Q4Hf=O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf=f=Q4<Q10f=O2O<fzQ3;fzO1Q7?O<fpO4Q7qQ4AQ1NQ1OQ6XO1S7rf|O2Q1AQ6YQ3;f|O1O2S7sQ4FQ13Q10Q1NQ3;Q1AQ4GQ7rQ4HQ6XO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6XQ6XQ4<Q10Q6XO2O<f|Q3;f|O1Q4<Q10Q3;f|O1O2S7tO<frO4Q7sQ4Nf|O1Q7@Q4Nf~O1Q1>Q1<Q3;f~O1O2S7uQ4OQ1<Q7_O2Q4QQ1=Q1AQ1<Q7_O2Q19Q10Q7`Q7_O3O2Q1=Q1>Q7_Q1<O2Q19Q10Q7`Q1<O3O2O2Q4DQ1<Q5lO2S7vQ10Q4OQ1<fCO2Q4QQ1=Q1AQ1<fCO2Q19Q10Q7afCO3O2Q1=Q1>fCQ1<O2Q19Q10Q7aQ1<O3O2O2Q4DQ1<fDO2Q10Q4WQ1jQ6yO2Q4YQ1>Q1<Q7DO2Q1AQ1<Q7cO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfIO2S7wf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7wO2O2pB1000pB1126Q7FQ7GQ7JQ7LQ4WQ1jQ2:p+01KfIO2S7xO2Q4YQ1>Q1<Q2:p+01LfJO2O2Q1AQ1<Q1xQ1jQ2:p+01MfKO2S7yO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01NfLO2S7zf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7zO2O2pB1000pB1126Q4WQ1jQ74O2Q4YQ1>Q1<Q7MO2Q1AQ1<Q7iO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efNO2S7{f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ7{O2O2pB1000pB1126Q7OQ7Qf0Q1>fuQ1LO2Q1AfNQ2aO2fufNfip+01Ep+01GO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q19Q12Q1UO1fcQ3?Q2:fzf9O2Q29fzf9O2O2O3Q5QQ10Q1sQ1yf;O2S7|Q10Q1=Q6DQ1>f0g01bXS7}O2O2pB012OS7~Q4<Q10Q1QfbO1O2Q19Q10f;Q1QfbO1O3S80eQ80Q4<Q10Q4aO2Q19Q10f;Q4aO3S81eQ81Q4<Q10p+01AQ1PQ1;fxO1Q1jO2O1S82O2Q19Q10fdQ82O3S83eQ83Q4<Q10Q1PQ1kp+01BQ1;fyO1O1Q1oO2Q1pQ1kp+01BQ1PQ1;fyO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S84O2Q19Q10fdQ84O3S85eQ85Q4AQ1NQ1Of>O1f{O2Q1AQ5eQ3;f{O1O2S86Q4FQ13Q10Q1NQ3;Q1AQ4GQ1Of>O1Q4Hf>O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf>f>Q4<Q10f>O2O<f{Q3;f{O1Q7]O<fqO4Q86Q4AQ1NQ1OQ6vO1S87f}O2Q1AQ6wQ3;f}O1O2S88Q4FQ13Q10Q1NQ3;Q1AQ4GQ87Q4HQ6vO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6vQ6vQ4<Q10Q6vO2O<f}Q3;f}O1Q4<Q10Q3;f}O1O2O<fsO4Q88Q4Nf}O1Q7^Q4Ng01d8S89Q13Q1OfBO1Q1tQ1ZO4S8:O1Q1>Q1<Q3;Q8:O1O2Q4NQ89Q13Q1OfBO1Q2eQ1ZO4S8;O1Q1>Q1<Q3;Q8;O1O2Q4NQ89Q13Q1OfDO1Q1yQ1ZO4S8<O1Q1>Q1<Q3;Q8<O1O2Q4Np+01CO1Q1>Q1<Q3;p+01CO1O2S8=Q4NQ89Q13Q1OfEO1Q2bQ1ZO4S8>O1Q1>Q1<Q3;Q8>O1O2Q4OQ1<Q6]O2S8?Q4QQ1=Q1AQ1<Q6]O2Q19Q10Q4DQ1<Q6]O2S8@Q6]O3O2Q1=Q1>Q6]Q1<O2Q19Q10Q8@Q1<O3O2O2S8AQ4DQ1<Q6|O2S8BQ10Q4OQ1<fHO2S8CQ4QQ1=Q1AQ1<fHO2Q19Q10Q4DQ1<fHO2S8DfHO3O2Q1=Q1>fHQ1<O2Q19Q10Q8DQ1<O3O2O2S8EQ4DQ1<fIO2S8FQ10Q4WQ1jQ7IO2Q4YQ1>Q1<Q7fO2Q1AQ1<Q1xQ1jQ2:p+01OQ1PQ1PfMQ1RO2Q1BQ1DO1O2S8GO2S8HO2S8IO2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01PQ1PQ1PfNQ1RO2Q1BQ1DO1O2S8JO2S8Kf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ8KO2S8LO2pB1000pB1126Q4WQ1jQ7zO2Q4YQ1>Q1<Q2:p+01OfMO2S8MO2Q1AQ1<Q1xQ1jQ2:p+01PfNO2S8NO2S8OO2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01QfOO2S8Pf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ8PO2S8QO2pB1000pB1126Q4WQ1jQ3;Q89Q13Q1OfOO1Q1yQ1ZO4O1O2Q4YQ1>Q1<Q3;Q89Q13Q1OfPO1Q1yQ1ZO4O1S8RO2Q1AQ1<Q1xQ1jQ3;Q89Q13Q1OfQO1Q1yQ1ZO4O1S8SO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ3;Q89Q13Q1OfRO1Q1yQ1ZO4O1S8Tf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ8TO2S8UO2pB1000pB1126Q4WQ1jQ3;Q89Q13Q1OfPO1Q2eQ1ZO4O1O2Q4YQ1>Q1<Q3;Q89Q13Q1OfQO1Q2eQ1ZO4O1S8VO2Q1AQ1<Q1xQ1jQ3;Q89Q13Q1OfRO1Q2eQ1ZO4O1S8WO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ3;Q89Q13Q1OfSO1Q2eQ1ZO4O1S8Xf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ8XO2S8YO2pB1000pB1126p-0Q10Q10Q4fQ4gO1Q12Q4gO1Q66Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ67Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4vQ4tQ4rQ10Q1{O2O4Q4wO7S8ZQ4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ6<Q69O7S8[Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6@Q4zQ4mO1Q4oQ4kQ10O1Q4lQ4mQ4mQ4nQ67Q8ZO7O8O8S8\O8O8Q50Q55pB2127pB2128pB2129pB012:pB012PpB012QS8]p-0Q10Q10Q6DQ1>f1Q1{O2Q1=Q1>Q1BQ1DO1f3O2S8^f4O2Q19Q10f4Q1<O3Q56pB1000S8_Q1=Q1>Q1<f4O2Q1>f4Q1{O2O2pB1000pB1000pB1000pB1000pB112:pB112PpB112QS8`f0Q1>fzQ1LO2fzQ3;Q89Q13Q1OfTO1Q1yQ1ZO4O1S8af?fqp+01Jp+01LO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212Gi2U5cstr4pB212Ui2V5cstr3pB212Vi2W5cstr2pB212Wi2X5cstr1pB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q7|O2Q1>Q7|Q7}O2O2eQ2?f;O1g01dTS8bf;f]O2O6Q1=Q1>Q1<Q2?f;O1O2Q1>Q2?f;O1Q7}O2O2Q5QQ10Q1sQ2ef;O2S8cQ7~Q4<Q10Q1QfcO1O2S8dQ19Q10f<Q1QfcO1O3S8eeQ8eQ4<Q10Q4bO2S8fQ19Q10f<Q4bO3S8geQ8gQ4<Q10p+01BQ1PQ1;fyO1Q1jO2O1S8hO2S8iQ19Q10feQ8hO3S8jeQ8jQ4<Q10Q1PQ1kp+01CQ1;fzO1O1Q1oO2Q1pQ1kp+01CQ1PQ1;fzO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S8kO2S8lQ19Q10feQ8kO3S8meQ8mQ4AQ1NQ1Of?O1f|O2S8nQ1AQ5fQ3;f|O1O2S8oQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of?O1Q4Hf?O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf?f?Q4<Q10f?O2O<S8pf|Q3;f|O1Q7tO<frO4Q8oQ4AQ1NQ1OQ7AO1S8qf~O2S8rQ1AQ7BQ3;f~O1O2S8sQ4FQ13Q10Q1NQ3;Q1AQ4GQ8qQ4HQ7AO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ7AQ7AQ4<Q10Q7AO2O<S8tf~Q3;f~O1Q4<Q10Q3;f~O1O2S8uO<ftO4Q8sQ4Nf~O1Q7uQ4NQ89Q13Q1OfCO1Q1tQ1ZO4S8vO1Q1>Q1<Q3;Q8vO1O2Q4NQ89Q13Q1OfCO1Q2eQ1ZO4S8wO1Q1>Q1<Q3;Q8wO1O2Q4NQ89Q13Q1OfEO1Q1yQ1ZO4S8xO1Q1>Q1<Q3;Q8xO1O2Q4Np+01DO1Q1>Q1<Q3;p+01DO1O2S8yQ4NQ89Q13Q1OfFO1Q2bQ1ZO4S8zO1Q1>Q1<Q3;Q8zO1O2Q4OQ1<Q6|O2Q4QQ1=Q1AQ1<Q6|O2Q19Q10Q8BQ6|O3O2Q1=Q1>Q6|Q1<O2Q19Q10Q8BQ1<O3O2O2Q4DQ1<Q6~O2Q10Q4OQ1<fIO2Q4QQ1=Q1AQ1<fIO2Q19Q10Q8FfIO3O2Q1=Q1>fIQ1<O2Q19Q10Q8FQ1<O3O2O2Q4DQ1<fJO2Q10Q4WQ1jQ7fO2Q4YQ1>Q1<Q8HO2Q1AQ1<Q8LO2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01QQ1PQ1PfOQ1RO2Q1BQ1DO1O2S8{O2S8|f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ8|O2O2pB1000pB1126Q4WQ1jQ8MO2Q4YQ1>Q1<Q8NO2Q1AQ1<Q8QO2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01RfPO2S8}f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ8}O2O2pB1000pB1126Q4WQ1jQ8RO2Q4YQ1>Q1<Q8SO2Q1AQ1<Q8UO2pB1000pB1000Q4\Q4]Q4^Q1jQ3;Q89Q13Q1OfSO1Q1yQ1ZO4O1S8~f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ8~O2O2pB1000pB1126Q4WQ1jQ8VO2Q4YQ1>Q1<Q8WO2Q1AQ1<Q8YO2pB1000pB1000Q4\Q4]Q4^Q1jQ3;Q89Q13Q1OfTO1Q2eQ1ZO4O1S90f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ90O2O2pB1000pB1126Q8]Q8`f0Q1>f{Q1LO2S91f{Q90f@fjp+01Kp+01MO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212UpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q8cO2Q1>Q8cQ7}O2O2eQ2;f;O1g01f4S92f;Q8dQ8eQ8fQ8gQ8iQ8jQ8lQ8mQ4AQ8nQ8oQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of?O1Q5fQ8pf|Q3;f|O1Q7tO<frO4Q8oQ4AQ8rQ8sQ4FQ13Q10Q1NQ3;Q1AQ4GQ8qQ7BQ8tf~Q3;f~O1Q8uO<ftO4Q8sQ4Nf~O1Q7uQ4Np+01AO1Q1>Q1<Q3;p+01AO1O2S93Q4OQ1<Q5nO2Q4QQ1=Q1AQ1<Q5nO2Q19Q10Q4DQ1<Q5nO2S94Q5nO3O2Q1=Q1>Q5nQ1<O2Q19Q10Q94Q1<O3O2O2Q4DQ1<Q5qO2Q10Q4OQ1<fEO2Q4QQ1=Q1AQ1<fEO2Q19Q10Q4DQ1<fEO2S95fEO3O2Q1=Q1>fEQ1<O2Q19Q10Q95Q1<O3O2O2Q4DQ1<fFO2S96Q10Q4WQ1jQ7bO2Q4YQ1>Q1<Q7wO2Q1AQ1<Q1xQ1jQ1sQ1yfJO2S97O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfKO2S98f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ98O2O2pB1000pB1126Q4WQ1jQ72O2Q4YQ1>Q1<Q7IO2Q1AQ1<Q7gO2pB1000pB1000Q4\Q4]Q4^Q1jQ8Hf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q8IO2pB1000pB1126Q4WQ1jQ7yO2Q4YQ1>Q1<Q7zO2Q1AQ1<Q1xQ1jQ8MO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ8Nf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q8OO2pB1000pB1126Q4WQ1jQ7hO2Q4YQ1>Q1<Q7{O2Q1AQ1<Q1xQ1jQ1sQ2efOO2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efPO2S99f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ99O2O2pB1000pB1126p-0Q10Q10Q4fQ4gO1Q12Q4gO1Q66Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ67Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4vg01gTS9:Q4rQ10Q2aO2O4Q4wO7O7S9;Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ8[Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6@Q4zQ4mO1Q9;O8O8O8Q50Q51f0f2Q53Q54O4pB2127pB2128pB2129pB012:pB012PpB012QS9<p-0Q10Q10Q1=Q6DQ1Af0Q2aO2O2Q1=Q57f3O2S9=Q6GQ1=Q7PQ1Af3Q2aO2O2pB1000pB1000pB1000pB112:pB112PpB112QS9>f0Q1>fwQ1LO2fwfPfkp+01Gp+01IO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1>Q1<Q2;f;O1O2Q1>Q2;f;O1Q7}O2O2g01h;Q2?f=O1Q1<O2g01h[S9?Q19Q10Q2?f=O1Q1<O3S9@Q18Q9@O1O2Q9?Q19Q10Q2?f>O1Q1<O3S9AQ18Q9AO1Q4QQ19Q10Q2?f?O1Q1<O3S9BQ1=Q1>Q1<Q1MffQ2Cf?O1O2S9CO2Q1AQ9CQ1xQ1jQ2?f?O1O2O2O2O2f0Q9Bg01i;Q19Q10Q2?f@O1Q1<O3S9DQ1=Q1>Q1<Q1MfgQ2Cf@O1O2S9EO2Q1AQ9EQ1xQ1jQ2?f@O1O2O2O2S9Ff0O3i2Y2E0pB012Yf0O1Q18Q9BO1g01iUS9GQ9DQ9FQ5QQ10Q1sQ1yf@O2S9HQ10Q1AQ1<f0O2S9IpB012Og01ioS9JQ10Q2?f@O1Q10Q18Q19Q10f0Q1<O3S9KO1pB012Of0Q9HQ8bf@fbO2S9LO6Q18Q19Q10Q9HQ1<O3O1Q9JQ10Q2?fAO1Q7~f5Q5gQ8bfAfcO2O6Q1=Q1>Q1<Q5gO2Q1>Q5gQ7}O2O2Q9JQ10Q2?fBO1Q10Q19Q1WQ4;Q1tQ1yQ1OfCO1Q1OQ1PfjQ1vO2O1O4Q1`Q12Q1UO1Q3?f0Q1MfjQ2CfCO1O2S9MO2O2O3pB012OfDQ5hQ8bfBfdO2S9NO6Q19Q1WQ4;Q1tQ1yQ1OfBO1Q1OQ1PfiQ1vO2S9OO1S9PO4Q1`Q12Q1UO1Q3?Q5hQ1MfiQ2CfBO1O2S9QO2O2O3Q4<Q10Q1QfjO1O2Q19Q10fCQ1QfjO1O3S9ReQ9RQ4<Q10Q1SQ1MfjQ1BQ1DO1O2O1S9SO2Q19Q10fCQ9SO3S9TeQ9TQ4<Q10p+01IQ1PQ1;p+01AO1Q1jO2O1S9UO2Q19Q10flQ9UO3S9VeQ9VQ4<Q10Q1PQ1kp+01JQ1;p+01BO1O1Q1oO2Q1pQ1kp+01JQ1PQ1;p+01BO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S9WO2Q19Q10flQ9WO3S9XeQ9XQ4AQ1NQ1OfFO1p+01DO2Q1AQ96Q3;p+01DO1O2S9YQ4FQ13Q10Q1NQ3;Q1AQ4GQ1OfFO1Q4HfFO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfFfFQ4<Q10fFO2O<p+01DQ3;p+01DO1Q4<Q10Q3;p+01DO1O2O<fyO4Q9YQ4AQ1NQ1OQ6|O1S9Zp+01FO2Q1AQ8BQ3;p+01FO1O2S9[Q4FQ13Q10Q1NQ3;Q1AQ4GQ9ZQ4HQ6|O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6|Q6|Q4<Q10Q6|O2O<p+01FQ3;p+01FO1Q4<Q10Q3;p+01FO1O2O<f{O4Q9[Q4Np+01FO1Q1>Q1<Q3;p+01FO1O2Q4NQ89Q13Q1OfJO1Q1tQ1ZO4S9\O1Q1>Q1<Q3;Q9\O1O2Q4NQ89Q13Q1OfJO1Q2eQ1ZO4S9]O1Q1>Q1<Q3;Q9]O1O2Q4NQ89Q13Q1OfLO1Q1yQ1ZO4S9^O1Q1>Q1<Q3;Q9^O1O2Q4Np+01KO1Q1>Q1<Q3;p+01KO1O2Q4NQ89Q13Q1OfMO1Q2bQ1ZO4S9_O1Q1>Q1<Q3;Q9_O1O2Q4OQ1<Q8{O2Q4QQ1=Q1AQ1<Q8{O2Q19Q10Q4DQ1<Q8{O2S9`Q8{O3O2Q1=Q1>Q8{Q1<O2Q19Q10Q9`Q1<O3O2O2Q4DQ1<Q1PQ1PfPQ1RO2Q1BQ1DO1O2S9aO2Q10Q4OQ1<fPO2Q4QQ1=Q1AQ1<fPO2Q19Q10Q4DQ1<fPO2S9bfPO3O2Q1=Q1>fPQ1<O2Q19Q10Q9bQ1<O3O2O2Q4DQ1<fQO2Q10Q4WQ1jQ2:p+01UQ1PQ1PfSQ1RO2Q1BQ1DO1O2S9cO2S9dO2Q4YQ1>Q1<Q2:p+01VQ1PQ1PfTQ1RO2Q1BQ1DO1O2S9eO2S9fO2Q1AQ1<Q1xQ1jQ2:p+01WQ1PQ1PfUQ1RO2Q1BQ1DO1O2S9gO2S9hO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01XQ1PQ1PfVQ1RO2Q1BQ1DO1O2O2S9if1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ9iO2O2pB1000pB1126Q4WQ1jQ2:p+01VfTO2S9jO2Q4YQ1>Q1<Q2:p+01WfUO2S9kO2Q1AQ1<Q1xQ1jQ2:p+01XfVO2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01YfWO2S9lf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ9lO2O2pB1000pB1126Q4WQ1jQ3;Q89Q13Q1OfWO1Q1yQ1ZO4O1S9mO2Q4YQ1>Q1<Q3;Q89Q13Q1OfXO1Q1yQ1ZO4O1S9nO2Q1AQ1<Q1xQ1jQ3;Q89Q13Q1OfYO1Q1yQ1ZO4O1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ3;Q89Q13Q1OfZO1Q1yQ1ZO4O1S9of1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ9oO2S9pO2pB1000pB1126Q4WQ1jQ3;Q89Q13Q1OfXO1Q2eQ1ZO4O1S9qO2Q4YQ1>Q1<Q3;Q89Q13Q1OfYO1Q2eQ1ZO4O1S9rO2Q1AQ1<Q1xQ1jQ3;Q89Q13Q1OfZO1Q2eQ1ZO4O1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ3;Q89Q13Q1Of[O1Q2eQ1ZO4O1S9sf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ9sO2O2pB1000pB1126p-0p-0Q10Q10Q4fQ4gO1Q12Q4gO1Q66Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4~Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6:Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6>Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ6@Q4zQ4mO1Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q9:Q4vO4Q4wO7S9tO8O8O8O8Q50Q55pB2127pB2128pB2129pB012:pB012PpB012QpB012Rp-0p-0Q10Q10Q9KQ56pB1000Q1=Q1>Q1<f1O2f3O2Q1=Q8^f5O2Q8_Q1AQ1<f4O2pB1000pB1000pB1000pB1000pB112:pB112PpB112QpB112Rf0Q1>p+01CQ1LO2Q1>Q3;Q89Q13Q1Of\O1Q1yQ1ZO4O1S9uQ7}O2p+01CQ9ufKfJp+01Rp+01TO8pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212UpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1AQ1<Q5iO2ei2Z4HexLpB212Zi2[3HwLpB212[i2\3HnepB212\Q2?f@O1Q9LO6Q1AQ1<Q2?f@O1O2Q5QQ10Q1sQ1tfAO2Q10Q1=Q1>f0Q9OO2Q1AQ9OQ1Pf0Q1xQ1jQ5hO2S9vO2O2O2pB012Of_Q1PQ2CfAO1Q1vO2S9wg01jMfAfcf0O3O6Q1=Q1>Q9wQ1PfhQ1vO2S9xO2Q1AQ9xQ1PQ9wQ1xQ1jQ5gO2O2O2O2Q5QQ10Q5hQ10Q1=Q1>Q1<Q9MO2Q1AQ9MQ1xQ1jf0O2S9yO2O2pB012OQ4<Q10Q1QfiO1O2Q19Q10fBQ1QfiO1O3S9zeQ9zQ4<Q10Q1SQ1MfiQ1BQ1DO1O2O1S9{O2Q19Q10fBQ9{O3S9|eQ9|Q4<Q10p+01HQ1PQ1;p+01@O1Q1jO2O1S9}O2Q19Q10fkQ9}O3S9~eQ9~Q4<Q10Q1PQ1kp+01IQ1;p+01AO1O1Q1oO2Q1pQ1kp+01IQ1PQ1;p+01AO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S:0O2Q19Q10fkQ:0O3S:1eQ:1Q4AQ1NQ1OfEO1p+01CO2Q1AQ95Q3;p+01CO1O2S:2Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfEO1Q4HfEO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfEfEQ4<Q10fEO2O<p+01CQ3;p+01CO1Q4<Q10Q3;p+01CO1O2O<fxO4Q:2Q4AQ1NQ6^p+01EO2Q1AQ8@Q3;p+01EO1O2S:3Q4FQ13Q10Q1NQ3;Q1AQ4GQ6^Q4HQ6]O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6]Q6]Q4<Q10Q6]O2O<p+01EQ3;p+01EO1Q4<Q10Q3;p+01EO1O2O<fzO4Q:3Q4Np+01EO1Q1>Q1<Q3;p+01EO1O2Q4NQ89Q13Q1OfHO1Q2eQ1ZO4S:4O1Q1>Q1<Q3;Q:4O1O2Q4NQ89Q13Q1OfJO1Q1yQ1ZO4S:5O1Q1>Q1<Q3;Q:5O1O2Q4Np+01IO1Q1>Q1<Q3;p+01IO1O2Q4NQ89Q13Q1OfKO1Q2bQ1ZO4S:6O1Q1>Q1<Q3;Q:6O1O2Q4OQ1<Q8GO2Q4QQ1=Q1AQ1<Q8GO2Q19Q10Q4DQ1<Q8GO2S:7Q8GO3O2Q1=Q1>Q8GQ1<O2Q19Q10Q:7Q1<O3O2O2Q4DQ1<Q8JO2S:8Q10Q4OQ1<fNO2Q4QQ1=Q1AQ1<fNO2Q19Q10Q4DQ1<fNO2S:9fNO3O2Q1=Q1>fNQ1<O2Q19Q10Q:9Q1<O3O2O2Q4DQ1<fOO2Q10Q4WQ1jQ2:p+01SQ1PQ1PfQQ1RO2Q1BQ1DO1O2S::O2S:;O2S:<Q4YQ1>Q1<Q2:p+01TQ1PQ1PfRQ1RO2Q1BQ1DO1O2S:=O2S:>O2Q1AQ1<Q1xQ1jQ9dO2S:?O2pB1000pB1000S:@Q4\Q4]Q4^Q1jQ9ff1O3pB0000pB0126S:AQ4\Q4]Q1>Q1<Q1xQ1jQ9fO2O2pB1000pB1126S:BQ4WQ1jQ2:p+01TfRO2S:CO2S:DQ4YQ1>Q1<Q2:p+01UfSO2S:EO2Q1AQ1<Q1xQ1jQ9jO2S:FO2pB1000pB1000S:GQ4\Q4]Q4^Q1jQ9kf1O3pB0000pB0126S:HQ4\Q4]Q1>Q1<Q1xQ1jQ9kO2O2pB1000pB1126S:IQ4WQ1jQ3;Q89Q13Q1OfUO1Q1yQ1ZO4O1S:JO2Q4YQ1>Q1<Q3;Q89Q13Q1OfVO1Q1yQ1ZO4O1S:KO2Q1AQ1<Q1xQ1jQ9mO2S:LO2pB1000pB1000Q4\Q4]Q4^Q1jQ9nf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ9nO2O2pB1000pB1126Q4WQ1jQ3;Q89Q13Q1OfVO1Q2eQ1ZO4O1S:MO2Q4YQ1>Q1<Q3;Q89Q13Q1OfWO1Q2eQ1ZO4O1S:NO2Q1AQ1<Q1xQ1jQ9qO2S:OO2pB1000pB1000Q4\Q4]Q4^Q1jQ9rf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ9rO2O2pB1000pB1126p-0Q10Q10Q10Q10Q4fQ4gO1Q12Q4gO1Q63Q10Q63Q10Q4hQ10f4O2S:Pf2Q65Q10O1O4f1Q4hQ10f3O2S:QO4Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q6AQ10Q6;Q4rQ10Q1vO2S:RO3S:SQ4tQ6AQ10Q4vQ:RO3S:TO4Q4wO7Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q:TQ9:Q6AQ10Q:SQ4uQ10Q1lQ1DO1O2S:UO3O4Q4wO7O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4sQ4tQ4uQ10Q1EO2S:VO4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nf6O6O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4{Q4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q:VQ4|Q4}O4Q4wO7O6Q4zQ4mO1Q4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q4tg01knS:WQ10Q4vQ6;O3S:XO4Q4wO7Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q:XQ9:Q:UO4Q4wO7O7O8O8O8Q50Q55pB2127pB2128pB2129pB012:pB012Pi2]4__x3pB012]i2^4__x4pB012^pB012Qp-0Q10Q10Q10Q10Q1=Q1>Q1wQ1Pf0Q1vO2S:YO2Q1AQ:YQ1PQ1wf2O2O2O2Q1=Q1>Q1BQ1DO1f4O2f5O2Q19Q10f5Q1<O3Q56pB1000Q1=Q1>Q1<Q1Mf3f4O2S:ZO2Q1AQ:Zf5O2O2pB1000pB1000pB1000pB112:pB112PpB112]pB112^pB112Qf0Q1>p+01AQ1LO2p+01AQ9pQ2CfZO1p+01BfHp+01Pp+01RO8pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q9QO2Q1AQ9QQ9vO2O2eQ2?fBO1Q9NO6i2_7HlrangepB212_i2`3HexpB212`O3pB012\f0O1i2a1ei2b1nn200112400021012a1112bpB2124Q4QQ9@Q1=Q1>Q1<Q1MfdQ2Cf=O1O2S:[O2Q1AQ:[Q1xQ1jQ2?f=O1O2O2O2O2Q9GQ19Q10Q2;f=O1Q1<O3S:\Q1=Q1>Q1<Q1MQ1MfdQ1BQ1DO1O2S:]Q2Ef=O1O2S:^O2Q1AQ:^Q1xQ1jQ2;f=O1O2O2O2S:_Q5QQ10Q1sQ2bf=O2Q10Q1=Q1>f0Q1PQ1MfeQ1BQ1DO1O2S:`Q1BQ1DO1O2S:aO2Q1AQ:aQ1Pf0Q1xQ1jQ1sQ2ef>O2S:bO2S:cO2O2O2pB012OfTQ1PQ2Ef=O1Q1BQ1DO1O2S:dg01lQf=Q4<Q10Q1QfeO1O2Q19Q10f>Q1QfeO1O3Q4<Q10Q1SQ:`O1S:eO2Q19Q10f>Q:eO3Q4<Q10p+01DQ1PQ1;f{O1Q1jO2O1S:fO2Q19Q10fgQ:fO3Q4<Q10Q1PQ1kp+01EQ1;f|O1O1Q1oO2Q1pQ1kp+01EQ1PQ1;f|O1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S:gO2Q19Q10fgQ:gO3Q4AQ1NQ1OfAO1f~O2Q1AQ6xQ3;f~O1O2S:hQ4FQ13Q10Q1NQ3;Q1AQ4GQ1OfAO1Q6xQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfAfAQ4<Q10fAO2O<f~Q3;f~O1Q8uO<ftO4Q:hQ4AQ1NQ5mp+01AO2Q1AQ7vQ3;p+01AO1O2S:iQ4FQ13Q10Q1NQ3;Q1AQ4GQ5mQ7vQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5lQ5lQ4<Q10Q5lO2O<p+01AQ3;p+01AO1Q4<Q10Q3;p+01AO1O2O<fvO4Q:iQ4Np+01AO1Q93Q4Np+01CO1Q8=Q4OQ1<Q5sO2Q4QQ1=Q1AQ1<Q5sO2Q19Q10Q4DQ1<Q5sO2S:jQ5sO3O2Q1=Q1>Q5sQ1<O2Q19Q10Q:jQ1<O3O2O2Q8@Q10Q4OQ1<fGO2Q4QQ1=Q1AQ1<fGO2Q19Q10Q4DQ1<fGO2S:kfGO3O2Q1=Q1>fGQ1<O2Q19Q10Q:kQ1<O3O2O2Q8DQ10Q4WQ1jQ97O2Q4YQ1>Q1<Q98O2Q1AQ1<Q1xQ1jQ1sQ1yfLO2S:lO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfMO2S:mf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ:mO2S:nO2pB1000pB1126Q4WQ1jQ2?fLO1O2Q4YQ1>Q1<Q2?fMO1O2Q1AQ1<Q1xQ1jQ2?fNO1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2?fOO1f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ2?fOO1O2S:oO2pB1000pB1126Q4WQ1jQ8KO2Q4YQ1>Q1<Q8|O2Q1AQ1<Q1xQ1jQ2:p+01RQ9aO2S:pO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ:;f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ:;O2S:qO2pB1000pB1126Q4WQ1jQ8PO2Q4YQ1>Q1<Q8}O2Q1AQ1<Q1xQ1jQ2:p+01SfQO2S:rO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ:Cf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ:CO2S:sO2pB1000pB1126Q4WQ1jQ1sQ2efQO2O2Q4YQ1>Q1<Q1sQ2efRO2S:tO2Q1AQ1<Q1xQ1jQ1sQ2efSO2S:uO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efTO2S:vf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ:vO2S:wO2pB1000pB1126Q9<Q9>f0Q91f{fTfop+01Kp+01MO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212Ci2c7__sat27pB212ci2d7__sat28pB212dpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1>Q:dQ1PQ:]Q1BQ1DO1O2S:xO2Q1AQ:xQ1PQ:dQ1xQ1jQ1sQ2ef=O2O2O2O2O2Q5QQ10Q:bQ10Q1=Q1>Q1<Q1MQ1MffQ1BQ1DO1O2S:yQ2Ef?O1O2S:zO2Q1AQ:zQ9yO2O2pB012OQ4<Q10Q1QffO1O2S:{Q19Q10f?Q1QffO1O3S:|eS:}Q:|Q4<Q10Q1SQ:yO1S:~O2S;0Q19Q10f?Q:~O3S;1eS;2Q;1Q4<Q10p+01EQ1PQ1;f|O1Q1jO2O1S;3O2S;4Q19Q10fhQ;3O3S;5eS;6Q;5Q4<Q10Q1PQ1kp+01FQ1;f}O1O1Q1oO2Q1pQ1kp+01FQ1PQ1;f}O1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S;7O2S;8Q19Q10fhQ;7O3S;9eS;:Q;9Q4AQ1NQ1OfBO1p+01@O2S;;Q1AQ7CQ3;p+01@O1O2S;<Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfBO1Q4HfBO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfBfBQ4<Q10fBO2O<S;=p+01@Q3;p+01@O1Q4<Q10Q3;p+01@O1O2S;>O<fuO4S;?Q;<Q4AQ1NQ5op+01BO2S;@Q1AQ94Q3;p+01BO1O2S;AQ4FQ13Q10Q1NQ3;Q1AQ4GQ5oQ4HQ5nO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5nQ5nQ4<Q10Q5nO2O<S;Bp+01BQ3;p+01BO1Q4<Q10Q3;p+01BO1O2S;CO<fwO4S;DQ;AQ4Np+01BO1Q1>Q1<Q3;p+01BO1O2S;EQ4NQ89Q13Q1OfFO1Q1tQ1ZO4S;FO1Q1>Q1<Q3;Q;FO1O2Q4NQ89Q13Q1OfFO1Q2eQ1ZO4S;GO1Q1>Q1<Q3;Q;GO1O2Q4NQ89Q13Q1OfHO1Q1yQ1ZO4S;HO1Q1>Q1<Q3;Q;HO1O2Q4Np+01GO1Q1>Q1<Q3;p+01GO1O2Q4OQ1<Q71O2Q4QQ1=Q1AQ1<Q71O2Q19Q10Q4DQ1<Q71O2S;IQ71O3O2Q1=Q1>Q71Q1<O2Q19Q10Q;IQ1<O3O2O2Q4DQ1<Q7HO2Q10Q4OQ1<fKO2Q4QQ1=Q1AQ1<fKO2Q19Q10Q4DQ1<fKO2S;JfKO3O2Q1=Q1>fKQ1<O2Q19Q10Q;JQ1<O3O2O2Q4DQ1<fLO2S;KQ10Q4WQ1jQ2?fNO1O2Q4YQ1>Q1<Q2?fOO1O2Q1AQ1<Q1xQ1jQ2?fPO1O2S;LO2pB1000pB1000Q4\Q4]Q4^Q1jQ2?fQO1f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ2?fQO1O2O2pB1000pB1126Q4WQ1jQ:pO2Q4YQ1>Q1<Q:;O2Q1AQ1<Q1xQ1jQ:>O2S;MO2pB1000pB1000Q4\Q4]Q4^Q1jQ9df1O3pB0000pB0126Q4\Q4]Q1>Q1<Q:?O2pB1000pB1126Q4WQ1jQ:rO2Q4YQ1>Q1<Q:CO2Q1AQ1<Q1xQ1jQ:EO2S;NO2pB1000pB1000Q4\Q4]Q4^Q1jQ9jf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q:FO2pB1000pB1126Q4WQ1jQ8aO2Q4YQ1>Q1<Q:JO2Q1AQ1<Q1xQ1jQ:KO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ9mf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q:LO2pB1000pB1126Q4WQ1jQ3;Q89Q13Q1OfUO1Q2eQ1ZO4O1O2Q4YQ1>Q1<Q:MO2Q1AQ1<Q1xQ1jQ:NO2O2pB1000pB1000Q4\Q4]Q4^Q1jQ9qf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q:OO2pB1000pB1126p-0Q10Q10Q10Q4fQ4gO1Q12Q4gO1Q63Q10Q64f1Q:QO4Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q6AQ10Q6;Q4sO3S;OQ4tQ6AQ10Q:WQ10Q4vQ4sO3S;PQ4sO3S;QO4Q4wO7Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q;QQ9:Q6AQ10Q;OQ:UO3O4Q4wO7O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4xQ6=O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4~Q4zQ4mO1Q4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q4tQ:WQ10Q;PQ6;O3S;RO4Q4wO7Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q;RQ9:Q:UO4Q4wO7O7O8O8O8Q50Q55pB2127pB2128pB2129pB012:pB012PpB012]pB012Qp-0Q10Q10Q10Q1=Q1>Q1Pf1Q1BQ1DO1O2S;SQ1PQ1Mf0Q1BQ1DO1O2Q1BQ1DO1O2S;TO2Q1AQ;TQ1PQ;Sf2O2O2O2Q1=Q1>Q1BQ1DO1f1O2f4O2Q19Q10f2Q1<O3S;UQ56pB1000Q1=Q1>Q1<Q1MQ2<f4O2S;VO2Q1AQ;Vf5O2O2pB1000pB1000pB1000pB112:pB112PpB112]pB112Qf0Q1>p+01@Q1LO2Q:OQ2EfXO1p+01@fJp+01Op+01QO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212DpB212EpB212FpB212GpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q1MQ:`Q2Ef>O1O2S;WO2Q1AQ;WQ:cO2O2eQ2;f>O1Q92f>Q:{Q:|Q;0Q;1Q;4Q;5Q;8Q;9Q4AQ;;Q;<Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfBO1Q7CQ;=p+01@Q3;p+01@O1Q;>O<fuO4Q;<Q4AQ;@Q;AQ4FQ13Q10Q1NQ3;Q1AQ4GQ5oQ94Q;Bp+01BQ3;p+01BO1Q;CO<fwO4Q;AQ4Np+01BO1Q;EQ4Np+01DO1Q8yQ8?Q8AQ8BQ10Q8CQ8EQ8FQ10Q4WQ1jQ98O2S;XQ4YQ1>Q1<Q:lO2Q1AQ1<Q:nO2pB1000pB1000S;YQ4\Q4]Q4^Q1jQ1sQ1yfNO2S;Zf1O3pB0000pB0126S;[Q4\Q4]Q1>Q1<Q1xQ1jQ;ZO2O2pB1000pB1126S;\Q4WQ1jQ2?fMO1O2S;]Q4YQ1>Q1<Q2?fNO1O2Q1AQ1<Q:oO2pB1000pB1000S;^Q4\Q4]Q4^Q1jQ2?fPO1f1O3pB0000pB0126S;_Q4\Q4]Q1>Q1<Q;LO2pB1000pB1126S;`Q4WQ1jQ8|O2Q4YQ1>Q1<Q:pO2Q1AQ1<Q:qO2pB1000pB1000Q4\Q4]Q4^Q1jQ:>f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q;MO2pB1000pB1126Q4WQ1jQ8}O2Q4YQ1>Q1<Q:rO2Q1AQ1<Q:sO2pB1000pB1000Q4\Q4]Q4^Q1jQ:Ef1O3pB0000pB0126Q4\Q4]Q1>Q1<Q;NO2pB1000pB1126Q4WQ1jQ:tO2Q4YQ1>Q1<Q:uO2Q1AQ1<Q:wO2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efUO2S;af1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ;aO2O2pB1000pB1126Q9<Q9>f0Q1>f|Q1LO2f|fUfpp+01Lp+01NO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6i2e7HdrangepB212eO3Q4QQ:\Q:_O2g01n2S;bQ29p+01AQ6XO2S;cQ2:p+01AQ6XO2S;dQ17fzO1fwQ:}Q:|Q;2Q;1Q;6Q;5Q;:Q;9Q;?Q;<Q;DQ;AQ4Np+01BO1Q;EQ4Np+01DO1Q8yQ8?Q8AQ8BQ10Q8CQ8EQ8FQ10Q;XQ;YQ;[Q;\Q;]Q;^Q;_Q;`Q4WQ1jQ2;fNO1O2Q4YQ1>Q1<Q2;fOO1O2Q1AQ1<Q1xQ1jQ2;fPO1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2;fQO1f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ2;fQO1O2O2pB1000pB1126Q:<Q:@Q:AQ:BQ:DQ:GQ:HQ:IQ4WQ1jQ:vO2Q4YQ1>Q1<Q;aO2Q1AQ1<Q1xQ1jQ1sQ2efVO2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efWO2S;ef1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ;eO2O2pB1000pB1126p-0Q10Q10Q4fQ4gO1Q12Q4gO1Q66Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ9tQ8ZO7Q4zQ4mO1Q8\O8Q50Q55pB2127pB2128pB2129pB012:pB012PpB012QS;fp-0Q10Q10Q1=Q9IQ1>f0Q1{O2O2Q9=Q6GQ1=Q7PQ1>f3Q1{O2O2pB1000pB1000pB1000pB112:pB112PpB112QS;gf0Q1>f~Q1LO2f~Q2:p+01ZQ1PQ1PfXQ1RO2Q1BQ1DO1O2S;hO2fRp+01Np+01PO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212di2f7__sat29pB212fi2g7__sat30pB212gpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q;dO2Q1>Q;dQ7}O2O2ef8O6Q1=Q19Q12Q1UO1Q1bQ28Q;cQ;dQ17fzO1O3S;iO1Q1fQ1UQ1bQ17fzO1O1Q3?Q;dQ;cO2O3O3Q16Q;iO1O2Q1=Q19Q12Q1UO1Q1bQ28Q29p+01BQ6vO2S;jQ2:p+01BQ6vO2S;kQ17f{O1O3S;lO1Q1fQ1UQ1bQ17f{O1O1Q3?Q;kQ;jO2O3O3Q16Q;lO1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;f}O1Q1vO2S;mp+01EO2Q23Q24Q;mQ1UQ25Q26Q2;fAO1Q1<O2Q28Q29p+01CfAO2Q2:p+01CfAO2Q1UQ25Q26Q2?fBO1Q1<O2Q28Q29p+01DQ7_O2S;nQ2:p+01DQ7_O2S;oQ17f}O1O3S;pQ28Q9QQ2?fBO1Q;pO3n0100000020000O3S;qQ28Q1MQ1MfhQ1BQ1DO1O2Q2EfAO1O2Q2;fAO1Q;qO3n0100000020101O2S;rO1Q2GQ;rO1n0100000020101f0f0n0112300021012410124O1S;sO1Q1fQ1UQ1bQ17f}O1O1S;tf0O3O3Q1=Q1gp+01Bp+01AQ2KQ9PQ1OfhO1O2f0O4Q16Q;sO1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ;pO1Q1fQ1UQ;tQ3?Q;oQ;nO2O3O3Q16Q28Q29p+01EQ5lO2Q2:p+01EQ5lO2Q17f~O1O3O1g01o]S;uQ1MfkQ2CfDO1O2S;vQ2?fDO1Q28Q29p+01FQ5nO2Q2:p+01FQ5nO2Q17p+01@O1O3S;wf0f8f6O6Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2?fDO1Q1<O2Q;wQ28Q;vQ2?fDO1Q;wO3n0100000020000S;xO1Q1fQ1UQ1bQ;wO1Q3?Q2?fDO1Q;vO2O3O3Q16Q;xO1O2Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2?fEO1Q1<O2Q28Q29p+01GQ5qO2Q2:p+01GQ5qO2Q17p+01AO1O3S;yQ28Q1MflQ2CfEO1O2S;zQ2?fEO1Q;yO3n0100000020000S;{O1Q1fQ1UQ1bQ;yO1Q3?Q2?fEO1Q;zO2O3O3Q16Q;{O1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01CO1Q1vO2S;|p+01JO2Q23Q24Q;|Q1UQ25Q26Q2;fFO1Q1<O2Q28Q29p+01HfFO2Q2:p+01HfFO2Q1UQ25Q26Q2?fGO1Q1<O2Q28Q29p+01IQ6]O2Q6{Q17p+01CO1O3S;}Q28Q1MfnQ2CfGO1O2S;~Q2?fGO1Q;}O3n0100000020000S<0O3S<1Q28Q1MQ1MfmQ1BQ1DO1O2Q2EfFO1O2Q2;fFO1Q<1O3n0100000020101O2S<2O1Q2GQ<2O1n0100000020101f0f0n0112300021012410124O1S<3O1Q1fQ1UQ1bQ17p+01CO1O1f0O3O3Q1=Q1gp+01Gp+01FQ2KQ1OQ1PfnQ1vO2O1Q1OfmO1O2f0O4Q16Q<3O1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ<0O1Q1fQ1UQ1bQ;}O1Q3?Q2?fGO1Q;~O2O3O3Q16Q1UQ25Q26Q2?fHO1Q1<O2Q28Q29p+01JQ6|O2Q6}Q17p+01DO1O3S<4Q28Q1MfoQ2CfHO1O2Q2?fHO1Q<4O3n0100000020000O1Q;bQ29p+01JfHO2S<5Q2:p+01JfHO2S<6Q1UQ25Q26Q2?fIO1Q1<O2Q28Q29p+01KQ6~O2Q70Q17p+01EO1O3S<7Q28Q1MfpQ2CfIO1O2Q2?fIO1Q<7O3n0100000020000S<8f0Q4<Q10Q1QfpO1O2Q19Q10fIQ1QfpO1O3S<9eQ<9Q4<Q10Q1SQ1MfpQ1BQ1DO1O2O1S<:O2Q19Q10fIQ<:O3S<;eQ<;Q4<Q10p+01OQ1PQ1;p+01GO1Q1jO2O1S<<O2Q19Q10frQ<<O3S<=eQ<=Q4<Q10Q1PQ1kp+01PQ1;p+01HO1O1Q1oO2Q1pQ1kp+01PQ1PQ1;p+01HO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S<>O2Q19Q10frQ<>O3S<?eQ<?Q4AQ1NQ1OfLO1p+01JO2Q1AQ;KQ3;p+01JO1O2S<@Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfLO1Q4HfLO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfLfLQ4<Q10fLO2O<p+01JQ3;p+01JO1Q4<Q10Q3;p+01JO1O2O<p+01@O4Q<@Q4AQ1NQ1OQ8JO1S<Ap+01LO2Q1AQ:8Q3;p+01LO1O2S<BQ4FQ13Q10Q1NQ3;Q1AQ4GQ<AQ4HQ8JO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ8JQ8JQ4<Q10Q8JO2O<p+01LQ3;p+01LO1Q4<Q10Q3;p+01LO1O2O<p+01BO4Q<BQ4Np+01LO1Q1>Q1<Q3;p+01LO1O2Q4Np+01NO1Q1>Q1<Q3;p+01NO1O2Q4OQ1<Q::O2Q4QQ1=Q1AQ1<Q::O2Q19Q10Q4DQ1<Q::O2S<CQ::O3O2Q1=Q1>Q::Q1<O2Q19Q10Q<CQ1<O3O2O2Q4DQ1<Q:=O2Q10Q4OQ1<fRO2Q4QQ1=Q1AQ1<fRO2Q19Q10Q4DQ1<fRO2S<DfRO3O2Q1=Q1>fRQ1<O2Q19Q10Q<DQ1<O3O2O2Q4DQ1<fSO2Q10Q4WQ1jQ1sQ1yfUO2O2Q4YQ1>Q1<Q1sQ1yfVO2O2Q1AQ1<Q1xQ1jQ1sQ1yfWO2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yfXO2S<Ef1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ<EO2O2pB1000pB1126Q4WQ1jQ2?fWO1O2Q4YQ1>Q1<Q2?fXO1O2Q1AQ1<Q1xQ1jQ2?fYO1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2?fZO1f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ2?fZO1O2O2pB1000pB1126Q4WQ1jQ2;fXO1O2Q4YQ1>Q1<Q2;fYO1O2Q1AQ1<Q1xQ1jQ2;fZO1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2;f[O1f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ2;f[O1O2O2pB1000pB1126Q4WQ1jQ2:p+01]Q1PQ1Pf[Q1RO2Q1BQ1DO1O2O2O2Q4YQ1>Q1<Q2:p+01^Q1PQ1Pf\Q1RO2Q1BQ1DO1O2O2O2Q1AQ1<Q1xQ1jQ2:p+01_Q1PQ1Pf]Q1RO2Q1BQ1DO1O2O2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01`Q1PQ1Pf^Q1RO2Q1BQ1DO1O2O2S<Ff1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ<FO2O2pB1000pB1126Q4WQ1jQ2:p+01^f\O2O2Q4YQ1>Q1<Q2:p+01_f]O2O2Q1AQ1<Q1xQ1jQ2:p+01`f^O2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01af_O2S<Gf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ<GO2O2pB1000pB1126Q4WQ1jQ1sQ2ef^O2O2Q4YQ1>Q1<Q1sQ2ef_O2O2Q1AQ1<Q1xQ1jQ1sQ2ef`O2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efaO2S<Hf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ<HO2O2pB1000pB1126Q;fQ;gf0Q1>p+01IQ1LO2p+01IQ2:p+01cfaO2fYp+01Xp+01ZO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212fpB212gpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q<6O2Q1>Q<6Q7}O2O2ef?O6Q1=Q19Q12Q1UO1Q1bQ28Q<5Q<6Q<8O3S<IO1Q1fQ1UQ1bQ<8O1Q3?Q<6Q<5O2O3O3Q16Q<IO1O2Q1=Q19Q12Q1UO1Q1bQ28Q29p+01KfIO2S<JQ7xQ1UQ25Q26Q2?fJO1Q1<O2Q28Q29p+01LQ71O2Q72Q17p+01FO1O3S<KQ28Q1MfqQ2CfJO1O2Q2?fJO1Q<KO3n0100000020000S<LO3S<MO1Q1fQ1UQ1bQ<LO1Q3?Q7xQ<JO2O3O3Q16Q<MO1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01HO1Q1vO2S<Np+01OO2Q23Q24Q<NQ1UQ25Q26Q2;fKO1Q1<O2Q28Q29p+01MfKO2S<OQ7yQ1UQ25Q26Q2?fLO1Q1<O2Q28Q29p+01NQ7eO2Q7fQ17p+01HO1O3S<PQ28Q1MfsQ2CfLO1O2Q2?fLO1Q<PO3n0100000020000S<QO3S<RQ28Q1MQ1MfrQ1BQ1DO1O2Q2EfKO1O2Q2;fKO1Q<RO3n0100000020101O2S<SO1Q2GQ<SO1n0100000020101f0f0n0112300021012410124O1S<TO1Q1fQ1UQ1bQ17p+01HO1O1f0O3O3Q1=Q1gp+01Lp+01KQ2KQ1OQ1PfsQ1vO2O1Q1OfrO1O2f0O4Q16Q<TO1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ<RO1Q1fQ1UQ1bQ<QO1Q3?Q7yQ<OO2O3O3Q16Q28Q29p+01NfLO2Q7zQ1UQ25Q26Q2?fMO1Q1<O2Q28Q29p+01OQ8GO2Q8HQ17p+01IO1O3S<UQ28Q1MftQ2CfMO1O2Q2?fMO1Q<UO3n0100000020000O3O1Q;uQ1MQ1MftQ1BQ1DO1O2Q2EfMO1O2S<VQ2;fMO1Q28Q29p+01OfMO2Q8MQ1UQ25Q26Q2?fNO1Q1<O2Q28Q29p+01PQ8JO2Q8KQ17p+01JO1O3S<WQ28Q1MfuQ2CfNO1O2Q2?fNO1Q<WO3n0100000020000O3S<Xf0fAf?O6Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2;fMO1Q1<O2Q<XQ28Q<VQ2;fMO1Q<XO3n0100000020101S<YO1Q1fQ1UQ1bQ<XO1Q3?Q2;fMO1Q<VO2O3O3Q16Q<YO1O2Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2;fNO1Q1<O2Q28Q29p+01PfNO2Q8NQ1UQ25Q26Q2?fOO1Q1<O2Q28Q29p+01QQ8{O2Q8|Q17p+01KO1O3S<ZQ28Q1MfvQ2CfOO1O2Q2?fOO1Q<ZO3n0100000020000O3S<[Q28Q1MQ1MfuQ1BQ1DO1O2Q2EfNO1O2S<\Q2;fNO1Q<[O3n0100000020101S<]O1Q1fQ1UQ1bQ<[O1Q3?Q2;fNO1Q<\O2O3O3Q16Q<]O1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01MO1Q1vO2S<^p+01TO2Q23Q24Q<^Q1UQ25Q26Q2;fPO1Q1<O2Q28Q29p+01RfPO2Q8}Q1UQ25Q26Q2?fQO1Q1<O2Q28Q29p+01SQ::O2Q:;Q17p+01MO1O3S<_Q28Q1MfxQ2CfQO1O2Q2?fQO1Q<_O3n0100000020000O3S<`Q28Q1MQ1MfwQ1BQ1DO1O2Q2EfPO1O2S<aQ2;fPO1Q<`O3n0100000020101S<bO2S<cO1Q2GQ<cO1n0100000020101f0f0n0112300021012410124O1S<dO1Q1fQ1UQ1bQ17p+01MO1O1f0O3O3Q1=Q1gp+01Qp+01PQ2KQ1OQ1PfxQ1vO2O1Q1OfwO1O2f0O4Q16Q<dO1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ<bO1Q1fQ1UQ1bQ<`O1Q3?Q2;fPO1Q<aO2O3O3Q16Q1UQ25Q26Q2;fQO1Q1<O2Q28Q29p+01SfQO2Q:rQ1UQ25Q26Q2?fRO1Q1<O2Q28Q29p+01TQ:=O2Q:>Q17p+01NO1O3S<eQ28Q1MfyQ2CfRO1O2Q2?fRO1Q<eO3n0100000020000O3S<fQ28Q1MQ1MfxQ1BQ1DO1O2Q2EfQO1O2Q2;fQO1Q<fO3n0100000020101O1g021DS<gQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01PO1Q1vO2S<hp+01WO2Q23Q24Q<hQ1UQ25Q26Q2;fSO1Q1<O2Q28Q29p+01UfSO2S<iQ:EQ1UQ25Q26Q2?fTO1Q1<O2Q28Q29p+01VQ9eO2S<jQ9fQ17p+01PO1O3S<kQ28Q1Mf{Q2CfTO1O2S<lQ2?fTO1Q<kO3n0100000020000S<mO3S<nQ28Q1MQ1MfzQ1BQ1DO1O2S<oQ2EfSO1O2S<pQ2;fSO1Q<nO3n0100000020101S<qO2S<rO1Q2GQ<rO1n0100000020101f0f0n0112300021012410124O1S<sO1Q1fQ1UQ1bQ17p+01PO1O1S<tf0O3O3Q1=Q1gp+01Tp+01SQ2KQ1OQ1Pf{Q1vO2O1S<uQ1OfzO1O2S<vf0O4Q16Q<sO1O2O2pB0122Q1fQ1Up+01BQ1fQ1UQ3?Q2?fSO1Q1MfzQ2CfSO1O2S<wO2Q1fQ1Uf|Q3?Q2;fRO1Q1MQ1MfyQ1BQ1DO1O2Q2EfRO1O2S<xO2O3O3O3S<yQ58Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01OO1Q1vO2S<zp+01VO2S<{Q23Q24Q<zQ1UQ25Q26Q2;fRO1Q1<O2Q28Q29p+01TfRO2Q:CQ1UQ25Q26Q2?fSO1Q1<O2Q28Q29p+01UQ9cO2Q9dQ17p+01OO1O3S<|Q28Q<wQ2?fSO1Q<|O3n0100000020000O3S<}Q28Q<xQ2;fRO1Q<}O3n0100000020101O2S<~O1Q2GQ<~O1n0100000020101f0f0n0112300021012410124O1S=0O1Q1fQ1UQ1bQ17p+01OO1O1Q<yO3O3Q1=Q1gp+01Sp+01RQ2KQ1OQ1PfzQ1vO2O1Q1OfyO1O2S=1Q<yO4S=2Q16Q=0O1S=3O2Q<{Q1UQ1UQ19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20f0Q23Q24Q1PQ1;p+01QO1Q1vO2Q1UQ25Q26Q2;fTO1Q1<O2Q28Q29p+01VfTO2S=4Q9jQ1UQ25Q26Q2?fUO1Q1<O2Q28Q29p+01WQ9gO2S=5Q9hQ17p+01QO1O3S=6Q28Q1Mf|Q2CfUO1O2S=7Q2?fUO1Q=6O3n0100000020000O3S=8Q28Q1MQ1Mf{Q1BQ1DO1O2Q2EfTO1O2S=9Q2;fTO1Q=8O3n0100000020101O2S=:O1Q2GQ=:O1n0100000020101f0f0n0112300021012410124O1S=;O1Q1fQ1UQ1bQ17p+01QO1O1S=<Q1fQ1Up+01DQ1fQ1UQ3?Q2?fUO1Q=7O2S==Q1fQ1Uf~Q3?Q2;fTO1Q=9O2S=>O3O3S=?O3S=@O3S=AO3f0Q9JQ12Q1UO1Q1fQ1UQ1bQ<nO1S=BQ3?Q2;fSO1Q<pO2S=CO3Q12Q1UO1Q19Q12Q1UO1f0Q=AO3i2h1lpB012hQ9JQ12Q1UO1Q1fQ1UQ1bQ<mO1S=DQ3?Q:EQ<iO2S=EO3Q12Q1UO1Q19Q12Q1UO1Q1fQ1Uf0Q=>O3S=FQ=AO3pB012hQ9JQ12Q1UO1Q1fQ1UQ1bQ<kO1S=GQ3?Q2?fTO1Q<lO2S=HO3Q12Q1UO1Q19Q12Q1UO1Q1fQ1UQ1fQ1Uf0Q3?Q9jQ=4O2S=IO3Q=>O3Q=AO3pB012hQ9JQ12Q1UO1Q1fQ1UQ<tQ3?Q9fQ<jO2S=JO3S=KQ12Q1UO1Q19Q12Q1UO1Q1fQ1UQ1fQ1UQ1fQ1Uf0Q==O3Q=IO3Q=>O3Q=AO3pB012hQ9JQ12Q1UO1Q=JQ12Q1UO1Q19Q12Q1UO1Q1fQ1UQ1fQ1UQ1fQ1UQ1fQ1UQ=<Q3?Q9hQ=5O2S=LO3Q==O3Q=IO3Q=>O3S=MQ1fQ1UQ=<Q1fQ1Uf0Q=?O3O3O3i2i3cwlpB012iQ9JQ12Q1UO1Q=EQ12Q1UO1Q19Q12Q1UO1Q=MQ1fQ1UQ=<Q1fQ1UQ=LQ1fQ1UQ==Q=FO3O3O3O3i2j3cwdpB012jQ5QQ12Q1UO1Q1fQ1UQ1fQ1UQ=KQ=HO3S=NQ1fQ1UQ=EQ=CO3S=OO3S=PQ12Q1UO1Q19Q12Q1UO1f0Q1fQ1UQ=<Q1fQ1UQ=LQ1fQ1UQ==Q1fQ1UQ=IQ=>O3O3O3O3O3pB012hS=QQ5QQ12Q1UO1Q1fQ1UQ=KQ1fQ1UQ=HQ=OO3S=RO3S=SQ=QQ5QQ12Q1UO1Q1fQ1UQ<tQ1fQ1UQ=JQ=RO3O3S=TQ=QQ4<Q12Q1UO1Q=TO2Q=Sg021^S=UQ1UQ<tQ=JQ=RO4O6Q=PQ=UQ1UQ=KQ=HQ=OO4O6Q1fQ1UQ1fQ1UQ=NQ=EO3Q=CO3Q=UQ1UQ=NQ=EQ=CO4O6f}fIO6p+01CfLO6Q=GfAO6Q=Df<O6Q=Bf7O6Q1bQ<qO1f2O6Q19Q12Q1UO1Q1bQ17Q<rO1S=VO1Q1fQ1UQ<tQ1fQ1Up+01CQ1fQ1UQ=HQ1fQ1Uf}Q=CO3O3O3S=WO3O3eS=XQ=Xi2k1bn0112k01020101pB212kQ58Q=2Q=3Q<gQ13Q13Q1TQ13Q13Q19Q1Wg022<S=Yp+01Up+01Tf1f0Q2KQ1OQ1Pf|Q1vO2O1Q1Of{O1O2O5Q1`Q12Q1UO1Q=@O2S=ZO3i2l2dipB012lO2i2m2lipB012mQ1OfSO1Q<gQ13Q13Q19Q1WQ=Yp+01Tp+01SQ1OfTO1f0Q<vO5Q1`Q12Q1UO1Q=WO2S=[O3pB012lQ1OfRO1Q4<Q10Q1QfzO1O2Q19Q10fSQ1QfzO1O3S=\eQ=\Q4<Q10Q1SQ<oO1S=]O2Q19Q10fSQ=]O3S=^eQ=^Q4<Q10p+01YQ1PQ1;p+01QO1Q1jO2O1S=_O2Q19Q10f|Q=_O3S=`eQ=`Q4<Q10Q1PQ1kp+01ZQ1;p+01RO1O1Q1oO2Q1pQ1kp+01ZQ1PQ1;p+01RO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S=aO2Q19Q10f|Q=aO3S=beQ=bg023[Q19Q13Q1OQ1PQ1PfWQ1JO2Q1BQ1DO1O2S=cO1S=dg024FS=eQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S=fQ1OfWO1O2S=gO3Q19Q10Q4DQ1<Q=cO2S=hQ1PQ1BQ1lQ1HO1O1S=iQ4DQ1<fWO2S=jO2S=kO3Q4FQ13Q10Q19Q13O1Q3;Q19Q10O1Q13Q13g024]Q19Q10Q3;f1O1Q3;f0O1O3Q19Q13f1f0O3g025:f1f0O2O3i2n1ypB012npB0125Q=dQ=hQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ=cQ=cQ4<Q10Q=cO2O<Q=gQ=kg025]Q13Q13Q13Q10Q10Q10g026CQ3;Q3;Q3;Q1Pg026cQ=fQ=iQ4<Q10Q=iO2Q1OfWO1Q=jQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfWfWQ4<Q10fWO2O<OBO<Q4AQ1NQ1OfVO1p+01TO2Q1AQ4DQ1<fVO2Q3;p+01TO1O2S=lQ4FQ13Q10Q1NQ3;Q1AQ4GQ1OfVO1Q4HfVO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfVfVQ4<Q10fVO2O<p+01TQ3;p+01TO1Q4<Q10Q3;p+01TO1O2O<p+01JO4Q=lQ4AQ1NQ1OQ;hO1S=mp+01VO2Q1AQ4DQ1<Q;hO2Q3;p+01VO1O2S=nQ4FQ13Q10Q1NQ3;Q1AQ4GQ=mQ4HQ;hO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ;hQ;hQ4<Q10Q;hO2O<p+01VQ3;p+01VO1Q4<Q10Q3;p+01VO1O2O<p+01LO4Q=nQ4Np+01VO1Q1>Q1<Q3;p+01VO1O2Q4Np+01XO1Q1>Q1<Q3;p+01XO1O2Q4OQ1<f[O2Q4QQ1=Q1AQ1<f[O2Q19Q10Q4DQ1<f[O2S=of[O3O2Q1=Q1>f[Q1<O2Q19Q10Q=oQ1<O3O2O2Q4DQ1<f\O2Q10Q4OQ1<Q1PQ1Pf]Q1JO2Q1BQ1DO1O2S=pO2Q4QQ1=Q1AQ1<Q=pO2Q19Q10Q4DQ1<Q=pO2S=qQ=pO3O2Q1=Q1>Q=pQ1<O2Q19Q10Q=qQ1<O3O2O2Q4DQ1<Q1PQ1Pf^Q1JO2Q1BQ1DO1O2O2Q10Q4OQ1<Q1PQ1Pf_Q1RO2Q1BQ1DO1O2S=rO2Q4QQ1=Q1AQ1<Q=rO2Q19Q10Q4DQ1<Q=rO2S=sQ=rO3O2Q1=Q1>Q=rQ1<O2Q19Q10Q=sQ1<O3O2O2Q4DQ1<Q1PQ1Pf`Q1RO2Q1BQ1DO1O2O2Q10Q4OQ1<f`O2Q4QQ1=Q1AQ1<f`O2Q19Q10Q4DQ1<f`O2S=tf`O3O2Q1=Q1>f`Q1<O2Q19Q10Q=tQ1<O3O2O2Q4DQ1<faO2Q10Q4WQ1jQ1sQ1yfcO2O2Q4YQ1>Q1<Q1sQ1yfdO2O2Q1AQ1<Q1xQ1jQ1sQ1yfeO2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ1yffO2S=uf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ=uO2O2pB1000pB1126Q4WQ1jQ2?feO1O2Q4YQ1>Q1<Q2?ffO1O2Q1AQ1<Q1xQ1jQ2?fgO1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2?fhO1f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ2?fhO1O2O2pB1000pB1126Q4WQ1jQ2;ffO1O2Q4YQ1>Q1<Q2;fgO1O2Q1AQ1<Q1xQ1jQ2;fhO1O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2;fiO1f1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ2;fiO1O2O2pB1000pB1126Q4WQ1jQ2:p+01kQ1PQ1PfiQ1RO2Q1BQ1DO1O2O2O2Q4YQ1>Q1<Q2:p+01lQ1PQ1PfjQ1RO2Q1BQ1DO1O2O2O2Q1AQ1<Q1xQ1jQ2:p+01mQ1PQ1PfkQ1RO2Q1BQ1DO1O2O2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01nQ1PQ1PflQ1RO2Q1BQ1DO1O2O2S=vf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ=vO2O2pB1000pB1126Q4WQ1jQ2:p+01lfjO2O2Q4YQ1>Q1<Q2:p+01mfkO2O2Q1AQ1<Q1xQ1jQ2:p+01nflO2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ2:p+01ofmO2S=wf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ=wO2O2pB1000pB1126Q4WQ1jQ1sQ2eflO2O2Q4YQ1>Q1<Q1sQ2efmO2O2Q1AQ1<Q1xQ1jQ1sQ2efnO2O2O2pB1000pB1000Q4\Q4]Q4^Q1jQ1sQ2efoO2S=xf1O3pB0000pB0126Q4\Q4]Q1>Q1<Q1xQ1jQ=xO2O2pB1000pB1126p-0p-0p-0p-0p-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10g027FS=yQ4gg027fS=zg028RS={Q10g029;S=|Q10g029dQ10g02:EQ1DO1O2S=}g02:cS=~Q10Q1]O2S>0O3Q={Q10Q=~Q10Q1\O2S>1Q=~Q10Q1ZO2S>2O3O3g02;LS>3O2Q=yQ4gQ=zQ={Q10Q>0Q={Q10Q=|Q10Q=}Q>1O3Q>2O3O3S>4Q>3O2Q=yQ4gQ=zQ={Q10Q=~Q10Q1^O2S>5Q>4O3Q>3O2Q=yQ4gQ=zQ={Q10Q=|Q10Q=}Q>5O3Q={Q10Q>1Q={Q10Q=~Q10Q1[O2Q>2O3O3O3Q>3O2Q4fQ4gO1O3O3O3O3Q12Q4gO1Q63Q10Q63Q10Q63Q10Q63Q10Q4hQ10f6O2f8Q65Q10O1O4f8Q65Q10O1O4f2Q65Q10O1O4f1Q63Q10Q63Q10Q:Pf8Q63Q10Q4hQ10f8O2f5Q65Q10O1O4O4f3Q63Q10Q63Q10Q4hQ10f7O2f8Q65Q10O1O4f8Q65Q10O1O4O4O4Q4iQ10O1Q4jQ4kQ10O1Q4lQ4mQ4mQ4ng02<8S>6Q4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ68Q4kQ10O1Q4lQ4mQ4mQ4nf:O6Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4vQ4|Q6AQ10Q6AQ10Q4uQ10Q1lQ1EO1S>7O2S>8Q6BO3Q4sO3S>9O4Q4wO7O7Q4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q>9Q4tQ4}O4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nf;O6O7O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ>6Q4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ68Q4kQ10O1Q4lQ4mQ4mQ4nf<O6Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q6;Q4|Q>8O4Q4wO7O7Q4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q>8Q4tQ4}O4Q4wO7Q6?O7O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q4tQ4uQ10Q1lQ1CQ1lQ1CQ1DO1O1O1O1O2O4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nf=O6O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q4tQ4uQ10Q1lQ>7O1O2O4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nf>O6O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q9:Q4uQ10Q1GO2O4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nf?O6O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q9:Q4uQ10Q1lQ1CQ1lQ1DO1O1O1O2O4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nf@O6O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4}Q4tQ>8O4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nfAO6O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4oQ4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4sQ4tQ:UO4Q4wO7Q68Q4kQ10O1Q4lQ4mQ4mQ4nfBO6O7Q4zQ4mO1Q4jQ4kQ10O1Q4lQ4mQ4mQ4nQ4{Q4kQ10O1Q4lQ4mQ4mQ4nQ4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q:UQ4|Q4}O4Q4wO7O6Q4zQ4mO1Q4pQ4kQ10O1Q4lQ4mQ4mQ4nQ4qQ10Q4vQ4|Q6AQ10Q4rQ10Q=iO2Q6;O3O4Q4wO7O8O8O8O8O8O8O8O8O8Q50Q55pB2127pB2128pB2129pB012:pB012PpB012]pB012^i2o4__x5pB012oi2p4__x6pB012pi2q4__x7pB012qi2r4__x8pB012rpB012QpB012Ri2s4__p3pB012si2t4__p4pB012ti2u4__p5pB012ui2v4__p6pB012vi2w4__p7pB012wi2x4__p8pB012xi2y4__p9pB012yp-0p-0p-0p-0p-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q4QQ1=f8Q19Q10f0Q6HO3O2Q1=Q1>Q6HQ1<O2f9O2O2Q4QQ1=f;Q19Q10f2f4O3O2Q1=Q1>f4Q1<O2Q;UO2O2Q1=Q1>Q1<f9O2S>:f=O2Q1=Q>:f?O2Q1=Q1AQ1<f9O2S>;fAO2Q1=Q>;fCO2Q1=Q>:fEO2Q1=Q1>Q1BQ1DO1f9O2fGO2Q19Q10f:Q1<O3Q56pB1000Q19Q10f9Q1PQ=if:O2O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112:pB112PpB112]pB112^pB112opB112ppB112qpB112rpB112QpB112RpB112spB112tpB112upB112vpB112wpB112xpB112yf0Q1>p+01WQ1LO2Q1AfpQ1rO2Q1>Q2:p+022Q1PQ1PfpQ1RO2Q1BQ1DO1O2O2S><Q1{O2Q1>Q2:p+021foO2S>=Q1{O2Q1>Q2?fpO1Q7}O2Q1>Q2;foO1Q7}O2Q1AQ1<fpO2Q19Q10fAQ1<O3Q1AQ1<Q1PQ1PfpQ1JO2Q1BQ1DO1O2O2Q2;foO1Q2?fpO1Q>=Q><fpp+01WfCfAfBfDfcfdfgfjp+01Sp+01fp+01hOJpB212;pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212fpB212gi2z7__sat31pB212zi2{7__sat32pB212{i2|3z20pB212|i2}3H20pB212}i2~3z19pB212~i303H19pB2130pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KO4pB212LpB212MpB212SpB212TQ19Q13Q1OQ9cO1Q=eQ=fQ1OfSO1O2O3S>>eQ>>Q5QQ13Q1OQ9eO1S>?Q13Q19Q1WQ1VQ12Q1UO1Q1WQ1Xp+01UQ1_f0O3Q1VQ12Q1UO1Q1WQ4;Q1tQ1yQ1OfVO1Q1OQ1Pf}Q1vO2O1O4Q1VQ12Q1UO1Q1WQ1Xp+01VQ1_Q1OfVO1O3Q1VQ12Q1UO1Q1WQ4;Q2bQ2eQ1OfWO1Q1Of~O1O4Q1`Q12Q1UO1Q1fQ1Uf3Q1fQ1Uf2Q1fQ1Uf1f0O3S>@O3S>AO3O2Q4zQ12Q1UO1O1S>Bi312dxn10112500021013100Q>Bn10112500021012100Q>Bi322exn10112500021113200S>CQ>Bn10112500021112000Q=ZO3pB012bQ9JQ1WQ1`Q12Q1UO1p+01CO2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q>CQ>Bn10112500021112000Q=ZO3i331opB0133Q9JQ1WQ1`Q12Q1UO1Q=HO2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q1VQ12Q1UO1Q1WQ1Xp+01UQ1_Q1OfUO1O3Q1VQ12Q1UO1Q1WQ4;Q2bQ2eQ1OfVO1Q1Of}O1O4Q1`Q12Q1UO1Q1fQ1Up+01GQ>AO3O2Q>Bn10112500021013100Q>Bn10112500021012100Q>Bn10112500021113200Q=ZO3pB0133Q9JQ1WQ1`Q12Q1UO1f}O2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q1VQ12Q1UO1Q1WQ4;Q2bQ2eQ1OfUO1Q1Of|O1O4Q1`Q12Q1UO1Q1fQ1Up+01FQ1fQ1UQ3?Q2?fWO1Q1Mf~Q2CfWO1O2O2Q>@O3O3O2Q>Bn10112500021013100Q>Bn10112500021012100Q=ZO3pB0133Q9JQ1WQ1`Q12Q1UO1Q=CO2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q1`Q12Q1UO1Q1fQ1Up+01EQ1fQ1UQ3?Q2?fVO1Q1Mf}Q2CfVO1O2O2Q1fQ1Up+01@f0O3O3O3O2Q>Bn10112500021013100Q=ZO3pB0133Q4<Q1WQ=[O2Q4;Q2bQ2eQ1OfSO1Q1OfzO1O4fUO6Q1Xp+01SQ1_Q1OfSO1O3f|O6Q4;Q1tQ1yQ1OfTO1Q<uO4fVO6Q1Xp+01TQ1_Q>?O3p+01BO6Q=eQ=fQ1OfTO1O2f0O6i341HpB2134Q19Q1WQ=Yp+01Sp+01RQ1OfSO1Q1OfRO1Q=1O5Q1`Q12Q1UO1Q<yO2O3eO4O4Q<{Q1UQ1UQ16Q=;O1f0f1Q16Q=VO1eS>DQ>Dn0112k01020101pB212kO4O4O4i352W4pB0135i362S4pB0136f1f0O2n2111000010121000000i371apB2137i382W3pB0138i392S3pB0139f1f0O2n2111000010121000000pB2137i3:2W2pB013:i3;2S2pB013;f1f0O2n2111000010121000000pB2137i3<2W1pB013<i3=2S1pB013=f1f0O2n2101000010121000000pB2137i3>3HvDpB213>i3?3HvLpB213?i3@3HwDpB213@pB212[i3A6HbitsDpB213Ai3B6HcodeDpB213Bi3C5HlenDpB213Ci3D6HbitsLpB213Di3E6HcodeLpB213Ei3F5HlenLpB213FQ1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q5BQ23Q24Q5AQ5IO2S>EO1Q2GQ>EO1n0100000020101f0f0n0112300021012410124O1S>FO1Q5LO3Q1=Q1gfuftQ5Mf0O4Q16Q>FO1O2O2pB0122O2ei3G2_HpB013Gf0O1n10212k12301021112a1112bpB212kpB2123i3H2dcpB213HpB212mi3I4HexDpB213IpB212ZpB013ApB013Bf1f0O2n2001000010121000000pB0134pB013Cf1f0O2n2011000010121000000pB2137pB013DpB013Ef1f0O2n2101000010121000000pB0134pB013Ff1f0O2n2011000010121000000pB2137i3J5Hdw16pB013JpB012ef1f0O2n2101000010121000000pB0134i3K4HdcrpB013Kf1f0O2n2011000010121000000i3L5Hlw16pB013LpB012_f1f0O2n2001000010121000000pB0134i3M3HlipB013Mf1f0O2n2011000010121000000pB2134i3N4distpB213Ni3O2lcpB213OQ1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q1cQ1dfLfKfJfIfDO5O1O1S>GO1Q1fQ1UQ1bQ17fDO1O1f0O3O3Q1=Q1gfHfGQ1hfLQ1;fDO1O2f0O4Q16Q>GO1O2O2pB0122O2ei3P4HcwdpB013PpB012jf1f0O2n2011000010121125000pB0134i3Q4HcwlpB013QpB012if1f0O2n2011000010121125000pB0134i3R3HndpB013Ri3S3HnlpB013Si3T2HDpB013Ti3U5HdistpB013Ui3V3HlcpB013Vi3W3Hd0pB013Wi3X3HwfpB013Xi3Y3HdtpB013Yi3Z3HltpB013Zi3[2stpB013[i3\2ndpB013\i3]2nlpB013]i3^2dlpB013^i3_2llpB013_i3`2dtpB013`i3a2ltpB013ai3b7symnextpB013bi3c3sympB013co").
Qed.

(** Every distance code 0..29 has a code in the fixed tree, by the same
    reflection as [lit_coded]. *)
Definition dist_coded_b : bool :=
  forallb (fun i => match code_for fixed_dist_lengths 15%nat i with
                    | Some _ => true | None => false end)
          (seq 0 30).

Lemma dist_coded_ok : dist_coded_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dist_coded : forall i, (i < 30)%nat ->
  exists cw, code_for fixed_dist_lengths 15%nat i = Some cw.
Proof.
  intros i Hi.
  pose proof dist_coded_ok as H. unfold dist_coded_b in H.
  rewrite forallb_forall in H.
  specialize (H i ltac:(apply in_seq; lia)).
  destruct (code_for fixed_dist_lengths 15%nat i) as [cw|];
    [now exists cw | discriminate].
Qed.

(** The match arm at the STATIC trees: four of the five parameters discharged,
    leaving exactly one hypothesis — [DcodeRange] for the distance, which is
    proved for distances below 256 ([DcodeRange_lo]) and witnessed but not yet
    Qed'd above (see the build-pathology note in section 2). *)
(** UNCONDITIONAL.  [DcodeRange] was this corollary's last hypothesis and is
    now discharged for the whole window by [DcodeRange_all], so the static
    match arm quantifies over nothing but the symbol's own shape. *)
Corollary cb_step_emits_ref_static : forall sym symnext st,
  bw_wf (c_bw st) ->
  cb_dist sym (c_sx st) <> 0 ->
  0 <= cb_lc sym (c_sx st) < 256 ->
  1 <= cb_dist sym (c_sx st) <= 32768 ->
  exists bs,
    bw_stream (c_bw (cb_out (cb_step sym symnext static_ltree static_dtree st)))
      = bw_stream (c_bw st) ++ bs
    /\ EmitsTo fixed_lit_lengths fixed_dist_lengths (cb_sym_of sym (c_sx st)) bs
    /\ bw_wf (c_bw (cb_out (cb_step sym symnext static_ltree static_dtree st))).
Proof.
  intros sym symnext st Hwf Hd0 Hlc Hdist.
  assert (HD : DcodeRange (cb_dist sym (c_sx st) - 1))
    by (apply DcodeRange_all; lia).
  pose proof (lcode_range _ Hlc) as [Hli _].
  pose proof HD as [Hdcr _].
  assert (HnL : (Z.to_nat (length_code (cb_lc sym (c_sx st)) + LITERALS + 1) < 288)%nat)
    by (unfold LITERALS; lia).
  assert (HnD : (Z.to_nat (d_code (cb_dist sym (c_sx st) - 1)) < 30)%nat) by lia.
  apply (cb_step_emits_ref sym symnext static_ltree static_dtree
                           fixed_lit_lengths fixed_dist_lengths 288 30 st
                           static_ltree_codes static_dtree_codes
                           Hwf Hd0 Hlc Hdist HD HnL HnD).
  - apply lit_coded, HnL.
  - apply dist_coded, HnD.
Qed.
