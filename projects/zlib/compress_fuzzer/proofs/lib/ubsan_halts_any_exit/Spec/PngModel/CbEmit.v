(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff DeflateSpec ZBitsOut Trees BwStream EmitSym.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_CbEmit () := "K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic2eq00C46Stdlib5Lists4List7forallbI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit;dcode_hi_atC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit4zseqK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmitBtree_codes_reflectC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees<static_ltreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;DeflateSpecAfixed_lit_lengthsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit<tree_codes_bC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4Tree00I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4CbSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit?tree_codes_uptoC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8BwStream5bw_wfC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4c_bwC47Corelib4Init5Logic3notC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit7cb_distC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4c_sxI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit5cb_lcC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit:DcodeRangeC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Peano2ltC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees;length_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees8LITERALSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees6d_codeI47Corelib4Init5Logic2ex00I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff8code_forK47Corelib4Init9Datatypes6option01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8BwStream9bw_streamC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit6cb_outC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees7cb_stepC47Corelib4Init9Datatypes3appC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7EmitSym7EmitsToC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit9cb_sym_ofC56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums8positive01C56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit;lcode_rangeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit4znthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;DeflateSpec;length_baseC56Stdlib6ZArith6BinInt1Z3powC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;DeflateSpec<length_extraI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees6CbStep00C56Stdlib6ZArith6BinInt1Z3ltbK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees6CbStep01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees4CbSt01I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut2BW00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut<bw_send_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees6t_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees5t_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees;extra_dbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees;extra_lbitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees;base_lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees9base_distK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel5Trees6CbStep02I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff6lz_sym00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff6lz_sym01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Huff6lz_sym02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;DeflateSpec9dist_baseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel;DeflateSpec:dist_extraC56Stdlib6ZArith6BinInt1Z6of_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8BwStream6zwriteC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit<lextra_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7EmitSym:emit_extraC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit<dextra_agreeC46Stdlib9micromega;ZifyClasses7rew_iffC56Stdlib6ZArith6BinInt1Z3maxC46Stdlib9micromega;ZifyClasses5mkrelC56Stdlib6ZArith4Znat5Nat2Z6inj_ltC46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega8ZifyInst@of_nat_to_nat_eqC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z8max_specI47Corelib4Init5Logic2or00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00K47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith4Znat5Z2Nat2idK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8ZBitsOut8Buf_sizeC47Corelib5Lists7ListDef3nthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit:lext_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit:dext_agreeK46Stdlib9micromega=RingMicromega3Op205C56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic2or02C47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit;lbase_agreeK46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmit;dbase_agreeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8BwStreamCbw_send_bits_streamC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel6CbEmitAsend_extra_streamK47Corelib4Init5Logic2ex01C46Stdlib5Lists4List9app_assocC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel7EmitSym8emit_symC46Stdlib9micromega;ZifyClasses;rew_iff_revC47Corelib4Init3Nat3addC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega;ZifyClasses6mkapp2C56Stdlib5Arith8PeanoNat3Nat3addC56Stdlib6ZArith4Znat5Nat2Z7inj_addK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega5Tauto8GFormula06".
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
    [forallb] — measured at minutes for a 254-element range, versus instant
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
    512-entry table lookup plus a [Z.pow] per element is minutes in the
    standard evaluator — [vm_compute]'s speed is available only where a
    TACTIC asks for it, never to a conversion check.  Measured: with a
    [Definition dcode_all_b] in the way, the [exact] in [dcode_chunk_ok] did
    not finish in 400s; stated applied, the whole file is seconds.  Any delta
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

    WHY THIS IS WORTH A RESTRUCTURE RATHER THAN LEFT ALONE: Phase C runs
    coqchk, and the kernel re-check of the 32768-element version measured
    **1485s** against 72s for every other module in the block combined.  That
    is a real cost this file imposes on the graded build, not a build-time
    inconvenience.

    Both predicates are NAMED CONSTANTS and both facts are stated in APPLIED
    form, per the whnf law: a conversion that cannot match syntactically falls
    back to normalising the [forallb], and [vm_compute] is available only where
    a TACTIC asks for it, never to a conversion check.  An earlier attempt at
    exactly this shift argument was ABANDONED because it hit that wall; the
    argument was always right and only the packaging was wrong. *)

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
Proof. ltac2:(KReplay.run1 (kr_t_CbEmit ()) [] "p%1g0000g000JS10g000jS11O2g001JQ10g001dg002@g002^g004@g005[S12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g006:O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1g006YO2O3Q11O3do").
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

    [tree_codes t lengths] is the one thing layer L-C takes from layer L-B:
    a zlib [ct_data] tree agrees with [Huff]'s canonical construction ON THE
    STREAM.  Note what the three conjuncts are for.  The bit equality alone
    is NOT enough: [zwrite n v] reads only the low [n] bits of [v], so it
    constrains neither the WIDTH nor the code's range, and
    [bw_send_bits_stream] needs both. *)

(** The bound [n] is NOT decoration.  RFC 1951 §3.2.6 declares THIRTY-TWO
    fixed distance codes and [fixed_dist_lengths] has 32 entries, but zlib's
    [static_dtree] materialises only THIRTY ([Trees.v:81-85]), so
    [t_len static_dtree 30] reads off the end of the array and returns 0.
    An unbounded [tree_codes static_dtree fixed_dist_lengths] is therefore
    FALSE, at exactly symbols 30 and 31 — found by the computation failing,
    not by inspection.  It is the same unobservability [DeflateSpec.v] pins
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
    [static_dtree] ([Trees.v:170-171]) agree bit for bit with [Huff]'s
    canonical construction over RFC 1951 §3.2.6's fixed length vectors — all
    288 and 30 symbols, by computation.  Two consequences worth separating:
      * for static-Huffman blocks layer L-C needs NOTHING from layer L-B;
      * it is an independent cross-check of both artefacts.  zlib's
        hand-computed, BIT-REVERSED table and [Huff.v]'s [nc]/[code_offset]
        construction from the length vector are two unrelated derivations of
        the same 318 codewords, written by different people decades apart,
        and they agree. *)

Lemma static_ltree_codes : tree_codes_upto static_ltree fixed_lit_lengths 288.
Proof. ltac2:(KReplay.run1 (kr_t_CbEmit ()) [] "p%1g0077g008`S10g00:BS11g005[S12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12Q12g006:O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S13g0000g000JS14g000jS15O2g001JQ14g00;oQ10Q11Q13O3Q15O3dO4o").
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
  ltac2:(KReplay.run1 (kr_t_CbEmit ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g00=Rg002@S10g00>kS11Q11g00@GS12g00@gS13O1Q12Q13O1Q13Q13g00AFS14g00Bbf6f4f2O3S15Q15g00DHS16g00EfS17f2O1O1g00G@S18g001JS19Q10g00GYS1:f;g00I7S1;f3O1O2g006YS1<O3O1g00JQS1=g00JlS1>Q1<g00KHS1?f<Q1;f4O1O2S1@O2g00LdS1AQ1@g00M@S1Bg00M^S1CQ1CQ1CQ1CQ1CQ1CQ1CQ1Cg00NCS1DO1O1S1EO1S1FO1S1GO1O1O1S1HO1S1IO1S1JO2O2Q1=Q1>Q1BQ1DO1Q1:f=Q1;f5O1O2S1KO2Q1>Q1KQ1BQ1CQ1CQ1CQ1CQ1CQ1CQ1CQ1IO1O1O1O1O1O1O1O1S1LO2O2g00Nhg00PIS1MQ1:f>Q1;f6O1O2Q1BQ1DO1O2O1g00PfS1Ng00Q>S1Og00Q^S1PQ1Pg00R;S1QQ1?f?Q1;f7O1O2O1g00S\S1RO2Q1BQ1DO1O2O1f9O2Q1NQ1Og00U:S1SQ1MQ1:f@Q1;f8O1O2Q1BQ1DO1O2O1O1f9O2g00VVS1TQ12g000JS1UO1Q12Q1UO1Q19g00W0S1VQ12Q1UO1O1S1Wg00WRS1Xf>g005[S1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1Yg006:S1ZO1O1O1S1[O1O1O1O1O1S1\O1S1]O1S1^O1O1O1O1O1S1_Q1OQ1PQ1PQ1QQ1?fBQ1;f:O1O2O1Q1RO2Q1BQ1DO1O2O1O3g00XoS1`Q12Q1UO1f0O2S1aO3i202cwpB0120O2Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1Xf?Q1_Q1OQ1PQ1PQ1QQ1?fCQ1;f;O1O2O1Q1RO2Q1BQ1DO1O2O1O3Q1aO3pB0120Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1Xf?Q1_Q1OQ1SQ1MQ1:fDQ1;f<O1O2Q1BQ1DO1O2O1O1O3Q1aO3i212dwpB0121O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1g00YQS1bQ17g00[3S1cg00\PS1dfEfDfCfBf=O5O1O1S1eO1g00]mS1fQ1UQ1bQ17f=O1O1f0O3O3Q1=g00^JS1gfAf@g00_iS1hfEQ1;f=O1O2f0O4Q16Q1eO1O2O2i222bspB0122O2pB1000f0Q12Q1UO1Q19Q1WQ1XfAQ1_Q1OQ1PQ1PQ1QQ1?fEQ1;f=O1O2O1Q1RO2Q1BQ1DO1O2O1O3Q1aO3Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1XfBQ1_Q1OQ1SQ1MQ1:fGQ1;f?O1O2Q1BQ1DO1O2O1O1O3Q1aO3pB0121O2Q1TQ12Q1UO1Q12Q1UO1Q19Q1WQ1XfCQ1_Q1OQ1SQ1MQ1:fHQ1;f@O1O2Q1BQ1DO1O2O1O1O3Q1aO3pB0121Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q1cQ1dfIfHfGfFfAO5O1O1S1iO1Q1fQ1UQ1bQ17fAO1O1f0O3O3Q1=Q1gfEfDQ1hfIQ1;fAO1O2f0O4Q16Q1iO1O2O2pB0122O2f0Q12Q1UO1Q19Q1WQ1XfEQ1_Q1OQ1SQ1MQ1:fJQ1;fBO1O2Q1BQ1DO1O2O1O1O3Q1aO3fKQ1PQ1;fCO1Q1BQ1CQ1DO1O1S1jO2O1Q10Q1Pg00aIS1kfLQ1;fDO1O1Q1Bg00agS1lQ1lQ1lQ1lQ1lQ1lQ1lQ1DO1O1S1mO1S1nO1O1O1O1O1S1oO2g00bLS1pQ1kfLQ1PQ1;fDO1Q1BQ1DO1O2O1Q1oO2Q1BQ1FO1S1qO2O2Q10g00blf1f@O2Q1=Q1=Q1>Q1<Q1Qf1O1O2Q1AQ1Qf1O1Q1BQ1lQ1CQ1mO1O1O1S1rO2O2Q1=Q1=Q1>g00dNS1sg00eiS1tQ1Qf1O1O2S1uQ1Pf1Q1BQ1lQ1DO1O1S1vO2S1wO2Q1AQ1wQ1PQ1ug00gPS1xQ1jQ1sg00gmS1yQ1Qf1O1O2S1zO2O2O2O2Q1>Q1zQ1BQ1GO1S1{O2O2O2Q1=Q1=Q1>Q1<Q1Qf2O1O2Q1AQ1Qf2O1Q1rO2O2Q1=Q1=Q1>Q1sQ1tQ1Qf2O1O2S1|Q1Pf2Q1vO2S1}O2Q1AQ1}Q1PQ1|Q1xQ1jQ1sQ1yQ1Qf2O1O2S1~O2O2O2O2Q1>Q1~Q1{O2O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17g00iUS20Q14Q1UQ20g00k3S21Q1PQ1;fHO1Q1vO2S22fOO2g00kPS23g00lnS24Q22Q1Ug00nJS25g00ogS26f3Q1<O2S27g010DS28g011iS29fNf4O2g013ES2:fNf4O2Q17fHO1O3Q1UQ25Q26g014`S2;Q1SQ1Mf3Q1BQ1DO1O2S2<O1S2=O1S2>Q1<O2Q28Q29fMQ2=O2Q2:fMQ2=O2Q1UQ25Q26g016AS2?Q1Qf4O1O1S2@Q1<O2Q28Q29fNQ1PQ1PQ1Qf4O1Q1RO2Q1BQ1DO1O2S2AO2Q2:fNQ2AO2Q17fHO1O3S2BQ28Q1Mf4g017bS2CQ1Qf4O1O1O2Q2@Q2BO3n0100000020000O3S2DQ28Q1MQ2<g019CS2EQ2=O1O2Q2>Q2DO3n0100000020101n0100000020001O2S2FO1g01:bS2GQ2FO1n0100000020101f0f0i231ri241sn0112300021012410124O1S2HO1Q1fQ1UQ1bQ17fHO1O1f0O3O3Q1=Q1gfLfKQ1Ug01<@S2IQ27g01=]S2Jf4O1g01?:S2KQ1OQ1Pf4Q1vO2O1Q1Of3O1O2n0100000020000f0O4Q16Q2HO1O2O2pB0122O2f0Q1=Q1>Q1<Q1Qf4O1O2Q1AQ1Qf4O1Q1rO2O2Q1=Q1=Q1>Q1sQ1tQ1Qf5O1O2S2LQ1Pf5Q1vO2S2MO2Q1AQ2MQ1PQ2LQ1xQ1jQ1sQ1yQ1Qf5O1O2S2NO2O2O2O2Q1>Q2NQ1{O2O2Q1=Q1=Q1>Q1sQ1tQ1Qf6O1O2S2OQ1Pf6Q1vO2S2PO2Q1AQ2PQ1PQ2OQ1xQ1jQ1sQ1yQ1Qf6O1O2S2QO2O2O2O2Q1>Q2QQ1{O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fLO1Q1vO2S2RfSO2Q23Q24Q2RQ1UQ25Q26f7Q1<O2S2SQ28Q29fRf8O2Q2:fRf8O2Q17fLO1O3Q1UQ25Q26Q2;Q1SQ1Mf7Q1BQ1DO1O2S2TO1S2UO1S2VQ1<O2Q28Q29fQQ2UO2Q2:fQQ2UO2Q1UQ25Q26Q2?Q1Qf8O1O1S2WQ1<O2Q28Q29fRQ1PQ1PQ1Qf8O1Q1RO2Q1BQ1DO1O2S2XO2Q2:fRQ2XO2Q17fLO1O3S2YQ28Q1Mf8Q2CQ1Qf8O1O1O2Q2WQ2YO3n0100000020000O3S2ZQ28Q1MQ2TQ2EQ2UO1O2Q2VQ2ZO3n0100000020101n0100000020001O2S2[O1Q2GQ2[O1n0100000020101f0f0n0112300021012410124O1S2\O1Q1fQ1UQ1bQ17fLO1O1f0O3O3Q1=Q1gfPfOQ1UQ2IQ2SQ2Jf8O1Q2KQ1OQ1Pf8Q1vO2S2]O1Q1Of7O1O2n0100000020000f0O4Q16Q2\O1O2O2pB0122O2f0Q1=Q1>Q1sQ1tQ1Qf8O1O2S2^Q2]O2Q1AQ2]Q1PQ2^Q1xQ1jQ1sQ1yQ1Qf8O1O2O2O2O2O2Q1>Q1sQ1yQ1Qf9O1O2Q1{O2Q1=Q1=Q1>Q1<Q1SQ1Mf9Q1BQ1DO1O2S2_O1S2`O2Q1AQ2`Q1BQ1CQ1nO1O1S2aO2O2Q1=Q1=Q1>Q1sg01@WS2bQ2`O2S2cQ1PQ2_Q1BQ1DO1O2S2dO2Q1AQ2dQ1PQ2cQ1xQ1jQ1sg01B<S2eQ2`O2S2fO2O2O2O2Q1>Q2fQ1{O2O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fPO1Q1vO2S2gfWO2Q23Q24Q2gQ1UQ25Q26f;Q1<O2S2hQ28Q29fVf<O2Q2:fVf<O2Q17fPO1O3Q1UQ25Q26Q2;Q1SQ1Mf;Q1BQ1DO1O2S2iO1S2jO1S2kQ1<O2Q28Q29fUQ2jO2Q2:fUQ2jO2Q1UQ25Q26Q2?Q1Qf<O1O1S2lQ1<O2Q28Q29fVQ1PQ1PQ1Qf<O1Q1RO2Q1BQ1DO1O2S2mO2Q2:fVQ2mO2Q17fPO1O3S2nQ28Q1Mf<Q2CQ1Qf<O1O1O2Q2lQ2nO3n0100000020000O3S2oQ28Q1MQ2iQ2EQ2jO1O2Q2kQ2oO3n0100000020101n0100000020001O2S2pO1Q2GQ2pO1n0100000020101f0f0n0112300021012410124O1S2qO1Q1fQ1UQ1bQ17fPO1O1f0O3O3Q1=Q1gfTfSQ1UQ2IQ2hQ2Jf<O1Q2KQ1OQ1Pf<Q1vO2O1Q1Of;O1O2n0100000020000f0O4Q16Q2qO1O2O2pB0122O2fGQ1=Q1>Q1<Q2jO2Q1AQ2jQ2aO2O2Q1=Q1=Q1>Q1sQ2bQ1SQ1Mf<Q1BQ1DO1O2S2rO1S2sO2S2tQ1PQ2rQ1BQ1DO1O2S2uO2Q1AQ2uQ1PQ2tQ1xQ1jQ1sQ2eQ2sO2S2vO2O2O2O2Q1>Q2vQ1{O2O2Q1=Q1=Q1>Q1sQ2bQ1SQ1Mf=Q1BQ1DO1O2S2wO1S2xO2S2yQ1PQ2wQ1BQ1DO1O2S2zO2Q1AQ2zQ1PQ2yQ1xQ1jQ1sQ2eQ2xO2S2{O2O2O2O2Q1>Q2{Q1{O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fTO1Q1vO2S2|f[O2Q23Q24Q2|Q1UQ25Q26f?Q1<O2S2}Q28Q29fZf@O2Q2:fZf@O2Q17fTO1O3Q1UQ25Q26Q2;Q1SQ1Mf?Q1BQ1DO1O2S2~O1S30O1S31Q1<O2Q28Q29fYQ30O2Q2:fYQ30O2Q1UQ25Q26Q2?Q1Qf@O1O1S32Q1<O2Q28Q29fZQ1PQ1PQ1Qf@O1Q1RO2Q1BQ1DO1O2S33O2Q2:fZQ33O2Q17fTO1O3S34Q28Q1Mf@Q2CQ1Qf@O1O1O2Q32Q34O3n0100000020000O3S35Q28Q1MQ2~Q2EQ30O1O2Q31Q35O3n0100000020101n0100000020001O2S36O1Q2GQ36O1n0100000020101f0f0n0112300021012410124O1S37O1Q1fQ1UQ1bQ17fTO1O1f0O3O3Q1=Q1gfXfWQ1UQ2IQ2}Q2Jf@O1Q2KQ1OQ1Pf@Q1vO2O1Q1Of?O1O2n0100000020000f0O4Q16Q37O1O2O2pB0122O2f0Q1=Q1>Q1sQ2bQ30O2S38Q1PQ2~Q1BQ1DO1O2S39O2Q1AQ39Q1PQ38Q1xQ1jQ1sQ2eQ30O2O2O2O2O2Q1>Q1sQ2eQ1SQ1Mf@Q1BQ1DO1O2O1O2Q1{O2fUQ1OQ1PQ1PQ1QfBO1Q1RO2Q1BQ1DO1O2O1S3:fIfNfHO4Q1=Q1=Q1AQ1<Q2:f\g01CbS3;Q3:O1S3<O2S3=O2Q1>Q3=Q1{O2O2Q1=Q1=Q1>Q1<Q29f\Q3<O2S3>O2Q1AQ3>Q1xQ1jQ3=O2O2O2Q19Q12Q1UO1fIg01DBS3?Q3=Q3>O2O3O2O2Q1=Q1=Q1AQ1<Q2:f]Q3;Q1OQ1PQ1PQ1QfCO1Q1RO2Q1BQ1DO1O2O1O1S3@O2S3AO2Q1>Q3AQ1{O2O2Q1=Q1=Q1>Q1<Q29f]Q3@O2S3BO2Q1AQ3BQ1xQ1jQ3AO2O2O2Q19Q12Q1UO1fJQ3?Q3AQ3BO2O3O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fYO1Q1vO2S3Cf`O2Q23Q24Q3CQ1UQ25Q26fDQ1<O2S3DQ28Q29f_fEO2Q2:f_fEO2Q17fYO1O3Q1UQ25Q26Q2;Q1SQ1MfDQ1BQ1DO1O2S3EO1S3FO1S3GQ1<O2Q28Q29f^Q3FO2Q2:f^Q3FO2Q1UQ25Q26Q2?Q1QfEO1O1S3HQ1<O2Q28Q29f_Q1PQ1PQ1QfEO1Q1RO2Q1BQ1DO1O2S3IO2Q2:f_Q3IO2Q17fYO1O3S3JQ28Q1MfEQ2CQ1QfEO1O1O2Q3HQ3JO3n0100000020000O3S3KQ28Q1MQ3EQ2EQ3FO1O2Q3GQ3KO3n0100000020101n0100000020001O2S3LO1Q2GQ3LO1n0100000020101f0f0n0112300021012410124O1S3MO1Q1fQ1UQ1bQ17fYO1O1f0O3O3Q1=Q1gf]f\Q1UQ2IQ3DQ2JfEO1Q2KQ1OQ1PfEQ1vO2O1Q1OfDO1O2n0100000020000f0O4Q16Q3MO1O2O2pB0122O2f0Q1=Q1AQ1<Q2:f_Q3;Q1OQ3IO1O1O2S3NO2Q1>Q3NQ1{O2O2Q1=Q1=Q1>Q1<Q29f`Q3;Q1OQ1PQ1PQ1QfFO1Q1RO2Q1BQ1DO1O2O1O1S3OO2S3PO2Q1AQ3PQ1xQ1jQ2:f`Q3OO2S3QO2O2O2Q19Q12Q1UO1fMQ3?Q3QQ3PO2O3O2Q1=Q1=Q1>Q1<Q29faQ3;Q1OQ1PQ1PQ1QfGO1Q1RO2Q1BQ1DO1O2O1O1S3RO2S3SO2Q1AQ3SQ1xQ1jQ2:faQ3RO2S3TO2O2O2Q19Q12Q1UO1fNQ3?Q3TQ3SO2O3Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;f]O1Q1vO2S3UfdO2Q23Q24Q3UQ1UQ25Q26fHQ1<O2S3VQ28Q29fcfIO2Q2:fcfIO2Q17f]O1O3Q1UQ25Q26Q2;Q1SQ1MfHQ1BQ1DO1O2S3WO1S3XO1S3YQ1<O2Q28Q29fbQ3XO2Q2:fbQ3XO2Q1UQ25Q26Q2?Q1QfIO1O1S3ZQ1<O2Q28Q29fcQ1PQ1PQ1QfIO1Q1RO2Q1BQ1DO1O2S3[O2Q2:fcQ3[O2Q17f]O1O3S3\Q28Q1MfIQ2CQ1QfIO1O1O2Q3ZQ3\O3n0100000020000O3S3]Q28Q1MQ3WQ2EQ3XO1O2Q3YQ3]O3n0100000020101n0100000020001O2S3^O1Q2GQ3^O1n0100000020101f0f0n0112300021012410124O1S3_O1Q1fQ1UQ1bQ17f]O1O1f0O3O3Q1=Q1gfaf`Q1UQ2IQ3VQ2JfIO1Q2KQ1OQ1PfIQ1vO2O1Q1OfHO1O2n0100000020000f0O4Q16Q3_O1O2O2pB0122O2f0Q1=Q1>Q1<Q29fcQ3;Q1OQ3[O1O1S3`O2S3aO2Q1AQ3aQ1xQ1jQ2:fcQ3`O2O2O2O2Q19Q12Q1UO1fQQ3?Q2:fdQ3;Q1OQ1PQ1PQ1QfJO1Q1RO2Q1BQ1DO1O2O1O1S3bO2Q29fdQ3bO2O2O3f]Q1OQ1SQ1MfJQ1BQ1DO1O2O1O1S3cfMfVfLO4Q1=Q1=Q1AQ1<Q2:fdQ3;Q3cO1S3dO2S3eO2Q1>Q3eQ1{O2O2Q1=Q1=Q1>Q1<Q29fdQ3dO2S3fO2Q1AQ3fQ1xQ1jQ3eO2O2O2Q19Q12Q1UO1fMQ3?Q3eQ3fO2O3O2O2Q1=Q1=Q1AQ1<Q2:feQ3;Q1OQ1SQ1MfKQ1BQ1DO1O2O1O1O1S3gO2S3hO2Q1>Q3hQ1{O2O2Q1=Q1=Q1>Q1<Q29feQ3gO2S3iO2Q1AQ3iQ1xQ1jQ3hO2O2O2Q19Q12Q1UO1fNQ3?Q3hQ3iO2O3O2Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fbO1Q1vO2S3jfiO2Q23Q24Q3jQ1UQ25Q26fMQ1<O2S3kQ28Q29fhfNO2Q2:fhfNO2Q17fbO1O3Q1UQ25Q26Q2;Q1SQ1MfMQ1BQ1DO1O2S3lO1S3mO1S3nQ1<O2Q28Q29fgQ3mO2Q2:fgQ3mO2Q1UQ25Q26Q2?Q1QfNO1O1S3oQ1<O2Q28Q29fhQ1PQ1PQ1QfNO1Q1RO2Q1BQ1DO1O2S3pO2Q2:fhQ3pO2Q17fbO1O3S3qQ28Q1MfNQ2CQ1QfNO1O1O2Q3oQ3qO3n0100000020000O3S3rQ28Q1MQ3lQ2EQ3mO1O2Q3nQ3rO3n0100000020101n0100000020001O2S3sO1Q2GQ3sO1n0100000020101f0f0n0112300021012410124O1S3tO1Q1fQ1UQ1bQ17fbO1O1f0O3O3Q1=Q1gfffeQ1UQ2IQ3kQ2JfNO1Q2KQ1OQ1PfNQ1vO2O1Q1OfMO1O2n0100000020000f0O4Q16Q3tO1O2O2pB0122O2f0Q1=Q1AQ1<Q2:fgQ3;Q1OQ3mO1O1O2S3uO2Q1>Q3uQ1{O2O2Q1=Q1=Q1>Q1<Q29fhQ3;Q1OQ1SQ1MfNQ1BQ1DO1O2O1O1O1S3vO2S3wO2Q1AQ3wQ1xQ1jQ2:fhQ3vO2S3xO2O2O2Q19Q12Q1UO1fQQ3?Q3xQ3wO2O3O2Q1=Q1=Q1>Q1<Q29fiQ3;Q1OQ1SQ1MfOQ1BQ1DO1O2O1O1O1S3yO2S3zO2Q1AQ3zQ1xQ1jQ2:fiQ3yO2S3{O2O2O2Q19Q12Q1UO1fRQ3?Q3{Q3zO2O3Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;ffO1Q1vO2S3|fmO2Q23Q24Q3|Q1UQ25Q26fQQ1<O2S3}Q28Q29flfRO2Q2:flfRO2Q17ffO1O3Q1UQ25Q26Q2;Q1SQ1MfQQ1BQ1DO1O2S3~O1S40O1S41Q1<O2Q28Q29fkQ40O2Q2:fkQ40O2Q1UQ25Q26Q2?Q1QfRO1O1S42Q1<O2Q28Q29flQ1PQ1PQ1QfRO1Q1RO2Q1BQ1DO1O2S43O2Q2:flQ43O2Q17ffO1O3S44Q28Q1MfRQ2CQ1QfRO1O1O2Q42Q44O3n0100000020000O3S45Q28Q1MQ3~Q2EQ40O1O2Q41Q45O3n0100000020101n0100000020001O2S46O1Q2GQ46O1n0100000020101f0f0n0112300021012410124O1S47O1Q1fQ1UQ1bQ17ffO1O1f0O3O3Q1=Q1gfjfiQ1UQ2IQ3}Q2JfRO1Q2KQ1OQ1PfRQ1vO2O1Q1OfQO1O2n0100000020000f0O4Q16Q47O1O2O2pB0122O2f0Q1=Q1>Q1<Q29fkQ3;Q1OQ40O1O1S48O2S49O2Q1AQ49Q1xQ1jQ2:fkQ48O2O2O2O2Q19Q12Q1UO1fUQ3?Q2:flQ3;Q1OQ1SQ1MfRQ1BQ1DO1O2O1O1O1S4:O2Q29flQ4:O2O2O3g01EafTfcO2Q19Q1Wg01GDS4;Q1tQ1yQ1OQ1QfTO1O1Q1OQ1PfTQ1vO2O1O4Q1`Q12Q1UO1Q3?Q2?Q1QfTO1O1Q1MfTQ2CQ1QfTO1O1O2O2O2O3g01HffTg0000S4<Q10fqQ1PQ1;fiO1Q1jO2O1S4=O2Q19Q10fUQ4=O3S4>eQ4>Q4<Q10Q1PQ1kfrQ1;fjO1O1Q1oO2Q1pQ1kfrQ1PQ1;fjO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S4?O2Q19Q10fUQ4?O3S4@eQ4@g01JIS4AQ1NQ1OQ1SQ1MfVQ1BQ1DO1O2O1S4BO1S4CflO2Q1Ag01K0S4DQ1<Q4BO2Q3;flO1O2S4Eg01KMS4FQ13Q10Q1NQ3;Q1Ag01L2S4GQ4CQ10Q4DQ1<f0O2i251xpB0125S4HQ4BO1g01LTS4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4Hg01M9S4JQ4BQ4BQ4<Q10Q4BO2O<flQ3;flO1Q4<Q10Q3;flO1O2O<fbO4Q4EQ4AQ1NQ1OQ1PQ1PQ1QfXO1Q1RO2Q1BQ1DO1O2S4KO1S4LfnO2Q1AQ4DQ1<Q4KO2Q3;fnO1O2S4MQ4FQ13Q10Q1NQ3;Q1AQ4GQ4LQ4HQ4KO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ4KQ4KQ4<Q10Q4KO2O<fnQ3;fnO1Q4<Q10Q3;fnO1O2O<fdO4Q4Mg01MfS4NfnO1Q1>Q1<Q3;fnO1O2Q4NfpO1Q1>Q1<Q3;fpO1O2g01NKS4OQ1<Q1PQ1PQ1Qf[O1Q1RO2Q1BQ1DO1O2S4PO2g01NmS4QQ1=Q1AQ1<Q4PO2Q19Q10Q4DQ1<Q4PO2S4RQ4PO3O2Q1=Q1>Q4PQ1<O2Q19Q10Q4RQ1<O3O2O2Q4DQ1<Q1PQ1PQ1Qf\O1Q1RO2Q1BQ1DO1O2O2Q10Q4OQ1<Q1SQ1Mf\Q1BQ1DO1O2S4SO1S4TO2Q4QQ1=Q1AQ1<Q4TO2Q19Q10Q4DQ1<Q4TO2S4UQ4TO3O2Q1=Q1>Q4TQ1<O2Q19Q10Q4UQ1<O3O2O2Q4DQ1<Q1SQ1Mf]Q1BQ1DO1O2O1S4VO2Q10g01OGS4WQ1jQ1sQ1yQ1Qf_O1O2O2Q1AQ1<Q1jO2S4XQ1>Q1<Q1sQ1yQ1Qf`O1O2O2Q1AQ1<Q1xQ1jQ1sQ1yQ1QfaO1O2O2O2pB1000pB1000Q1>Q1<Q1jO2S4Yg01OoS4Zg01PKS4[Q1jQ1sQ1yQ1QfbO1O2S4\f1O3pB0000i262HapB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ4\O2O2pB1000pB1126Q4WQ1jQ2:f{Q3;Q1OQ1PQ1PQ1QfaO1Q1RO2Q1BQ1DO1O2O1O1O2O2Q4XQ1>Q1<Q2:f|Q3;Q1OQ1PQ1PQ1QfbO1Q1RO2Q1BQ1DO1O2O1O1O2O2Q1AQ1<Q1xQ1jQ2:f}Q3;Q1OQ1PQ1PQ1QfcO1Q1RO2Q1BQ1DO1O2O1O1O2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:f~Q3;Q1OQ1PQ1PQ1QfdO1Q1RO2Q1BQ1DO1O2O1O1O2S4]f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ4]O2O2pB1000pB1126Q4WQ1jQ2:f|Q3;Q1OQ1SQ1MfbQ1BQ1DO1O2O1S4^O1O1O2O2Q4XQ1>Q1<Q2:f}Q3;Q1OQ1SQ1MfcQ1BQ1DO1O2O1S4_O1O1O2O2Q1AQ1<Q1xQ1jQ2:f~Q3;Q1OQ1SQ1MfdQ1BQ1DO1O2S4`O1S4aO1O1O2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01@Q3;Q1OQ1SQ1MfeQ1BQ1DO1O2S4bO1S4cO1O1O2S4df1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ4dO2O2pB1000pB1126Q4WQ1jQ1sQ2eQ4aO2O2Q4XQ1>Q1<Q1sQ2eQ4cO2O2Q1AQ1<Q1xQ1jQ1sQ2eQ1SQ1MffQ1BQ1DO1O2S4eO1S4fO2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2eQ1SQ1MfgQ1BQ1DO1O2O1O2S4gf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ4gO2O2pB1000pB1126Q10g01PoS4hg01QOS4iO1Q12Q4iO1g01R;S4jQ10f1O2g01RYS4kQ10O1g01S7S4lg01S[S4mQ10O1g01TFS4ng01TeS4oQ4og01UES4pg01UeS4qQ4mQ10O1Q4nQ4oQ4oQ4pg01VIS4rQ4mQ10O1Q4nQ4oQ4oQ4pg01VmS4sQ10g01WXS4tQ10Q1BQ1DO1O2S4ug01X;S4vg01XbS4wQ10Q1DO2S4xO4g01YES4yO7S4zQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4xQ4vQ4tQ10Q1LO2O4Q4yO7O7S4{g01YeS4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pg01ZGS4}Q4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4xg01ZkS4~Q4tQ10Q1<O2S50O4Q4yO7O6S51Q4|Q4oO1Q4{O8O8g01[RQ4mQ10O1Q4pO2S52g01\4S53f0f2Q4<Q1Ug000jS54O2S55Q19Q1Ug01\ff0f2O2Q54O3dg01]RQ10Q1<f1O3S56O4S57i274__ffpB2127i288__varmappB2128i295__witpB2129i2:4__x1pB012:Q10Q1=Q1>Q1BQ1DO1f0O2Q1>f0Q1LO2O2Q19Q10f1Q1<O3g01^1S58pB1000Q1=Q1>Q1BQ1DO1f2O2S59Q1>f2Q1LO2O2pB1000pB1000pB112:f0fgfvfxO3i2;7__arithpB212;i2<7__sat19pB212<i2=7__sat20pB212=i2>7__sat21pB212>i2?7__sat22pB212?i2@7__sat23pB212@i2A7__sat24pB212Ai2B7__sat25pB212Bi2C7__sat26pB212Ci2D3z18pB212Di2E3H18pB212Ei2F3z17pB212Fi2G3H17pB212Gi2H5cstr0pB212Hi2I4cstrpB212Ii2J4Hnl0pB212Ji2K4Hnd0pB212Ki2L8heq_distpB212Li2M6heq_lcpB212Mg01^NS5:Q1=Q1>Q1<Q1SQ1MfTQ1BQ1DO1O2S5;O1S5<O2Q1AQ5<Q2aO2O2Q1=Q1=Q1>Q1sQ2bQ5<O2S5=Q1PQ5;Q1BQ1DO1O2S5>O2Q1AQ5>Q1PQ5=Q1xQ1jQ1sQ2eQ5<O2S5?O2O2O2O2S5@Q1>Q5?Q1{O2S5AO2fHQ5:Q5@Q5AfDfCO4O4O3Q19Q1WQ4;Q2bQ2eQ1OQ5<O1Q1OfTO1O4Q1`Q12Q1UO1Q3?Q2;Q5<O1Q1MQ5;Q2EQ5<O1O2O2O2O3Q1QfVO1Q10Q4BQ10g01^ifWQ1<O2g01_KS5BQ19Q10fWQ1<O3Q26fWQ1<O2O2Q26fXQ1<O2Q1UQ5BQ19Q10fYQ1<O3Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;fqO1Q1vO2S5CfxO2S5DQ23Q24Q5CQ1UQ25f2Q28Q29fwf]O2Q2:fwf]O2Q17fqO1O3S5EQ1UQ25Q26Q2;f5O1Q1<O2Q28Q29fvf5O2Q2:fvf5O2Q1UQ25Q26Q2?f6O1Q1<O2Q28Q29fwQ1PQ1Pf6Q1RO2Q1BQ1DO1O2S5FO2S5GQ2:fwQ5FO2S5HQ17fqO1O3S5IQ28Q1Mf]Q2Cf6O1O2Q2?f6O1Q5IO3n0100000020000O3S5JQ28Q1MQ4SQ2Ef5O1O2Q2;f5O1Q5JO3n0100000020101S5Kn0100000020001O2S5LO1Q2GQ5LO1n0100000020101f0f0n0112300021012410124O1S5MO1Q1fQ1UQ1bQ17fqO1O1f0O3S5NO3Q1=Q1gfuftQ1UQ2If2Q2Jf]O1Q2KQ1OQ1Pf]Q1vO2O1Q1Of\O1O2S5On0100000020000f0O4Q16Q5MO1O2O2pB0122O2f1Q19Q10fZQ1<O3S5Pg01_nQ1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q5DQ23Q24Q5CQ5EO2S5QO1Q2GQ5QO1n0100000020000f0f0n0112300021012410124O1S5RO1Q5NO3Q1=Q1gfuftQ2Jf]O1f0O4Q16Q5RO1O2O2pB0122O2flf0O1O2i2N1EpB012Nf0O1Q18Q5PO1g01`MS5SQ10Q3;Q1OQ1PQ1Pf5Q1RO2Q1BQ1DO1O2S5TO1O1Q10Q1=Q1AQ1<Q2:fwf0O2S5UO2Q1>Q5UQ1{O2O2i2O1zpB012OfFQ5Tg01`iS5VQ5TQ4<Q10Q1Qf\O1O2Q19Q10f5Q1Qf\O1O3S5WeQ5WQ4<Q10Q4TO2Q19Q10f5Q4TO3S5XeQ5XQ4<Q10fzQ1PQ1;frO1Q1jO2O1S5YO2Q19Q10f^Q5YO3S5ZeQ5ZQ4<Q10Q1PQ1kf{Q1;fsO1O1Q1oO2Q1pQ1kf{Q1PQ1;fsO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S5[O2Q19Q10f^Q5[O3S5\eQ5\Q4AQ1NQ1Of8O1fuO2Q1AQ4DQ1<f8O2Q3;fuO1O2S5]Q4FQ13Q10Q1NQ3;Q1AQ4GQ1Of8O1Q4Hf8O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf8f8Q4<Q10f8O2O<fuQ3;fuO1Q4<Q10Q3;fuO1O2O<fkO4Q5]Q4AQ1NQ1OQ1PQ1Pf:Q1RO2Q1BQ1DO1O2S5^O1S5_fwO2Q1AQ4DQ1<Q5^O2Q3;fwO1O2S5`Q4FQ13Q10Q1NQ3;Q1AQ4GQ5_Q4HQ5^O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5^Q5^Q4<Q10Q5^O2O<fwQ3;fwO1Q4<Q10Q3;fwO1O2S5aO<fmO4Q5`Q4NfwO1Q1>Q1<Q3;fwO1O2Q4NfyO1Q1>Q1<Q3;fyO1O2S5bQ4OQ1<Q1PQ1Pf=Q1RO2Q1BQ1DO1O2S5cO2Q4QQ1=Q1AQ1<Q5cO2Q19Q10Q4DQ1<Q5cO2S5dQ5cO3O2Q1=Q1>Q5cQ1<O2Q19Q10Q5dQ1<O3O2O2Q4DQ1<Q1PQ1Pf>Q1RO2Q1BQ1DO1O2S5eO2S5fQ10Q4OQ1<f>O2Q4QQ1=Q1AQ1<f>O2Q19Q10Q4DQ1<f>O2S5gf>O3O2Q1=Q1>f>Q1<O2Q19Q10Q5gQ1<O3O2O2Q4DQ1<f?O2S5hQ10Q4WQ1jQ1sQ1yfAO2S5iO2Q4XQ1>Q1<Q1sQ1yfBO2S5jO2Q1AQ1<Q1xQ1jQ1sQ1yfCO2S5kO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfDO2S5lf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ5lO2S5mO2pB1000pB1126Q4WQ1jQ2:p+01EQ3;Q1OQ1PQ1PfCQ1RO2Q1BQ1DO1O2S5nO1S5oO1O2O2Q4XQ1>Q1<Q2:p+01FQ3;Q1OQ1PQ1PfDQ1RO2Q1BQ1DO1O2S5pO1S5qO1O2S5rO2Q1AQ1<Q1xQ1jQ2:p+01GQ3;Q1OQ1PQ1PfEQ1RO2Q1BQ1DO1O2S5sO1O1O2S5tO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01HQ3;Q1OQ1PQ1PfFQ1RO2Q1BQ1DO1O2S5uO1O1O2S5vf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ5vO2S5wO2pB1000pB1126Q4WQ1jQ2:p+01FQ3;Q1OfDO1O1O2O2Q4XQ1>Q1<Q2:p+01GQ3;Q1OfEO1O1O2S5xO2Q1AQ1<Q1xQ1jQ2:p+01HQ3;Q1OfFO1O1O2S5yO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01IQ3;Q1OfGO1O1O2S5zf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ5zO2S5{O2pB1000pB1126Q4WQ1jQ1sQ2efFO2O2Q4XQ1>Q1<Q1sQ2efGO2S5|O2Q1AQ1<Q1xQ1jQ1sQ2efHO2S5}O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efIO2S5~f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ5~O2S60O2pB1000pB1126p-0p-0Q10Q10Q4hQ4iO1Q12Q4iO1g01aGS61Q10Q4jQ10f2O2S62f1g01aeS63Q10O1O4S64Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q4vQ4xO4Q4yO7S65g01bCS66Q4mQ10O1Q4nQ4oQ4oQ4pf4O6S67O7S68Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4uQ4vQ4wQ10Q1CQ1DO1O2S69O4Q4yO7S6:Q66Q4mQ10O1Q4nQ4oQ4oQ4pf5O6S6;O7S6<Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4}Q4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q69Q4~Q50O4Q4yO7S6=O6S6>Q4|Q4oO1Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q4vg01bgS6?Q10Q6?Q10Q4xQ4tQ10Q1JO2S6@O3Q4uO3O4Q4yO7O8O8O8Q52Q57pB2127pB2128pB2129pB012:i2P4__x2pB012Pi2Q4__p1pB012Qi2R4__p2pB012RS6Ap-0p-0Q10Q10Q1=Q1>Q1<f0O2S6Bf2O2S6CQ1=Q59f4O2S6DQ19Q10f3Q1<O3Q58pB1000S6EQ1>Q1<Q1PQ1Pf3Q1JO2Q1BQ1DO1O2S6FO2pB1000pB1000pB1000pB112:pB112PpB112QpB112RS6Gf0Q1>fpQ1LO2Q1AfJQ1rO2fpfJflp+01@p+01BO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212Mi2S6heq_dcpB212Si2T6heq_lipB212TQ1>Q1<Q5TO2eO2O6Q1=Q1AQ1<Q2:fvQ5TO2S6HO2Q1>Q6HQ1{O2O2Q5SQ10Q3;Q1OQ5FO1O1Q10Q1=Q1>Q1<Q29fxf0O2S6IO2Q1AQ6IQ1xQ1jQ2:fxf0O2O2O2O2pB012OfCQ5FQ5VQ5FQ4<Q10Q1Qf]O1O2Q19Q10f6Q1Qf]O1O3S6JeQ6JQ4<Q10Q4VO2Q19Q10f6Q4VO3S6KeQ6KQ4<Q10f{Q1PQ1;fsO1Q1jO2O1S6LO2Q19Q10f_Q6LO3S6MeQ6MQ4<Q10Q1PQ1kf|Q1;ftO1O1Q1oO2Q1pQ1kf|Q1PQ1;ftO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S6NO2Q19Q10f_Q6NO3S6OeQ6OQ4AQ1NQ1Of9O1fvO2Q1AQ4DQ1<f9O2Q3;fvO1O2S6PQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of9O1Q4Hf9O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf9f9Q4<Q10f9O2O<fvQ3;fvO1Q4<Q10Q3;fvO1O2O<flO4Q6PQ4AQ1NQ1OQ1PQ1Pf;Q1RO2Q1BQ1DO1O2S6QO1S6RfxO2Q1AQ4DQ1<Q6QO2Q3;fxO1O2S6SQ4FQ13Q10Q1NQ3;Q1AQ4GQ6RQ4HQ6QO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6QQ6QQ4<Q10Q6QO2O<fxQ3;fxO1Q4<Q10Q3;fxO1O2S6TO<fnO4Q6SQ4NfxO1Q1>Q1<Q3;fxO1O2Q4NfzO1Q1>Q1<Q3;fzO1O2S6UQ4OQ1<Q5eO2Q4QQ1=Q1AQ1<Q5eO2Q19Q10Q5fQ5eO3O2Q1=Q1>Q5eQ1<O2Q19Q10Q5fQ1<O3O2O2Q4DQ1<Q1PQ1Pf?Q1RO2Q1BQ1DO1O2S6VO2S6WQ10Q4OQ1<f?O2Q4QQ1=Q1AQ1<f?O2Q19Q10Q5hf?O3O2Q1=Q1>f?Q1<O2Q19Q10Q5hQ1<O3O2O2Q4DQ1<f@O2S6XQ10Q4WQ1jQ5jO2Q4XQ1>Q1<Q5kO2Q1AQ1<Q5mO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfEO2S6Yf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6YO2S6ZO2pB1000pB1126Q4WQ1jQ5rO2Q4XQ1>Q1<Q5tO2Q1AQ1<Q5wO2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01IQ3;Q1OQ1PQ1PfGQ1RO2Q1BQ1DO1O2S6[O1S6\O1O2S6]f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6]O2O2pB1000pB1126Q4WQ1jQ5xO2Q4XQ1>Q1<Q5yO2Q1AQ1<Q5{O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01JQ3;Q1OfHO1O1O2S6^f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6^O2S6_O2pB1000pB1126Q4WQ1jQ5|O2Q4XQ1>Q1<Q5}O2Q1AQ1<Q60O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efJO2S6`f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6`O2S6aO2pB1000pB1126Q6AQ6Gf0Q1>fqQ1LO2Q1AfKQ1rO2fqfKfmp+01Ap+01CO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1>Q1<Q5FO2eO2O6Q1=Q1>Q1<Q5GO2Q1AQ5GQ1xQ1jQ5HO2O2O2Q5SQ10Q3;Q1OQ1PQ1Pf7Q1RO2Q1BQ1DO1O2S6bO1O1Q10Q19Q12Q1UO1ffQ3?Q2:fyf0O2S6cQ29fyf0O2O2O3pB012OfCQ6bQ5VQ6bQ4<Q10Q1Qf^O1O2Q19Q10f7Q1Qf^O1O3S6deQ6dQ4<Q10Q1SQ1Mf^Q1BQ1DO1O2O1S6eO2Q19Q10f7Q6eO3S6feQ6fQ4<Q10f|Q1PQ1;ftO1Q1jO2O1S6gO2Q19Q10f`Q6gO3S6heQ6hQ4<Q10Q1PQ1kf}Q1;fuO1O1Q1oO2Q1pQ1kf}Q1PQ1;fuO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S6iO2Q19Q10f`Q6iO3S6jeQ6jQ4AQ1NQ1Of:O1fwO2Q1AQ4DQ1<f:O2Q3;fwO1O2S6kQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of:O1Q4Hf:O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf:f:Q4<Q10f:O2O<fwQ3;fwO1Q5aO<fmO4Q6kQ4AQ1NQ1OQ1PQ1Pf<Q1RO2Q1BQ1DO1O2S6lO1S6mfyO2Q1AQ4DQ1<Q6lO2Q3;fyO1O2S6nQ4FQ13Q10Q1NQ3;Q1AQ4GQ6mQ4HQ6lO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6lQ6lQ4<Q10Q6lO2O<fyQ3;fyO1Q4<Q10Q3;fyO1O2S6oO<foO4Q6nQ4NfyO1Q5bQ4Nf{O1Q1>Q1<Q3;f{O1O2S6pQ4OQ1<Q6VO2Q4QQ1=Q1AQ1<Q6VO2Q19Q10Q6WQ6VO3O2Q1=Q1>Q6VQ1<O2Q19Q10Q6WQ1<O3O2O2Q4DQ1<Q1PQ1Pf@Q1RO2Q1BQ1DO1O2S6qO2S6rQ10Q4OQ1<f@O2Q4QQ1=Q1AQ1<f@O2Q19Q10Q6Xf@O3O2Q1=Q1>f@Q1<O2Q19Q10Q6XQ1<O3O2O2Q4DQ1<fAO2S6sQ10Q4WQ1jQ5kO2Q4XQ1>Q1<Q5lO2Q1AQ1<Q6ZO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfFO2S6tf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6tO2S6uO2pB1000pB1126Q4WQ1jQ2:p+01GQ5sO2S6vO2Q4XQ1>Q1<Q2:p+01HQ5uO2S6wO2Q1AQ1<Q1xQ1jQ2:p+01IQ6[O2S6xO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01JQ1PQ1PfHQ1RO2Q1BQ1DO1O2S6yO2S6zf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6zO2S6{O2pB1000pB1126Q4WQ1jQ5yO2Q4XQ1>Q1<Q5zO2Q1AQ1<Q6_O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01KQ3;Q1OfIO1O1O2S6|f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6|O2S6}O2pB1000pB1126Q4WQ1jQ5}O2Q4XQ1>Q1<Q5~O2Q1AQ1<Q6aO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efKO2S6~f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ6~O2S70O2pB1000pB1126Q6AQ6Gf0Q1>frQ1LO2Q1AfLQ1rO2frfLfnp+01Bp+01DO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1>Q1<Q6bO2eO2O6Q19Q12Q1UO1feQ3?Q2:fxQ6bO2Q29fxQ6bO2O2O3Q5SQ10Q3;Q1Of7O1O1Q10Q1=Q1AQ1<Q6cO2Q1>Q6cQ1{O2O2pB012Of@f7Q5Vf7Q4<Q10Q1Qf_O1O2Q19Q10f8Q1Qf_O1O3S71eQ71Q4<Q10Q1SQ1Mf_Q1BQ1DO1O2O1S72O2Q19Q10f8Q72O3S73eQ73Q4<Q10f}Q1PQ1;fuO1Q1jO2O1S74O2Q19Q10faQ74O3S75eQ75Q4<Q10Q1PQ1kf~Q1;fvO1O1Q1oO2Q1pQ1kf~Q1PQ1;fvO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S76O2Q19Q10faQ76O3S77eQ77Q4AQ1NQ1Of;O1fxO2Q1AQ4DQ1<f;O2Q3;fxO1O2S78Q4FQ13Q10Q1NQ3;Q1AQ4GQ1Of;O1Q4Hf;O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf;f;Q4<Q10f;O2O<fxQ3;fxO1Q6TO<fnO4Q78Q4AQ1NQ1OQ5cO1S79fzO2Q1AQ5dQ3;fzO1O2S7:Q4FQ13Q10Q1NQ3;Q1AQ4GQ79Q4HQ5cO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5cQ5cQ4<Q10Q5cO2O<fzQ3;fzO1Q4<Q10Q3;fzO1O2S7;O<fpO4Q7:Q4NfzO1Q6UQ4Nf|O1Q1>Q1<Q3;f|O1O2S7<Q4OQ1<Q6qO2Q4QQ1=Q1AQ1<Q6qO2Q19Q10Q6rQ6qO3O2Q1=Q1>Q6qQ1<O2Q19Q10Q6rQ1<O3O2O2Q4DQ1<Q1PQ1PfAQ1RO2Q1BQ1DO1O2S7=O2S7>Q10Q4OQ1<fAO2Q4QQ1=Q1AQ1<fAO2Q19Q10Q6sfAO3O2Q1=Q1>fAQ1<O2Q19Q10Q6sQ1<O3O2O2Q4DQ1<fBO2S7?Q10Q4WQ1jQ5lO2Q4XQ1>Q1<Q6YO2Q1AQ1<Q6uO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfGO2S7@f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7@O2S7AO2pB1000pB1126Q4WQ1jQ6wO2Q4XQ1>Q1<Q6xO2Q1AQ1<Q6{O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01KQ1PQ1PfIQ1RO2Q1BQ1DO1O2S7BO2S7Cf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7CO2S7DO2pB1000pB1126Q4WQ1jQ5zO2Q4XQ1>Q1<Q6^O2Q1AQ1<Q6}O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01LQ3;Q1OfJO1O1O2S7Ef1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7EO2S7FO2pB1000pB1126Q4WQ1jQ5~O2S7GQ4XQ1>Q1<Q6`O2Q1AQ1<Q70O2pB1000pB1000S7HQ4YQ4ZQ4[Q1jQ1sQ2efLO2S7If1O3pB0000pB0126S7JQ4YQ4ZQ1>Q1<Q1xQ1jQ7IO2S7KO2pB1000pB1126S7Lp-0p-0Q10Q10Q4hQ4iO1Q12Q4iO1Q64Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ68Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ6<Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ6>Q4|Q4oO1Q65O8O8O8Q52Q57pB2127pB2128pB2129pB012:pB012PpB012QpB012RS7Mp-0p-0Q10Q10Q6CQ6DQ6EQ1>Q1<f3O2S7NpB1000pB1000pB1000pB112:pB112PpB112QpB112RS7Of0Q1>fsQ1LO2Q1AfLQ2aO2fsfLfgp+01Cp+01EO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1AQ1<Q2:fxf7O2S7PO2Q1>Q7PQ1{O2O2Q5SQ10Q3;Q1Of8O1O1Q10Q1=Q1>Q1<Q29fzf0O2S7QO2Q1AQ7QQ1xQ1jQ2:fzf0O2O2O2O2pB012Of=f8Q5Vf8Q4<Q10Q1Qf`O1O2Q19Q10f9Q1Qf`O1O3S7ReQ7RQ4<Q10Q1SQ1Mf`Q1BQ1DO1O2O1S7SO2Q19Q10f9Q7SO3S7TeQ7TQ4<Q10f~Q1PQ1;fvO1Q1jO2O1S7UO2Q19Q10fbQ7UO3S7VeQ7VQ4<Q10Q1PQ1kp+01@Q1;fwO1O1Q1oO2Q1pQ1kp+01@Q1PQ1;fwO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S7WO2Q19Q10fbQ7WO3S7XeQ7XQ4AQ1NQ1Of<O1fyO2Q1AQ4DQ1<f<O2Q3;fyO1O2S7YQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of<O1Q4Hf<O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf<f<Q4<Q10f<O2O<fyQ3;fyO1Q6oO<foO4Q7YQ4AQ1NQ1OQ5eO1S7Zf{O2Q1AQ5fQ3;f{O1O2S7[Q4FQ13Q10Q1NQ3;Q1AQ4GQ7ZQ4HQ5eO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5eQ5eQ4<Q10Q5eO2O<f{Q3;f{O1Q4<Q10Q3;f{O1O2S7\O<fqO4Q7[Q4Nf{O1Q6pQ4Nf}O1Q1>Q1<Q3;f}O1O2S7]Q4OQ1<Q7=O2Q4QQ1=Q1AQ1<Q7=O2Q19Q10Q7>Q7=O3O2Q1=Q1>Q7=Q1<O2Q19Q10Q7>Q1<O3O2O2Q4DQ1<Q1PQ1PfBQ1RO2Q1BQ1DO1O2S7^O2S7_Q10Q4OQ1<fBO2Q4QQ1=Q1AQ1<fBO2Q19Q10Q7?fBO3O2Q1=Q1>fBQ1<O2Q19Q10Q7?Q1<O3O2O2Q4DQ1<fCO2S7`Q10Q4WQ1jQ6YO2Q4XQ1>Q1<Q6tO2Q1AQ1<Q7AO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfHO2S7af1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7aO2S7bO2pB1000pB1126Q4WQ1jQ6xO2Q4XQ1>Q1<Q6zO2Q1AQ1<Q7DO2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01LQ1PQ1PfJQ1RO2Q1BQ1DO1O2S7cO2S7df1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7dO2S7eO2pB1000pB1126Q4WQ1jQ6^O2Q4XQ1>Q1<Q6|O2Q1AQ1<Q7FO2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01MQ3;Q1OfKO1O1O2S7ff1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7fO2O2pB1000pB1126Q4WQ1jQ6`O2Q4XQ1>Q1<Q6~O2Q1AQ1<Q7KO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efMO2S7gf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7gO2S7hO2pB1000pB1126Q7MQ7Of0Q1>ftQ1LO2Q1AfMQ2aO2ftfMfhp+01Dp+01FO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1>Q1<Q29fyf8O2S7iO2Q1AQ7iQ1xQ1jQ2:fyf8O2O2O2O2Q5SQ10Q3;Q1Of9O1O1Q10Q19Q12Q1UO1fdQ3?Q2:f{f0O2Q29f{f0O2O2O3pB012Of=f9Q5Vf9Q4<Q10Q1QfaO1O2Q19Q10f:Q1QfaO1O3S7jeQ7jQ4<Q10Q1SQ1MfaQ1BQ1DO1O2O1S7kO2Q19Q10f:Q7kO3S7leQ7lQ4<Q10p+01@Q1PQ1;fwO1Q1jO2O1S7mO2Q19Q10fcQ7mO3S7neQ7nQ4<Q10Q1PQ1kp+01AQ1;fxO1O1Q1oO2Q1pQ1kp+01AQ1PQ1;fxO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S7oO2Q19Q10fcQ7oO3S7peQ7pQ4AQ1NQ1Of=O1fzO2Q1AQ4DQ1<f=O2Q3;fzO1O2S7qQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of=O1Q4Hf=O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf=f=Q4<Q10f=O2O<fzQ3;fzO1Q7;O<fpO4Q7qQ4AQ1NQ1OQ6VO1S7rf|O2Q1AQ6WQ3;f|O1O2S7sQ4FQ13Q10Q1NQ3;Q1AQ4GQ7rQ4HQ6VO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6VQ6VQ4<Q10Q6VO2O<f|Q3;f|O1Q4<Q10Q3;f|O1O2S7tO<frO4Q7sQ4Nf|O1Q7<Q4Nf~O1Q1>Q1<Q3;f~O1O2S7uQ4OQ1<Q7^O2Q4QQ1=Q1AQ1<Q7^O2Q19Q10Q7_Q7^O3O2Q1=Q1>Q7^Q1<O2Q19Q10Q7_Q1<O3O2O2Q4DQ1<Q5nO2S7vQ10Q4OQ1<fCO2Q4QQ1=Q1AQ1<fCO2Q19Q10Q7`fCO3O2Q1=Q1>fCQ1<O2Q19Q10Q7`Q1<O3O2O2Q4DQ1<fDO2Q10Q4WQ1jQ6tO2Q4XQ1>Q1<Q7@O2Q1AQ1<Q7bO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfIO2S7wf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7wO2O2pB1000pB1126Q4WQ1jQ6zO2Q4XQ1>Q1<Q7CO2Q1AQ1<Q7eO2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01MQ1PQ1PfKQ1RO2Q1BQ1DO1O2S7xO2S7yf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7yO2O2pB1000pB1126Q7GQ7HQ7JQ7LQ4WQ1jQ2:p+01MfKO2S7zO2Q4XQ1>Q1<Q2:p+01NfLO2S7{O2Q1AQ1<Q1xQ1jQ2:p+01OfMO2S7|O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01PfNO2S7}f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ7}O2O2pB1000pB1126Q7MQ7Of0Q1>fuQ1LO2Q1AfNQ2aO2fufNfip+01Ep+01GO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q19Q12Q1UO1fcQ3?Q2:fzf9O2Q29fzf9O2O2O3Q5SQ10Q1sQ1yf;O2S7~Q10Q1=Q6BQ1>f0g01cJS80O2O2pB012OS81Q4<Q10Q1QfbO1O2Q19Q10f;Q1QfbO1O3S82eQ82Q4<Q10Q4^O2Q19Q10f;Q4^O3S83eQ83Q4<Q10p+01AQ1PQ1;fxO1Q1jO2O1S84O2Q19Q10fdQ84O3S85eQ85Q4<Q10Q1PQ1kp+01BQ1;fyO1O1Q1oO2Q1pQ1kp+01BQ1PQ1;fyO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S86O2Q19Q10fdQ86O3S87eQ87Q4AQ1NQ1Of>O1f{O2Q1AQ5gQ3;f{O1O2S88Q4FQ13Q10Q1NQ3;Q1AQ4GQ1Of>O1Q4Hf>O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf>f>Q4<Q10f>O2O<f{Q3;f{O1Q7\O<fqO4Q88Q4AQ1NQ1OQ6qO1S89f}O2Q1AQ6rQ3;f}O1O2S8:Q4FQ13Q10Q1NQ3;Q1AQ4GQ89Q4HQ6qO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6qQ6qQ4<Q10Q6qO2O<f}Q3;f}O1Q4<Q10Q3;f}O1O2O<fsO4Q8:Q4Nf}O1Q7]Q4Ng01dkS8;Q13Q1OfBO1Q1tQ1ZO4S8<O1Q1>Q1<Q3;Q8<O1O2Q4NQ8;Q13Q1OfBO1Q2eQ1ZO4S8=O1Q1>Q1<Q3;Q8=O1O2Q4NQ8;Q13Q1OfDO1Q1yQ1ZO4S8>O1Q1>Q1<Q3;Q8>O1O2Q4Np+01CO1Q1>Q1<Q3;p+01CO1O2S8?Q4NQ8;Q13Q1OfEO1Q2bQ1ZO4S8@O1Q1>Q1<Q3;Q8@O1O2Q4OQ1<Q6[O2S8AQ4QQ1=Q1AQ1<Q6[O2Q19Q10Q4DQ1<Q6[O2S8BQ6[O3O2Q1=Q1>Q6[Q1<O2Q19Q10Q8BQ1<O3O2O2S8CQ4DQ1<Q6yO2S8DQ10Q4OQ1<fHO2S8EQ4QQ1=Q1AQ1<fHO2Q19Q10Q4DQ1<fHO2S8FfHO3O2Q1=Q1>fHQ1<O2Q19Q10Q8FQ1<O3O2O2S8GQ4DQ1<fIO2S8HQ10Q4WQ1jQ3;Q8;Q13Q1OfJO1Q2eQ1ZO4S8IO1S8JO2Q4XQ1>Q1<Q3;Q8;Q13Q1OfKO1Q2eQ1ZO4O1S8KO2Q1AQ1<Q1xQ1jQ3;Q8;Q13Q1OfLO1Q2eQ1ZO4O1S8LO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ3;Q8;Q13Q1OfMO1Q2eQ1ZO4O1S8Mf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ8MO2S8NO2pB1000pB1126Q4WQ1jQ2:p+01OQ1PQ1PfMQ1RO2Q1BQ1DO1O2S8OO2S8PO2S8QQ4XQ1>Q1<Q2:p+01PQ1PQ1PfNQ1RO2Q1BQ1DO1O2S8RO2S8SO2Q1AQ1<Q1xQ1jQ2:p+01QQ1PQ1PfOQ1RO2Q1BQ1DO1O2S8TO2S8UO2S8VO2pB1000pB1000S8WQ4YQ4ZQ4[Q1jQ2:p+01RQ1PQ1PfPQ1RO2Q1BQ1DO1O2S8XO2S8Yf1O3pB0000pB0126S8ZQ4YQ4ZQ1>Q1<Q1xQ1jQ8YO2S8[O2pB1000pB1126S8\Q4WQ1jQ7}O2Q4XQ1>Q1<Q2:p+01QfOO2S8]O2Q1AQ1<Q1xQ1jQ2:p+01RfPO2S8^O2S8_O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01SfQO2S8`f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ8`O2S8aO2pB1000pB1126Q4WQ1jQ3;Q8;Q13Q1OfQO1Q1yQ1ZO4O1O2Q4XQ1>Q1<Q3;Q8;Q13Q1OfRO1Q1yQ1ZO4O1S8bO2Q1AQ1<Q1xQ1jQ3;Q8;Q13Q1OfSO1Q1yQ1ZO4O1S8cO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ3;Q8;Q13Q1OfTO1Q1yQ1ZO4O1S8df1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ8dO2S8eO2pB1000pB1126p-0Q10Q10Q4hQ4iO1Q12Q4iO1Q64Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ65Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4xQ4vQ4tQ10Q1{O2O4Q4yO7S8fQ4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ6:Q67O7S8gQ4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ6>Q4|Q4oO1Q4qQ4mQ10O1Q4nQ4oQ4oQ4pQ65Q8fO7O8O8S8hO8O8Q52Q57pB2127pB2128pB2129pB012:pB012PpB012QS8ip-0Q10Q10Q6BQ1>f1Q1{O2Q1=Q1>Q1BQ1DO1f3O2S8jf4O2Q19Q10f4Q1<O3Q58pB1000S8kQ1=Q1>Q1<f4O2Q1>f4Q1{O2O2pB1000pB1000pB1000pB1000pB112:pB112PpB112QS8lf0Q1>fzQ1LO2fzQ8df?fqp+01Jp+01LO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212Gi2U5cstr4pB212Ui2V5cstr3pB212Vi2W5cstr2pB212Wi2X5cstr1pB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q7~O2Q1>Q7~Q80O2O2eQ2?f;O1g01eGS8mf;f]O2O6Q1=Q1>Q1<Q2?f;O1O2Q1>Q2?f;O1Q80O2O2Q5SQ10Q1sQ2ef;O2S8nQ81Q4<Q10Q1QfcO1O2S8oQ19Q10f<Q1QfcO1O3S8peQ8pQ4<Q10Q4_O2S8qQ19Q10f<Q4_O3S8reQ8rQ4<Q10p+01BQ1PQ1;fyO1Q1jO2O1S8sO2S8tQ19Q10feQ8sO3S8ueQ8uQ4<Q10Q1PQ1kp+01CQ1;fzO1O1Q1oO2Q1pQ1kp+01CQ1PQ1;fzO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S8vO2S8wQ19Q10feQ8vO3S8xeQ8xQ4AQ1NQ1Of?O1f|O2S8yQ1AQ5hQ3;f|O1O2S8zQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of?O1Q4Hf?O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4Jf?f?Q4<Q10f?O2O<S8{f|Q3;f|O1Q7tO<frO4Q8zQ4AQ1NQ1OQ7=O1S8|f~O2S8}Q1AQ7>Q3;f~O1O2S8~Q4FQ13Q10Q1NQ3;Q1AQ4GQ8|Q4HQ7=O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ7=Q7=Q4<Q10Q7=O2O<S90f~Q3;f~O1Q4<Q10Q3;f~O1O2S91O<ftO4Q8~Q4Nf~O1Q7uQ4NQ8;Q13Q1OfCO1Q1tQ1ZO4S92O1Q1>Q1<Q3;Q92O1O2Q4NQ8;Q13Q1OfCO1Q2eQ1ZO4S93O1Q1>Q1<Q3;Q93O1O2Q4NQ8;Q13Q1OfEO1Q1yQ1ZO4S94O1Q1>Q1<Q3;Q94O1O2Q4Np+01DO1Q1>Q1<Q3;p+01DO1O2S95Q4NQ8;Q13Q1OfFO1Q2bQ1ZO4S96O1Q1>Q1<Q3;Q96O1O2Q4OQ1<Q6yO2Q4QQ1=Q1AQ1<Q6yO2Q19Q10Q8DQ6yO3O2Q1=Q1>Q6yQ1<O2Q19Q10Q8DQ1<O3O2O2Q4DQ1<Q7BO2Q10Q4OQ1<fIO2Q4QQ1=Q1AQ1<fIO2Q19Q10Q8HfIO3O2Q1=Q1>fIQ1<O2Q19Q10Q8HQ1<O3O2O2Q4DQ1<fJO2Q10Q4WQ1jQ8KO2Q4XQ1>Q1<Q8LO2Q1AQ1<Q8NO2pB1000pB1000Q4YQ4ZQ4[Q1jQ3;Q8;Q13Q1OfNO1Q2eQ1ZO4O1S97f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ97O2O2pB1000pB1126Q4WQ1jQ8SO2Q4XQ1>Q1<Q8UO2Q1AQ1<Q8[O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01SQ1PQ1PfQQ1RO2Q1BQ1DO1O2S98O2S99f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ99O2O2pB1000pB1126Q4WQ1jQ8]O2Q4XQ1>Q1<Q8^O2Q1AQ1<Q8aO2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01TfRO2S9:f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9:O2O2pB1000pB1126Q4WQ1jQ8bO2Q4XQ1>Q1<Q8cO2Q1AQ1<Q8eO2pB1000pB1000Q4YQ4ZQ4[Q1jQ3;Q8;Q13Q1OfUO1Q1yQ1ZO4O1S9;f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9;O2O2pB1000pB1126Q8iQ8lf0Q1>f{Q1LO2S9<f{Q3;Q8;Q13Q1OfTO1Q2eQ1ZO4O1S9=f@fjp+01Kp+01MO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212UpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q8nO2Q1>Q8nQ80O2O2eQ2;f;O1g01fhS9>f;Q8oQ8pQ8qQ8rQ8tQ8uQ8wQ8xQ4AQ8yQ8zQ4FQ13Q10Q1NQ3;Q1AQ4GQ1Of?O1Q5hQ8{f|Q3;f|O1Q7tO<frO4Q8zQ4AQ8}Q8~Q4FQ13Q10Q1NQ3;Q1AQ4GQ8|Q7>Q90f~Q3;f~O1Q91O<ftO4Q8~Q4Nf~O1Q7uQ4Np+01AO1Q1>Q1<Q3;p+01AO1O2S9?Q4OQ1<Q5pO2Q4QQ1=Q1AQ1<Q5pO2Q19Q10Q4DQ1<Q5pO2S9@Q5pO3O2Q1=Q1>Q5pQ1<O2Q19Q10Q9@Q1<O3O2O2Q4DQ1<Q5sO2Q10Q4OQ1<fEO2Q4QQ1=Q1AQ1<fEO2Q19Q10Q4DQ1<fEO2S9AfEO3O2Q1=Q1>fEQ1<O2Q19Q10Q9AQ1<O3O2O2Q4DQ1<fFO2S9BQ10Q4WQ1jQ7aO2Q4XQ1>Q1<Q7wO2Q1AQ1<Q1xQ1jQ1sQ1yfJO2S9CO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfKO2S9Df1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9DO2O2pB1000pB1126Q4WQ1jQ7dO2Q4XQ1>Q1<Q7yO2Q1AQ1<Q1xQ1jQ2:p+01NQ1PQ1PfLQ1RO2Q1BQ1DO1O2S9EO2S9FO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ8Pf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ8PO2O2pB1000pB1126Q4WQ1jQ6~O2Q4XQ1>Q1<Q7IO2Q1AQ1<Q7hO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efNO2S9Gf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9GO2O2pB1000pB1126Q4WQ1jQ7|O2Q4XQ1>Q1<Q7}O2Q1AQ1<Q1xQ1jQ8]O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ8^f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q8_O2pB1000pB1126p-0Q10Q10Q4hQ4iO1Q12Q4iO1Q64Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ65Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4xg01hIS9HQ4tQ10Q2aO2O4Q4yO7O7S9IQ4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ8gQ4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ6>Q4|Q4oO1Q9IO8O8O8Q52Q53f0f2Q55Q56O4pB2127pB2128pB2129pB012:pB012PpB012QS9Jp-0Q10Q10Q1=Q6BQ1Af0Q2aO2O2Q1=Q59f3O2S9KQ6EQ1=Q7NQ1Af3Q2aO2O2pB1000pB1000pB1000pB112:pB112PpB112QS9Lf0Q1>fwQ1LO2fwfPfkp+01Gp+01IO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1>Q1<Q2;f;O1O2Q1>Q2;f;O1Q80O2O2g01i0Q2?f=O1Q1<O2g01iPS9MQ19Q10Q2?f=O1Q1<O3S9NQ18Q9NO1O2Q9MQ19Q10Q2?f>O1Q1<O3S9OQ18Q9OO1Q4QQ19Q10Q2?f?O1Q1<O3S9PQ1=Q1>Q1<Q1MffQ2Cf?O1O2S9QO2Q1AQ9QQ1xQ1jQ2?f?O1O2O2O2O2f0Q9Pg01j0Q19Q10Q2?f@O1Q1<O3S9RQ1=Q1>Q1<Q1MfgQ2Cf@O1O2S9SO2Q1AQ9SQ1xQ1jQ2?f@O1O2O2O2S9Tf0O3i2Y2E0pB012Yf0O1Q18Q9PO1g01jJS9UQ9RQ9TQ5SQ10Q1sQ1yf@O2S9VQ10Q1AQ1<f0O2S9WpB012Og01jdS9XQ10Q2?f@O1Q10Q18Q19Q10f0Q1<O3S9YO1pB012Of0Q9VQ8mf@fbO2S9ZO6Q18Q19Q10Q9VQ1<O3O1Q9XQ10Q2?fAO1Q81f5Q5iQ8mfAfcO2O6Q1=Q1>Q1<Q5iO2Q1>Q5iQ80O2O2Q9XQ10Q2?fBO1Q10Q19Q1WQ4;Q1tQ1yQ1OfCO1Q1OQ1PfjQ1vO2O1O4Q1`Q12Q1UO1Q3?f0Q1MfjQ2CfCO1O2S9[O2O2O3pB012OfDQ5jQ8mfBfdO2S9\O6Q19Q1WQ4;Q1tQ1yQ1OfBO1Q1OQ1PfiQ1vO2S9]O1S9^O4Q1`Q12Q1UO1Q3?Q5jQ1MfiQ2CfBO1O2S9_O2O2O3Q4<Q10Q1QfjO1O2Q19Q10fCQ1QfjO1O3S9`eQ9`Q4<Q10Q1SQ1MfjQ1BQ1DO1O2O1S9aO2Q19Q10fCQ9aO3S9beQ9bQ4<Q10p+01IQ1PQ1;p+01AO1Q1jO2O1S9cO2Q19Q10flQ9cO3S9deQ9dQ4<Q10Q1PQ1kp+01JQ1;p+01BO1O1Q1oO2Q1pQ1kp+01JQ1PQ1;p+01BO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S9eO2Q19Q10flQ9eO3S9feQ9fQ4AQ1NQ1OfFO1p+01DO2Q1AQ9BQ3;p+01DO1O2S9gQ4FQ13Q10Q1NQ3;Q1AQ4GQ1OfFO1Q4HfFO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfFfFQ4<Q10fFO2O<p+01DQ3;p+01DO1Q4<Q10Q3;p+01DO1O2O<fyO4Q9gQ4AQ1NQ1OQ6yO1S9hp+01FO2Q1AQ8DQ3;p+01FO1O2S9iQ4FQ13Q10Q1NQ3;Q1AQ4GQ9hQ4HQ6yO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6yQ6yQ4<Q10Q6yO2O<p+01FQ3;p+01FO1Q4<Q10Q3;p+01FO1O2O<f{O4Q9iQ4Np+01FO1Q1>Q1<Q3;p+01FO1O2Q4NQ8;Q13Q1OfJO1Q1tQ1ZO4S9jO1Q1>Q1<Q3;Q9jO1O2Q4NQ8IO1Q1>Q1<Q8JO2Q4NQ8;Q13Q1OfLO1Q1yQ1ZO4S9kO1Q1>Q1<Q3;Q9kO1O2Q4Np+01KO1Q1>Q1<Q3;p+01KO1O2Q4NQ8;Q13Q1OfMO1Q2bQ1ZO4S9lO1Q1>Q1<Q3;Q9lO1O2Q4OQ1<Q8TO2Q4QQ1=Q1AQ1<Q8TO2Q19Q10Q4DQ1<Q8TO2S9mQ8TO3O2Q1=Q1>Q8TQ1<O2Q19Q10Q9mQ1<O3O2O2Q4DQ1<Q8XO2Q10Q4OQ1<fPO2Q4QQ1=Q1AQ1<fPO2Q19Q10Q4DQ1<fPO2S9nfPO3O2Q1=Q1>fPQ1<O2Q19Q10Q9nQ1<O3O2O2Q4DQ1<fQO2Q10Q4WQ1jQ3;Q8;Q13Q1OfRO1Q2eQ1ZO4O1S9oO2Q4XQ1>Q1<Q3;Q8;Q13Q1OfSO1Q2eQ1ZO4O1S9pO2Q1AQ1<Q1xQ1jQ9=O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ3;Q8;Q13Q1OfUO1Q2eQ1ZO4O1S9qf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9qO2O2pB1000pB1126Q4WQ1jQ2:p+01WQ1PQ1PfUQ1RO2Q1BQ1DO1O2S9rO2S9sO2Q4XQ1>Q1<Q2:p+01XQ1PQ1PfVQ1RO2Q1BQ1DO1O2O2S9tO2Q1AQ1<Q1xQ1jQ2:p+01YQ1PQ1PfWQ1RO2Q1BQ1DO1O2O2S9uO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01ZQ1PQ1PfXQ1RO2Q1BQ1DO1O2S9vO2S9wf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9wO2O2pB1000pB1126Q4WQ1jQ2:p+01XfVO2S9xO2Q4XQ1>Q1<Q2:p+01YfWO2S9yO2Q1AQ1<Q1xQ1jQ2:p+01ZfXO2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01[fYO2S9zf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9zO2O2pB1000pB1126Q4WQ1jQ3;Q8;Q13Q1OfYO1Q1yQ1ZO4O1S9{O2Q4XQ1>Q1<Q3;Q8;Q13Q1OfZO1Q1yQ1ZO4O1S9|O2Q1AQ1<Q1xQ1jQ3;Q8;Q13Q1Of[O1Q1yQ1ZO4O1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ3;Q8;Q13Q1Of\O1Q1yQ1ZO4O1S9}f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9}O2O2pB1000pB1126p-0p-0Q10Q10Q4hQ4iO1Q12Q4iO1Q64Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ51Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ68Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ6<Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ6>Q4|Q4oO1Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q9HQ4xO4Q4yO7S9~O8O8O8O8Q52Q57pB2127pB2128pB2129pB012:pB012PpB012QpB012Rp-0p-0Q10Q10Q9YQ58pB1000Q1=Q1>Q1<f1O2f3O2Q1=Q8jf5O2Q8kQ1AQ1<f4O2pB1000pB1000pB1000pB1000pB112:pB112PpB112QpB112Rf0Q1>p+01CQ1LO2Q1>Q9}Q80O2p+01CQ9}fKfJp+01Rp+01TO8pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212UpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1AQ1<Q5kO2ei2Z4HexLpB212Zi2[3HwLpB212[i2\3HnepB212\Q2?f@O1Q9ZO6Q1AQ1<Q2?f@O1O2Q5SQ10Q1sQ1tfAO2Q10Q1=Q1>f0Q9]O2Q1AQ9]Q1Pf0Q1xQ1jQ5jO2S:0O2O2O2pB012Of_Q1PQ2CfAO1Q1vO2S:1g01kBfAfcf0O3O6Q1=Q1>Q:1Q1PfhQ1vO2S:2O2Q1AQ:2Q1PQ:1Q1xQ1jQ5iO2O2O2O2Q5SQ10Q5jQ10Q1=Q1>Q1<Q9[O2Q1AQ9[Q1xQ1jf0O2S:3O2O2pB012OQ4<Q10Q1QfiO1O2Q19Q10fBQ1QfiO1O3S:4eQ:4Q4<Q10Q1SQ1MfiQ1BQ1DO1O2O1S:5O2Q19Q10fBQ:5O3S:6eQ:6Q4<Q10p+01HQ1PQ1;p+01@O1Q1jO2O1S:7O2Q19Q10fkQ:7O3S:8eQ:8Q4<Q10Q1PQ1kp+01IQ1;p+01AO1O1Q1oO2Q1pQ1kp+01IQ1PQ1;p+01AO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S:9O2Q19Q10fkQ:9O3S::eQ::Q4AQ1NQ1OfEO1p+01CO2Q1AQ9AQ3;p+01CO1O2S:;Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfEO1Q4HfEO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfEfEQ4<Q10fEO2O<p+01CQ3;p+01CO1Q4<Q10Q3;p+01CO1O2O<fxO4Q:;Q4AQ1NQ6\p+01EO2Q1AQ8BQ3;p+01EO1O2S:<Q4FQ13Q10Q1NQ3;Q1AQ4GQ6\Q4HQ6[O1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ6[Q6[Q4<Q10Q6[O2O<p+01EQ3;p+01EO1Q4<Q10Q3;p+01EO1O2O<fzO4Q:<Q4Np+01EO1Q1>Q1<Q3;p+01EO1O2Q4NQ8;Q13Q1OfHO1Q2eQ1ZO4S:=O1Q1>Q1<Q3;Q:=O1O2Q4NQ8;Q13Q1OfJO1Q1yQ1ZO4S:>O1Q1>Q1<Q3;Q:>O1O2Q4Np+01IO1Q1>Q1<Q3;p+01IO1O2Q4NQ8;Q13Q1OfKO1Q2bQ1ZO4S:?O1Q1>Q1<Q3;Q:?O1O2Q4OQ1<Q8OO2Q4QQ1=Q1AQ1<Q8OO2Q19Q10Q4DQ1<Q8OO2S:@Q8OO3O2Q1=Q1>Q8OQ1<O2Q19Q10Q:@Q1<O3O2O2Q4DQ1<Q8RO2S:AQ10Q4OQ1<fNO2Q4QQ1=Q1AQ1<fNO2Q19Q10Q4DQ1<fNO2S:BfNO3O2Q1=Q1>fNQ1<O2Q19Q10Q:BQ1<O3O2O2Q4DQ1<fOO2Q10Q4WQ1jQ3;Q8;Q13Q1OfPO1Q2eQ1ZO4O1S:CO2Q4XQ1>Q1<Q3;Q8;Q13Q1OfQO1Q2eQ1ZO4O1O2Q1AQ1<Q1xQ1jQ9oO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ9pf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9pO2O2pB1000pB1126Q4WQ1jQ2:p+01UQ1PQ1PfSQ1RO2Q1BQ1DO1O2S:DO2S:EO2Q4XQ1>Q1<Q2:p+01VQ1PQ1PfTQ1RO2Q1BQ1DO1O2S:FO2S:GO2Q1AQ1<Q1xQ1jQ9sO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ9tf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9tO2O2pB1000pB1126Q4WQ1jQ2:p+01VfTO2S:HO2S:IQ4XQ1>Q1<Q2:p+01WfUO2S:JO2Q1AQ1<Q1xQ1jQ9xO2S:KO2pB1000pB1000S:LQ4YQ4ZQ4[Q1jQ9yf1O3pB0000pB0126S:MQ4YQ4ZQ1>Q1<Q1xQ1jQ9yO2O2pB1000pB1126S:NQ4WQ1jQ3;Q8;Q13Q1OfWO1Q1yQ1ZO4O1S:OO2Q4XQ1>Q1<Q3;Q8;Q13Q1OfXO1Q1yQ1ZO4O1S:PO2Q1AQ1<Q1xQ1jQ9{O2S:QO2pB1000pB1000Q4YQ4ZQ4[Q1jQ9|f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ9|O2S:RO2pB1000pB1126p-0Q10Q10Q10Q10Q4hQ4iO1Q12Q4iO1Q61Q10Q61Q10Q4jQ10f4O2S:Sf2Q63Q10O1O4f1Q4jQ10f3O2S:TO4Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q6?Q10Q69Q4tQ10Q1vO2S:UO3S:VQ4vQ6?Q10Q4xQ:UO3S:WO4Q4yO7Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q:WQ9HQ6?Q10Q:VQ4wQ10Q1lQ1DO1O2S:XO3O4Q4yO7O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4uQ4vQ4wQ10Q1EO2S:YO4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pf6O6O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4}Q4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q:YQ4~Q50O4Q4yO7O6Q4|Q4oO1Q4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q4vg01ldS:ZQ10Q4xQ69O3S:[O4Q4yO7Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q:[Q9HQ:XO4Q4yO7O7O8O8O8Q52Q57pB2127pB2128pB2129pB012:pB012Pi2]4__x3pB012]i2^4__x4pB012^pB012Qp-0Q10Q10Q10Q10Q1=Q1>Q1wQ1Pf0Q1vO2S:\O2Q1AQ:\Q1PQ1wf2O2O2O2Q1=Q1>Q1BQ1DO1f4O2f5O2Q19Q10f5Q1<O3Q58pB1000Q1=Q1>Q1<Q1Mf3f4O2S:]O2Q1AQ:]f5O2O2pB1000pB1000pB1000pB112:pB112PpB112]pB112^pB112Qf0Q1>p+01AQ1LO2p+01AQ:RQ2CfZO1p+01BfHp+01Pp+01RO8pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212GpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q9_O2Q1AQ9_Q:0O2O2eQ2?fBO1Q9\O6i2_7HlrangepB212_i2`3HexpB212`O3pB012\f0O1i2a1ei2b1nn200112400021012a1112bpB2124Q4QQ9NQ1=Q1>Q1<Q1MfdQ2Cf=O1O2S:^O2Q1AQ:^Q1xQ1jQ2?f=O1O2O2O2O2Q9UQ19Q10Q2;f=O1Q1<O3S:_Q1=Q1>Q1<Q1MQ4`Q2Ef=O1O2S:`O2Q1AQ:`Q1xQ1jQ2;f=O1O2O2O2S:aQ5SQ10Q1sQ2bf=O2Q10Q1=Q1>f0Q1PQ4bQ1BQ1DO1O2S:bO2Q1AQ:bQ1Pf0Q1xQ1jQ1sQ2ef>O2S:cO2S:dO2O2O2pB012OfTQ1PQ2Ef=O1Q1BQ1DO1O2S:eg01mGf=Q4<Q10Q1QfeO1O2Q19Q10f>Q1QfeO1O3Q4<Q10Q4cO2Q19Q10f>Q4cO3Q4<Q10p+01DQ1PQ1;f{O1Q1jO2O1S:fO2Q19Q10fgQ:fO3Q4<Q10Q1PQ1kp+01EQ1;f|O1O1Q1oO2Q1pQ1kp+01EQ1PQ1;f|O1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S:gO2Q19Q10fgQ:gO3Q4AQ1NQ1OfAO1f~O2Q1AQ6sQ3;f~O1O2S:hQ4FQ13Q10Q1NQ3;Q1AQ4GQ1OfAO1Q6sQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfAfAQ4<Q10fAO2O<f~Q3;f~O1Q91O<ftO4Q:hQ4AQ1NQ5op+01AO2Q1AQ7vQ3;p+01AO1O2S:iQ4FQ13Q10Q1NQ3;Q1AQ4GQ5oQ7vQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5nQ5nQ4<Q10Q5nO2O<p+01AQ3;p+01AO1Q4<Q10Q3;p+01AO1O2O<fvO4Q:iQ4Np+01AO1Q9?Q4Np+01CO1Q8?Q4OQ1<Q5uO2Q4QQ1=Q1AQ1<Q5uO2Q19Q10Q4DQ1<Q5uO2S:jQ5uO3O2Q1=Q1>Q5uQ1<O2Q19Q10Q:jQ1<O3O2O2Q8BQ10Q4OQ1<fGO2Q4QQ1=Q1AQ1<fGO2Q19Q10Q4DQ1<fGO2S:kfGO3O2Q1=Q1>fGQ1<O2Q19Q10Q:kQ1<O3O2O2Q8FQ10Q4WQ1jQ9CO2Q4XQ1>Q1<Q9DO2Q1AQ1<Q1xQ1jQ1sQ1yfLO2S:lO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfMO2S:mf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ:mO2S:nO2pB1000pB1126Q4WQ1jQ9FO2Q4XQ1>Q1<Q8PO2Q1AQ1<Q1xQ1jQ8SO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ8Uf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q8VO2pB1000pB1126Q4WQ1jQ2?fNO1O2Q4XQ1>Q1<Q2?fOO1O2Q1AQ1<Q1xQ1jQ2?fPO1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2?fQO1f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ2?fQO1O2S:oO2pB1000pB1126Q4WQ1jQ1sQ2efOO2O2Q4XQ1>Q1<Q1sQ2efPO2S:pO2Q1AQ1<Q1xQ1jQ1sQ2efQO2S:qO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efRO2S:rf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ:rO2S:sO2pB1000pB1126Q4WQ1jQ8`O2Q4XQ1>Q1<Q9:O2Q1AQ1<Q1xQ1jQ2:p+01UfSO2S:tO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ:Hf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ:HO2S:uO2pB1000pB1126Q9JQ9Lf0Q9<f{fTfop+01Kp+01MO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212Ci2c7__sat27pB212ci2d7__sat28pB212dpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6Q1=Q1>Q:eQ1PQ4`Q1BQ1DO1O2S:vO2Q1AQ:vQ1PQ:eQ1xQ1jQ1sQ2ef=O2O2O2O2O2Q5SQ10Q:cQ10Q1=Q1>Q1<Q1MQ4eQ2Ef?O1O2S:wO2Q1AQ:wQ:3O2O2pB012OQ4<Q10Q1QffO1O2S:xQ19Q10f?Q1QffO1O3S:yeS:zQ:yQ4<Q10Q4fO2S:{Q19Q10f?Q4fO3S:|eS:}Q:|Q4<Q10p+01EQ1PQ1;f|O1Q1jO2O1S:~O2S;0Q19Q10fhQ:~O3S;1eS;2Q;1Q4<Q10Q1PQ1kp+01FQ1;f}O1O1Q1oO2Q1pQ1kp+01FQ1PQ1;f}O1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S;3O2S;4Q19Q10fhQ;3O3S;5eS;6Q;5Q4AQ1NQ1OfBO1p+01@O2S;7Q1AQ7?Q3;p+01@O1O2S;8Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfBO1Q4HfBO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfBfBQ4<Q10fBO2O<S;9p+01@Q3;p+01@O1Q4<Q10Q3;p+01@O1O2S;:O<fuO4S;;Q;8Q4AQ1NQ5qp+01BO2S;<Q1AQ9@Q3;p+01BO1O2S;=Q4FQ13Q10Q1NQ3;Q1AQ4GQ5qQ4HQ5pO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ5pQ5pQ4<Q10Q5pO2O<S;>p+01BQ3;p+01BO1Q4<Q10Q3;p+01BO1O2S;?O<fwO4S;@Q;=Q4Np+01BO1Q1>Q1<Q3;p+01BO1O2S;AQ4NQ8;Q13Q1OfFO1Q1tQ1ZO4S;BO1Q1>Q1<Q3;Q;BO1O2Q4NQ8;Q13Q1OfFO1Q2eQ1ZO4S;CO1Q1>Q1<Q3;Q;CO1O2Q4NQ8;Q13Q1OfHO1Q1yQ1ZO4S;DO1Q1>Q1<Q3;Q;DO1O2Q4Np+01GO1Q1>Q1<Q3;p+01GO1O2Q4OQ1<Q7cO2Q4QQ1=Q1AQ1<Q7cO2Q19Q10Q4DQ1<Q7cO2S;EQ7cO3O2Q1=Q1>Q7cQ1<O2Q19Q10Q;EQ1<O3O2O2Q4DQ1<Q7xO2Q10Q4OQ1<fKO2Q4QQ1=Q1AQ1<fKO2Q19Q10Q4DQ1<fKO2S;FfKO3O2Q1=Q1>fKQ1<O2Q19Q10Q;FQ1<O3O2O2Q4DQ1<fLO2S;GQ10Q4WQ1jQ8MO2Q4XQ1>Q1<Q97O2Q1AQ1<Q1xQ1jQ3;Q8;Q13Q1OfOO1Q2eQ1ZO4O1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ:Cf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ:CO2O2pB1000pB1126Q4WQ1jQ8YO2Q4XQ1>Q1<Q99O2Q1AQ1<Q1xQ1jQ2:p+01TQ1PQ1PfRQ1RO2Q1BQ1DO1O2S;HO2S;IO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ:Ef1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ:EO2O2pB1000pB1126Q4WQ1jQ2?fRO1O2Q4XQ1>Q1<Q2?fSO1O2Q1AQ1<Q1xQ1jQ2?fTO1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2?fUO1f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ2?fUO1O2O2pB1000pB1126Q4WQ1jQ:tO2Q4XQ1>Q1<Q:HO2Q1AQ1<Q1xQ1jQ:JO2S;JO2pB1000pB1000Q4YQ4ZQ4[Q1jQ9xf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q:KO2pB1000pB1126Q4WQ1jQ3;Q8;Q13Q1OfVO1Q1yQ1ZO4O1O2Q4XQ1>Q1<Q:OO2Q1AQ1<Q1xQ1jQ:PO2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ9{f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q:QO2pB1000pB1126p-0Q10Q10Q10Q4hQ4iO1Q12Q4iO1Q61Q10Q62f1Q:TO4Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q6?Q10Q69Q4uO3S;KQ4vQ6?Q10Q:ZQ10Q4xQ4uO3S;LQ4uO3S;MO4Q4yO7Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q;MQ9HQ6?Q10Q;KQ:XO3O4Q4yO7O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4zQ6;O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ51Q4|Q4oO1Q4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q4vQ:ZQ10Q;LQ69O3S;NO4Q4yO7Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q;NQ9HQ:XO4Q4yO7O7O8O8O8Q52Q57pB2127pB2128pB2129pB012:pB012PpB012]pB012Qp-0Q10Q10Q10Q1=Q1>Q1Pf1Q1BQ1DO1O2S;OQ1PQ1Mf0Q1BQ1DO1O2Q1BQ1DO1O2S;PO2Q1AQ;PQ1PQ;Of2O2O2O2Q1=Q1>Q1BQ1DO1f1O2f4O2Q19Q10f2Q1<O3S;QQ58pB1000Q1=Q1>Q1<Q1MQ2<f4O2S;RO2Q1AQ;Rf5O2O2pB1000pB1000pB1000pB112:pB112PpB112]pB112Qf0Q1>p+01@Q1LO2Q1xQ1jQ3;Q8;Q13Q1OfXO1Q2eQ1ZO4O1O2Q2EfXO1p+01@fJp+01Op+01QO7pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212DpB212EpB212FpB212GpB212VpB212WpB212XpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q1MQ4bQ2Ef>O1O2S;SO2Q1AQ;SQ:dO2O2eQ2;f>O1Q9>f>Q:xQ:yQ:{Q:|Q;0Q;1Q;4Q;5Q4AQ;7Q;8Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfBO1Q7?Q;9p+01@Q3;p+01@O1Q;:O<fuO4Q;8Q4AQ;<Q;=Q4FQ13Q10Q1NQ3;Q1AQ4GQ5qQ9@Q;>p+01BQ3;p+01BO1Q;?O<fwO4Q;=Q4Np+01BO1Q;AQ4Np+01DO1Q95Q8AQ8CQ8DQ10Q8EQ8GQ8HQ10Q4WQ1jQ9DO2S;TQ4XQ1>Q1<Q:lO2Q1AQ1<Q:nO2pB1000pB1000S;UQ4YQ4ZQ4[Q1jQ1sQ1yfNO2S;Vf1O3pB0000pB0126S;WQ4YQ4ZQ1>Q1<Q1xQ1jQ;VO2O2pB1000pB1126S;XQ8QQ8WQ8ZQ8\Q4WQ1jQ2?fOO1O2S;YQ4XQ1>Q1<Q2?fPO1O2Q1AQ1<Q:oO2pB1000pB1000S;ZQ4YQ4ZQ4[Q1jQ2?fRO1f1O3pB0000pB0126S;[Q4YQ4ZQ1>Q1<Q1xQ1jQ2?fRO1O2O2pB1000pB1126S;\Q4WQ1jQ:pO2Q4XQ1>Q1<Q:qO2Q1AQ1<Q:sO2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efSO2S;]f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ;]O2O2pB1000pB1126Q4WQ1jQ9:O2Q4XQ1>Q1<Q:tO2Q1AQ1<Q:uO2pB1000pB1000Q4YQ4ZQ4[Q1jQ:Jf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q;JO2pB1000pB1126Q9JQ9Lf0Q1>f|Q1LO2f|fUfpp+01Lp+01NO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TO2O6i2e7HdrangepB212eO3Q4QQ:_Q:aO2g01niS;^Q29p+01AQ6VO2S;_Q2:p+01AQ6VO2S;`Q17fzO1fwQ:zQ:yQ:}Q:|Q;2Q;1Q;6Q;5Q;;Q;8Q;@Q;=Q4Np+01BO1Q;AQ4Np+01DO1Q95Q8AQ8CQ8DQ10Q8EQ8GQ8HQ10Q;TQ;UQ;WQ;XQ8QQ8WQ8ZQ8\Q;YQ;ZQ;[Q;\Q4WQ1jQ2;fPO1O2Q4XQ1>Q1<Q2;fQO1O2Q1AQ1<Q1xQ1jQ2;fRO1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2;fSO1f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ2;fSO1O2O2pB1000pB1126Q4WQ1jQ:rO2Q4XQ1>Q1<Q;]O2Q1AQ1<Q1xQ1jQ1sQ2efTO2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efUO2S;af1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ;aO2O2pB1000pB1126Q:IQ:LQ:MQ:Np-0Q10Q10Q4hQ4iO1Q12Q4iO1Q64Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ9~Q8fO7Q4|Q4oO1Q8hO8Q52Q57pB2127pB2128pB2129pB012:pB012PpB012QS;bp-0Q10Q10Q1=Q9WQ1>f0Q1{O2O2Q9KQ6EQ1=Q7NQ1>f3Q1{O2O2pB1000pB1000pB1000pB112:pB112PpB112QS;cf0Q1>f~Q1LO2f~Q9wfRp+01Np+01PO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212di2f7__sat29pB212fi2g7__sat30pB212gpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q;`O2Q1>Q;`Q80O2O2ef8O6Q1=Q19Q12Q1UO1Q1bQ28Q;_Q;`Q17fzO1O3S;dO1Q1fQ1UQ1bQ17fzO1O1Q3?Q;`Q;_O2O3O3Q16Q;dO1O2Q1=Q19Q12Q1UO1Q1bQ28Q29p+01BQ6qO2S;eQ2:p+01BQ6qO2S;fQ17f{O1O3S;gO1Q1fQ1UQ1bQ17f{O1O1Q3?Q;fQ;eO2O3O3Q16Q;gO1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;f}O1Q1vO2S;hp+01EO2Q23Q24Q;hQ1UQ25Q26Q2;fAO1Q1<O2Q28Q29p+01CfAO2Q2:p+01CfAO2Q1UQ25Q26Q2?fBO1Q1<O2Q28Q29p+01DQ7^O2S;iQ2:p+01DQ7^O2S;jQ17f}O1O3S;kQ28Q9_Q2?fBO1Q;kO3n0100000020000O3S;lQ28Q1MQ1MfhQ1BQ1DO1O2Q2EfAO1O2Q2;fAO1Q;lO3n0100000020101O2S;mO1Q2GQ;mO1n0100000020101f0f0n0112300021012410124O1S;nO1Q1fQ1UQ1bQ17f}O1O1S;of0O3O3Q1=Q1gp+01Bp+01AQ2KQ9^Q1OfhO1O2f0O4Q16Q;nO1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ;kO1Q1fQ1UQ;oQ3?Q;jQ;iO2O3O3Q16Q28Q29p+01EQ5nO2Q2:p+01EQ5nO2Q17f~O1O3O1g020US;pQ1MfkQ2CfDO1O2S;qQ2?fDO1Q28Q29p+01FQ5pO2Q2:p+01FQ5pO2Q17p+01@O1O3S;rf0f8f6O6Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2?fDO1Q1<O2Q;rQ28Q;qQ2?fDO1Q;rO3n0100000020000S;sO1Q1fQ1UQ1bQ;rO1Q3?Q2?fDO1Q;qO2O3O3Q16Q;sO1O2Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2?fEO1Q1<O2Q28Q29p+01GQ5sO2Q6vQ17p+01AO1O3S;tQ28Q1MflQ2CfEO1O2S;uQ2?fEO1Q;tO3n0100000020000S;vO1Q1fQ1UQ1bQ;tO1Q3?Q2?fEO1Q;uO2O3O3Q16Q;vO1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01CO1Q1vO2S;wp+01JO2Q23Q24Q;wQ1UQ25Q26Q2;fFO1Q1<O2Q28Q29p+01HfFO2Q2:p+01HfFO2Q1UQ25Q26Q2?fGO1Q1<O2Q28Q29p+01IQ6[O2Q6xQ17p+01CO1O3S;xQ28Q1MfnQ2CfGO1O2S;yQ2?fGO1Q;xO3n0100000020000S;zO3S;{Q28Q1MQ1MfmQ1BQ1DO1O2Q2EfFO1O2Q2;fFO1Q;{O3n0100000020101O2S;|O1Q2GQ;|O1n0100000020101f0f0n0112300021012410124O1S;}O1Q1fQ1UQ1bQ17p+01CO1O1f0O3O3Q1=Q1gp+01Gp+01FQ2KQ1OQ1PfnQ1vO2O1Q1OfmO1O2f0O4Q16Q;}O1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ;zO1Q1fQ1UQ1bQ;xO1Q3?Q2?fGO1Q;yO2O3O3Q16Q1UQ25Q26Q2?fHO1Q1<O2Q28Q29p+01JQ6yO2Q6zQ17p+01DO1O3S;~Q28Q1MfoQ2CfHO1O2Q2?fHO1Q;~O3n0100000020000O1Q;^Q29p+01JfHO2S<0Q2:p+01JfHO2S<1Q1UQ25Q26Q2?fIO1Q1<O2Q28Q29p+01KQ7BO2Q7CQ17p+01EO1O3S<2Q28Q1MfpQ2CfIO1O2Q2?fIO1Q<2O3n0100000020000S<3f0Q4<Q10Q1QfpO1O2Q19Q10fIQ1QfpO1O3S<4eQ<4Q4<Q10Q1SQ1MfpQ1BQ1DO1O2O1S<5O2Q19Q10fIQ<5O3S<6eQ<6Q4<Q10p+01OQ1PQ1;p+01GO1Q1jO2O1S<7O2Q19Q10frQ<7O3S<8eQ<8Q4<Q10Q1PQ1kp+01PQ1;p+01HO1O1Q1oO2Q1pQ1kp+01PQ1PQ1;p+01HO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S<9O2Q19Q10frQ<9O3S<:eQ<:Q4AQ1NQ1OfLO1p+01JO2Q1AQ;GQ3;p+01JO1O2S<;Q4FQ13Q10Q1NQ3;Q1AQ4GQ1OfLO1Q4HfLO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfLfLQ4<Q10fLO2O<p+01JQ3;p+01JO1Q4<Q10Q3;p+01JO1O2O<p+01@O4Q<;Q4AQ1NQ1OQ8RO1S<<p+01LO2Q1AQ:AQ3;p+01LO1O2S<=Q4FQ13Q10Q1NQ3;Q1AQ4GQ<<Q4HQ8RO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ8RQ8RQ4<Q10Q8RO2O<p+01LQ3;p+01LO1Q4<Q10Q3;p+01LO1O2O<p+01BO4Q<=Q4Np+01LO1Q1>Q1<Q3;p+01LO1O2Q4Np+01NO1Q1>Q1<Q3;p+01NO1O2Q4OQ1<Q98O2Q4QQ1=Q1AQ1<Q98O2Q19Q10Q4DQ1<Q98O2S<>Q98O3O2Q1=Q1>Q98Q1<O2Q19Q10Q<>Q1<O3O2O2Q4DQ1<Q;HO2Q10Q4OQ1<fRO2Q4QQ1=Q1AQ1<fRO2Q19Q10Q4DQ1<fRO2S<?fRO3O2Q1=Q1>fRQ1<O2Q19Q10Q<?Q1<O3O2O2Q4DQ1<fSO2Q10Q4WQ1jQ1sQ1yfUO2O2Q4XQ1>Q1<Q1sQ1yfVO2O2Q1AQ1<Q1xQ1jQ1sQ1yfWO2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yfXO2S<@f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ<@O2O2pB1000pB1126Q4WQ1jQ9uO2Q4XQ1>Q1<Q9wO2Q1AQ1<Q1xQ1jQ2:p+01[Q1PQ1PfYQ1RO2Q1BQ1DO1O2O2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01\Q1PQ1PfZQ1RO2Q1BQ1DO1O2O2S<Af1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ<AO2O2pB1000pB1126Q4WQ1jQ2?fYO1O2Q4XQ1>Q1<Q2?fZO1O2Q1AQ1<Q1xQ1jQ2?f[O1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2?f\O1f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ2?f\O1O2O2pB1000pB1126Q4WQ1jQ2;fZO1O2Q4XQ1>Q1<Q2;f[O1O2Q1AQ1<Q1xQ1jQ2;f\O1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2;f]O1f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ2;f]O1O2O2pB1000pB1126Q4WQ1jQ1sQ2ef\O2O2Q4XQ1>Q1<Q1sQ2ef]O2O2Q1AQ1<Q1xQ1jQ1sQ2ef^O2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2ef_O2S<Bf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ<BO2O2pB1000pB1126Q4WQ1jQ2:p+01`f^O2O2Q4XQ1>Q1<Q2:p+01af_O2O2Q1AQ1<Q1xQ1jQ2:p+01bf`O2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01cfaO2S<Cf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ<CO2O2pB1000pB1126Q;bQ;cf0Q1>p+01IQ1LO2p+01IQ<CfYp+01Xp+01ZO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212fpB212gpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212SpB212TQ1=Q1>Q1<Q<1O2Q1>Q<1Q80O2O2ef?O6Q1=Q19Q12Q1UO1Q1bQ28Q<0Q<1Q<3O3S<DO1Q1fQ1UQ1bQ<3O1Q3?Q<1Q<0O2O3O3Q16Q<DO1O2Q1=Q19Q12Q1UO1Q1bQ28Q29p+01KfIO2S<EQ2:p+01KfIO2S<FQ1UQ25Q26Q2?fJO1Q1<O2Q28Q29p+01LQ7cO2Q7dQ17p+01FO1O3S<GQ28Q1MfqQ2CfJO1O2Q2?fJO1Q<GO3n0100000020000S<HO3S<IO1Q1fQ1UQ1bQ<HO1Q3?Q<FQ<EO2O3O3Q16Q<IO1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01HO1Q1vO2S<Jp+01OO2Q23Q24Q<JQ1UQ25Q26Q2;fKO1Q1<O2Q28Q29p+01MfKO2S<KQ7zQ1UQ25Q26Q2?fLO1Q1<O2Q28Q29p+01NQ9EO2Q9FQ17p+01HO1O3S<LQ28Q1MfsQ2CfLO1O2Q2?fLO1Q<LO3n0100000020000S<MO3S<NQ28Q1MQ1MfrQ1BQ1DO1O2Q2EfKO1O2Q2;fKO1Q<NO3n0100000020101O2S<OO1Q2GQ<OO1n0100000020101f0f0n0112300021012410124O1S<PO1Q1fQ1UQ1bQ17p+01HO1O1f0O3O3Q1=Q1gp+01Lp+01KQ2KQ1OQ1PfsQ1vO2O1Q1OfrO1O2f0O4Q16Q<PO1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ<NO1Q1fQ1UQ1bQ<MO1Q3?Q7zQ<KO2O3O3Q16Q28Q29p+01NfLO2Q7{Q1UQ25Q26Q2?fMO1Q1<O2Q28Q29p+01OQ8OO2Q8PQ17p+01IO1O3S<QQ28Q1MftQ2CfMO1O2Q2?fMO1Q<QO3n0100000020000O3O1Q;pQ1MQ1MftQ1BQ1DO1O2Q2EfMO1O2S<RQ2;fMO1Q28Q29p+01OfMO2Q7|Q1UQ25Q26Q2?fNO1Q1<O2Q28Q29p+01PQ8RO2Q8SQ17p+01JO1O3S<SQ28Q1MfuQ2CfNO1O2Q2?fNO1Q<SO3n0100000020000O3S<Tf0fAf?O6Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2;fMO1Q1<O2Q<TQ28Q<RQ2;fMO1Q<TO3n0100000020101S<UO1Q1fQ1UQ1bQ<TO1Q3?Q2;fMO1Q<RO2O3O3Q16Q<UO1O2Q1=Q19Q12Q1UO1Q1bQ1UQ25Q26Q2;fNO1Q1<O2Q28Q29p+01PfNO2Q7}Q1UQ25Q26Q2?fOO1Q1<O2Q28Q29p+01QQ8TO2Q8UQ17p+01KO1O3S<VQ28Q1MfvQ2CfOO1O2Q2?fOO1Q<VO3n0100000020000O3S<WQ28Q1MQ1MfuQ1BQ1DO1O2Q2EfNO1O2S<XQ2;fNO1Q<WO3n0100000020101S<YO1Q1fQ1UQ1bQ<WO1Q3?Q2;fNO1Q<XO2O3O3Q16Q<YO1Q1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01MO1Q1vO2S<Zp+01TO2Q23Q24Q<ZQ1UQ25Q26Q2;fPO1Q1<O2Q28Q29p+01RfPO2Q8^Q1UQ25Q26Q2?fQO1Q1<O2Q28Q29p+01SQ98O2Q99Q17p+01MO1O3S<[Q28Q1MfxQ2CfQO1O2Q2?fQO1Q<[O3n0100000020000O3S<\Q28Q1MQ1MfwQ1BQ1DO1O2Q2EfPO1O2S<]Q2;fPO1Q<\O3n0100000020101S<^O2S<_O1Q2GQ<_O1n0100000020101f0f0n0112300021012410124O1S<`O1Q1fQ1UQ1bQ17p+01MO1O1f0O3O3Q1=Q1gp+01Qp+01PQ2KQ1OQ1PfxQ1vO2O1Q1OfwO1O2f0O4Q16Q<`O1O2O2pB0122O2f0Q19Q12Q1UO1Q1bQ<^O1Q1fQ1UQ1bQ<\O1Q3?Q2;fPO1Q<]O2O3O3Q16Q1UQ25Q26Q2;fQO1Q1<O2Q28Q29p+01SfQO2Q8`Q1UQ25Q26Q2?fRO1Q1<O2Q28Q29p+01TQ;HO2Q;IQ17p+01NO1O3S<aQ28Q1MfyQ2CfRO1O2Q2?fRO1Q<aO3n0100000020000O3S<bQ28Q1MQ1MfxQ1BQ1DO1O2Q2EfQO1O2Q2;fQO1Q<bO3n0100000020101O1g022=S<cQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01PO1Q1vO2S<dp+01WO2Q23Q24Q<dQ1UQ25Q26Q2;fSO1Q1<O2Q28Q29p+01UfSO2S<eQ:tQ1UQ25Q26Q2?fTO1Q1<O2Q28Q29p+01VQ:FO2S<fQ:GQ17p+01PO1O3S<gQ28Q1Mf{Q2CfTO1O2S<hQ2?fTO1Q<gO3n0100000020000S<iO3S<jQ28Q1MQ1MfzQ1BQ1DO1O2S<kQ2EfSO1O2S<lQ2;fSO1Q<jO3n0100000020101S<mO2S<nO1Q2GQ<nO1n0100000020101f0f0n0112300021012410124O1S<oO1Q1fQ1UQ1bQ17p+01PO1O1S<pf0O3O3Q1=Q1gp+01Tp+01SQ2KQ1OQ1Pf{Q1vO2O1S<qQ1OfzO1O2S<rf0O4Q16Q<oO1O2O2pB0122Q1fQ1Up+01BQ1fQ1UQ3?Q2?fSO1Q1MfzQ2CfSO1O2S<sO2Q1fQ1Uf|Q3?Q2;fRO1Q1MQ1MfyQ1BQ1DO1O2Q2EfRO1O2S<tO2O3O3O3S<uQ5:Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q21Q1PQ1;p+01OO1Q1vO2S<vp+01VO2S<wQ23Q24Q<vQ1UQ25Q26Q2;fRO1Q1<O2Q28Q29p+01TfRO2Q9:Q1UQ25Q26Q2?fSO1Q1<O2Q28Q29p+01UQ:DO2Q:EQ17p+01OO1O3S<xQ28Q<sQ2?fSO1Q<xO3n0100000020000O3S<yQ28Q<tQ2;fRO1Q<yO3n0100000020101O2S<zO1Q2GQ<zO1n0100000020101f0f0n0112300021012410124O1S<{O1Q1fQ1UQ1bQ17p+01OO1O1Q<uO3O3Q1=Q1gp+01Sp+01RQ2KQ1OQ1PfzQ1vO2O1Q1OfyO1O2S<|Q<uO4S<}Q16Q<{O1S<~O2Q<wQ1UQ1UQ19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20f0Q23Q24Q1PQ1;p+01QO1Q1vO2Q1UQ25Q26Q2;fTO1Q1<O2Q28Q29p+01VfTO2S=0Q:HQ1UQ25Q26Q2?fUO1Q1<O2Q28Q29p+01WQ9rO2S=1Q9sQ17p+01QO1O3S=2Q28Q1Mf|Q2CfUO1O2S=3Q2?fUO1Q=2O3n0100000020000O3S=4Q28Q1MQ1Mf{Q1BQ1DO1O2Q2EfTO1O2S=5Q2;fTO1Q=4O3n0100000020101O2S=6O1Q2GQ=6O1n0100000020101f0f0n0112300021012410124O1S=7O1Q1fQ1UQ1bQ17p+01QO1O1S=8Q1fQ1Up+01DQ1fQ1UQ3?Q2?fUO1Q=3O2S=9Q1fQ1Uf~Q3?Q2;fTO1Q=5O2S=:O3O3S=;O3S=<O3S==O3f0Q9XQ12Q1UO1Q1fQ1UQ1bQ<jO1S=>Q3?Q2;fSO1Q<lO2S=?O3Q12Q1UO1Q19Q12Q1UO1f0Q==O3i2h1lpB012hQ9XQ12Q1UO1Q1fQ1UQ1bQ<iO1S=@Q3?Q:tQ<eO2S=AO3Q12Q1UO1Q19Q12Q1UO1Q1fQ1Uf0Q=:O3S=BQ==O3pB012hQ9XQ12Q1UO1Q1fQ1UQ1bQ<gO1S=CQ3?Q2?fTO1Q<hO2S=DO3Q12Q1UO1Q19Q12Q1UO1Q1fQ1UQ1fQ1Uf0Q3?Q:HQ=0O2S=EO3Q=:O3Q==O3pB012hQ9XQ12Q1UO1Q1fQ1UQ<pQ3?Q:GQ<fO2S=FO3S=GQ12Q1UO1Q19Q12Q1UO1Q1fQ1UQ1fQ1UQ1fQ1Uf0Q=9O3Q=EO3Q=:O3Q==O3pB012hQ9XQ12Q1UO1Q=FQ12Q1UO1Q19Q12Q1UO1Q1fQ1UQ1fQ1UQ1fQ1UQ1fQ1UQ=8Q3?Q9sQ=1O2S=HO3Q=9O3Q=EO3Q=:O3S=IQ1fQ1UQ=8Q1fQ1Uf0Q=;O3O3O3i2i3cwlpB012iQ9XQ12Q1UO1Q=AQ12Q1UO1Q19Q12Q1UO1Q=IQ1fQ1UQ=8Q1fQ1UQ=HQ1fQ1UQ=9Q=BO3O3O3O3i2j3cwdpB012jQ5SQ12Q1UO1Q1fQ1UQ1fQ1UQ=GQ=DO3S=JQ1fQ1UQ=AQ=?O3S=KO3S=LQ12Q1UO1Q19Q12Q1UO1f0Q1fQ1UQ=8Q1fQ1UQ=HQ1fQ1UQ=9Q1fQ1UQ=EQ=:O3O3O3O3O3pB012hS=MQ5SQ12Q1UO1Q1fQ1UQ=GQ1fQ1UQ=DQ=KO3S=NO3S=OQ=MQ5SQ12Q1UO1Q1fQ1UQ<pQ1fQ1UQ=FQ=NO3O3S=PQ=MQ4<Q12Q1UO1Q=PO2Q=Og022WS=QQ1UQ<pQ=FQ=NO4O6Q=LQ=QQ1UQ=GQ=DQ=KO4O6Q1fQ1UQ1fQ1UQ=JQ=AO3Q=?O3Q=QQ1UQ=JQ=AQ=?O4O6f}fIO6p+01CfLO6Q=CfAO6Q=@f<O6Q=>f7O6Q1bQ<mO1f2O6Q19Q12Q1UO1Q1bQ17Q<nO1S=RO1Q1fQ1UQ<pQ1fQ1Up+01CQ1fQ1UQ=DQ1fQ1Uf}Q=?O3O3O3S=SO3O3eS=TQ=Ti2k1bn0112k01020101pB212kQ5:Q<}Q<~Q<cQ13Q13Q1TQ13Q13Q19Q1Wg0235S=Up+01Up+01Tf1f0Q2KQ1OQ1Pf|Q1vO2O1Q1Of{O1O2O5Q1`Q12Q1UO1Q=<O2S=VO3i2l2dipB012lO2i2m2lipB012mQ1OfSO1Q<cQ13Q13Q19Q1WQ=Up+01Tp+01SQ1OfTO1f0Q<rO5Q1`Q12Q1UO1Q=SO2S=WO3pB012lQ1OfRO1Q4<Q10Q1QfzO1O2Q19Q10fSQ1QfzO1O3S=XeQ=XQ4<Q10Q1SQ<kO1S=YO2Q19Q10fSQ=YO3S=ZeQ=ZQ4<Q10p+01YQ1PQ1;p+01QO1Q1jO2O1S=[O2Q19Q10f|Q=[O3S=\eQ=\Q4<Q10Q1PQ1kp+01ZQ1;p+01RO1O1Q1oO2Q1pQ1kp+01ZQ1PQ1;p+01RO1Q1BQ1DO1O2O1Q1oO2Q1qO2O2S=]O2Q19Q10f|Q=]O3S=^eQ=^g024UQ19Q13Q1OQ1PQ1PfWQ1JO2Q1BQ1DO1O2S=_O1S=`g025@S=aQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1YQ1_O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S=bQ1OfWO1O2S=cO3Q19Q10Q4DQ1<Q=_O2S=dQ1PQ1BQ1lQ1HO1O1S=eQ4DQ1<fWO2S=fO2S=gO3Q4FQ13Q10Q19Q13O1Q3;Q19Q10O1Q13Q13g025WQ19Q10Q3;f1O1Q3;f0O1O3Q19Q13f1f0O3g0264f1f0O2O3i2n1ypB012npB0125Q=`Q=dQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ=_Q=_Q4<Q10Q=_O2O<Q=cQ=gg026WQ13Q13Q13Q10Q10Q10g027=Q3;Q3;Q3;Q1Pg027]Q=bQ=eQ4<Q10Q=eO2Q1OfWO1Q=fQ4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfWfWQ4<Q10fWO2O<OBO<Q4AQ1NQ1OfVO1p+01TO2Q1AQ4DQ1<fVO2Q3;p+01TO1O2S=hQ4FQ13Q10Q1NQ3;Q1AQ4GQ1OfVO1Q4HfVO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JfVfVQ4<Q10fVO2O<p+01TQ3;p+01TO1Q4<Q10Q3;p+01TO1O2O<p+01JO4Q=hQ4AQ1NQ1OQ9vO1S=ip+01VO2Q1AQ4DQ1<Q9vO2Q3;p+01VO1O2S=jQ4FQ13Q10Q1NQ3;Q1AQ4GQ=iQ4HQ9vO1Q4IQ10Q13Q10Q10Q1OQ10f0pB0125Q3;Q4HQ4JQ9vQ9vQ4<Q10Q9vO2O<p+01VQ3;p+01VO1Q4<Q10Q3;p+01VO1O2O<p+01LO4Q=jQ4Np+01VO1Q1>Q1<Q3;p+01VO1O2Q4Np+01XO1Q1>Q1<Q3;p+01XO1O2Q4OQ1<f[O2Q4QQ1=Q1AQ1<f[O2Q19Q10Q4DQ1<f[O2S=kf[O3O2Q1=Q1>f[Q1<O2Q19Q10Q=kQ1<O3O2O2Q4DQ1<f\O2Q10Q4OQ1<Q1PQ1Pf]Q1JO2Q1BQ1DO1O2S=lO2Q4QQ1=Q1AQ1<Q=lO2Q19Q10Q4DQ1<Q=lO2S=mQ=lO3O2Q1=Q1>Q=lQ1<O2Q19Q10Q=mQ1<O3O2O2Q4DQ1<Q1PQ1Pf^Q1JO2Q1BQ1DO1O2O2Q10Q4OQ1<Q1PQ1Pf_Q1RO2Q1BQ1DO1O2S=nO2Q4QQ1=Q1AQ1<Q=nO2Q19Q10Q4DQ1<Q=nO2S=oQ=nO3O2Q1=Q1>Q=nQ1<O2Q19Q10Q=oQ1<O3O2O2Q4DQ1<Q1PQ1Pf`Q1RO2Q1BQ1DO1O2O2Q10Q4OQ1<f`O2Q4QQ1=Q1AQ1<f`O2Q19Q10Q4DQ1<f`O2S=pf`O3O2Q1=Q1>f`Q1<O2Q19Q10Q=pQ1<O3O2O2Q4DQ1<faO2Q10Q4WQ1jQ1sQ1yfcO2O2Q4XQ1>Q1<Q1sQ1yfdO2O2Q1AQ1<Q1xQ1jQ1sQ1yfeO2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ1yffO2S=qf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ=qO2O2pB1000pB1126Q4WQ1jQ2:p+01gQ1PQ1PfeQ1RO2Q1BQ1DO1O2O2O2Q4XQ1>Q1<Q2:p+01hQ1PQ1PffQ1RO2Q1BQ1DO1O2O2O2Q1AQ1<Q1xQ1jQ2:p+01iQ1PQ1PfgQ1RO2Q1BQ1DO1O2O2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+01jQ1PQ1PfhQ1RO2Q1BQ1DO1O2O2S=rf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ=rO2O2pB1000pB1126Q4WQ1jQ2?fgO1O2Q4XQ1>Q1<Q2?fhO1O2Q1AQ1<Q1xQ1jQ2?fiO1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2?fjO1f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ2?fjO1O2O2pB1000pB1126Q4WQ1jQ2;fhO1O2Q4XQ1>Q1<Q2;fiO1O2Q1AQ1<Q1xQ1jQ2;fjO1O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2;fkO1f1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ2;fkO1O2O2pB1000pB1126Q4WQ1jQ1sQ2efjO2O2Q4XQ1>Q1<Q1sQ2efkO2O2Q1AQ1<Q1xQ1jQ1sQ2eflO2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ1sQ2efmO2S=sf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ=sO2O2pB1000pB1126Q4WQ1jQ2:p+01nflO2O2Q4XQ1>Q1<Q2:p+01ofmO2O2Q1AQ1<Q1xQ1jQ2:p+020fnO2O2O2pB1000pB1000Q4YQ4ZQ4[Q1jQ2:p+021foO2S=tf1O3pB0000pB0126Q4YQ4ZQ1>Q1<Q1xQ1jQ=tO2O2pB1000pB1126p-0p-0p-0p-0p-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10g028@S=uQ4ig028`S=vg029LS=wQ10g02:5S=xQ10g02:^Q10g02;?Q1DO1O2S=yg02;]S=zQ10Q1]O2S={O3Q=wQ10Q=zQ10Q1\O2S=|Q=zQ10Q1ZO2S=}O3O3g02<FS=~O2Q=uQ4iQ=vQ=wQ10Q={Q=wQ10Q=xQ10Q=yQ=|O3Q=}O3O3S>0Q=~O2Q=uQ4iQ=vQ=wQ10Q=zQ10Q1^O2S>1Q>0O3Q=~O2Q=uQ4iQ=vQ=wQ10Q=xQ10Q=yQ>1O3Q=wQ10Q=|Q=wQ10Q=zQ10Q1[O2Q=}O3O3O3Q=~O2Q4hQ4iO1O3O3O3O3Q12Q4iO1Q61Q10Q61Q10Q61Q10Q61Q10Q4jQ10f6O2f8Q63Q10O1O4f8Q63Q10O1O4f2Q63Q10O1O4f1Q61Q10Q61Q10Q:Sf8Q61Q10Q4jQ10f8O2f5Q63Q10O1O4O4f3Q61Q10Q61Q10Q4jQ10f7O2f8Q63Q10O1O4f8Q63Q10O1O4O4O4Q4kQ10O1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pg02=2S>2Q4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ66Q4mQ10O1Q4nQ4oQ4oQ4pf:O6Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4xQ4~Q6?Q10Q6?Q10Q4wQ10Q1lQ1EO1S>3O2S>4Q6@O3Q4uO3S>5O4Q4yO7O7Q4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q>5Q4vQ50O4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pf;O6O7O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ>2Q4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ66Q4mQ10O1Q4nQ4oQ4oQ4pf<O6Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q69Q4~Q>4O4Q4yO7O7Q4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q>4Q4vQ50O4Q4yO7Q6=O7O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q4vQ4wQ10Q1lQ1CQ1lQ1CQ1DO1O1O1O1O2O4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pf=O6O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q4vQ4wQ10Q1lQ>3O1O2O4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pf>O6O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q9HQ4wQ10Q1GO2O4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pf?O6O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q9HQ4wQ10Q1lQ1CQ1lQ1DO1O1O1O2O4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pf@O6O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q50Q4vQ>4O4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pfAO6O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4qQ4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4uQ4vQ:XO4Q4yO7Q66Q4mQ10O1Q4nQ4oQ4oQ4pfBO6O7Q4|Q4oO1Q4lQ4mQ10O1Q4nQ4oQ4oQ4pQ4}Q4mQ10O1Q4nQ4oQ4oQ4pQ4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q:XQ4~Q50O4Q4yO7O6Q4|Q4oO1Q4rQ4mQ10O1Q4nQ4oQ4oQ4pQ4sQ10Q4xQ4~Q6?Q10Q4tQ10Q=eO2Q69O3O4Q4yO7O8O8O8O8O8O8O8O8O8Q52Q57pB2127pB2128pB2129pB012:pB012PpB012]pB012^i2o4__x5pB012oi2p4__x6pB012pi2q4__x7pB012qi2r4__x8pB012rpB012QpB012Ri2s4__p3pB012si2t4__p4pB012ti2u4__p5pB012ui2v4__p6pB012vi2w4__p7pB012wi2x4__p8pB012xi2y4__p9pB012yp-0p-0p-0p-0p-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q4QQ1=f8Q19Q10f0Q6FO3O2Q1=Q1>Q6FQ1<O2f9O2O2Q4QQ1=f;Q19Q10f2f4O3O2Q1=Q1>f4Q1<O2Q;QO2O2Q1=Q1>Q1<f9O2S>6f=O2Q1=Q>6f?O2Q1=Q1AQ1<f9O2S>7fAO2Q1=Q>7fCO2Q1=Q>6fEO2Q1=Q1>Q1BQ1DO1f9O2fGO2Q19Q10f:Q1<O3Q58pB1000Q19Q10f9Q1PQ=ef:O2O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112:pB112PpB112]pB112^pB112opB112ppB112qpB112rpB112QpB112RpB112spB112tpB112upB112vpB112wpB112xpB112yf0Q1>p+01WQ1LO2Q1AfpQ1rO2Q1>Q2:p+022Q1PQ1PfpQ1RO2Q1BQ1DO1O2O2S>8Q1{O2Q1>Q=tQ1{O2Q1>Q2?fpO1Q80O2Q1>Q2;foO1Q80O2Q1AQ1<fpO2Q19Q10fAQ1<O3Q1AQ1<Q1PQ1PfpQ1JO2Q1BQ1DO1O2O2Q2;foO1Q2?fpO1Q=tQ>8fpp+01WfCfAfBfDfcfdfgfjp+01Sp+01fp+01hOJpB212;pB212>pB212?pB212@pB212ApB212BpB212CpB212cpB212dpB212fpB212gi2z7__sat31pB212zi2{7__sat32pB212{i2|3z20pB212|i2}3H20pB212}i2~3z19pB212~i303H19pB2130pB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KO4pB212LpB212MpB212SpB212TQ19Q13Q1OQ:DO1Q=aQ=bQ1OfSO1O2O3S>9eQ>9Q5SQ13Q1OQ:FO1S>:Q13Q19Q1WQ1VQ12Q1UO1Q1WQ1Xp+01UQ1_f0O3Q1VQ12Q1UO1Q1WQ4;Q1tQ1yQ1OfVO1Q1OQ1Pf}Q1vO2O1O4Q1VQ12Q1UO1Q1WQ1Xp+01VQ1_Q1OfVO1O3Q1VQ12Q1UO1Q1WQ4;Q2bQ2eQ1OfWO1Q1Of~O1O4Q1`Q12Q1UO1Q1fQ1Uf3Q1fQ1Uf2Q1fQ1Uf1f0O3S>;O3S><O3O2Q4|Q12Q1UO1O1S>=i312dxn10112500021013100Q>=n10112500021012100Q>=i322exn10112500021113200S>>Q>=n10112500021112000Q=VO3pB012bQ9XQ1WQ1`Q12Q1UO1p+01CO2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q>>Q>=n10112500021112000Q=VO3i331opB0133Q9XQ1WQ1`Q12Q1UO1Q=DO2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q1VQ12Q1UO1Q1WQ1Xp+01UQ1_Q1OfUO1O3Q1VQ12Q1UO1Q1WQ4;Q2bQ2eQ1OfVO1Q1Of}O1O4Q1`Q12Q1UO1Q1fQ1Up+01GQ><O3O2Q>=n10112500021013100Q>=n10112500021012100Q>=n10112500021113200Q=VO3pB0133Q9XQ1WQ1`Q12Q1UO1f}O2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q1VQ12Q1UO1Q1WQ4;Q2bQ2eQ1OfUO1Q1Of|O1O4Q1`Q12Q1UO1Q1fQ1Up+01FQ1fQ1UQ3?Q2?fWO1Q1Mf~Q2CfWO1O2O2Q>;O3O3O2Q>=n10112500021013100Q>=n10112500021012100Q=VO3pB0133Q9XQ1WQ1`Q12Q1UO1Q=?O2Q1WQ19Q1WQ1VQ12Q1UO1Q1Wf0Q1`Q12Q1UO1Q1fQ1Up+01EQ1fQ1UQ3?Q2?fVO1Q1Mf}Q2CfVO1O2O2Q1fQ1Up+01@f0O3O3O3O2Q>=n10112500021013100Q=VO3pB0133Q4<Q1WQ=WO2Q4;Q2bQ2eQ1OfSO1Q1OfzO1O4fUO6Q1Xp+01SQ1_Q1OfSO1O3f|O6Q4;Q1tQ1yQ1OfTO1Q<qO4fVO6Q1Xp+01TQ1_Q>:O3p+01BO6Q=aQ=bQ1OfTO1O2f0O6i341HpB2134Q19Q1WQ=Up+01Sp+01RQ1OfSO1Q1OfRO1Q<|O5Q1`Q12Q1UO1Q<uO2O3eO4O4Q<wQ1UQ1UQ16Q=7O1f0f1Q16Q=RO1eS>?Q>?n0112k01020101pB212kO4O4O4i352W4pB0135i362S4pB0136f1f0O2n2111000010121000000i371apB2137i382W3pB0138i392S3pB0139f1f0O2n2111000010121000000pB2137i3:2W2pB013:i3;2S2pB013;f1f0O2n2111000010121000000pB2137i3<2W1pB013<i3=2S1pB013=f1f0O2n2101000010121000000pB2137i3>3HvDpB213>i3?3HvLpB213?i3@3HwDpB213@pB212[i3A6HbitsDpB213Ai3B6HcodeDpB213Bi3C5HlenDpB213Ci3D6HbitsLpB213Di3E6HcodeLpB213Ei3F5HlenLpB213FQ1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q20Q14Q1UQ20Q5DQ23Q24Q5CQ5KO2S>@O1Q2GQ>@O1n0100000020101f0f0n0112300021012410124O1S>AO1Q5NO3Q1=Q1gfuftQ5Of0O4Q16Q>AO1O2O2pB0122O2ei3G2_HpB013Gf0O1n10212k12301021112a1112bpB212kpB2123i3H2dcpB213HpB212mi3I4HexDpB213IpB212ZpB013ApB013Bf1f0O2n2001000010121000000pB0134pB013Cf1f0O2n2011000010121000000pB2137pB013DpB013Ef1f0O2n2101000010121000000pB0134pB013Ff1f0O2n2011000010121000000pB2137i3J5Hdw16pB013JpB012ef1f0O2n2101000010121000000pB0134i3K4HdcrpB013Kf1f0O2n2011000010121000000i3L5Hlw16pB013LpB012_f1f0O2n2001000010121000000pB0134i3M3HlipB013Mf1f0O2n2011000010121000000pB2134i3N4distpB213Ni3O2lcpB213OQ1TQ12Q1UO1Q12Q1UO1Q1=Q19Q12Q1UO1Q1bQ17Q1cQ1dfLfKfJfIfDO5O1O1S>BO1Q1fQ1UQ1bQ17fDO1O1f0O3O3Q1=Q1gfHfGQ1hfLQ1;fDO1O2f0O4Q16Q>BO1O2O2pB0122O2ei3P4HcwdpB013PpB012jf1f0O2n2011000010121125000pB0134i3Q4HcwlpB013QpB012if1f0O2n2011000010121125000pB0134i3R3HndpB013Ri3S3HnlpB013Si3T2HDpB013Ti3U5HdistpB013Ui3V3HlcpB013Vi3W3Hd0pB013Wi3X3HwfpB013Xi3Y3HdtpB013Yi3Z3HltpB013Zi3[2stpB013[i3\2ndpB013\i3]2nlpB013]i3^2dlpB013^i3_2llpB013_i3`2dtpB013`i3a2ltpB013ai3b7symnextpB013bi3c3sympB013co").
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
