(* SPDX-License-Identifier: MIT *)
(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.GtAdlerChunk — §4 (adler chunking): CLOSED

    DeclIface §4 can be read as "SMALL — both sides call
    one function".  That
    claim is about a DIFFERENT question than the one §4 actually needs:

      * SMALL, and true: the DECODE-side check passes by function equality — both
        ends call [Checksum.adler32_z] over the same bytes, so no
        encoder-vs-decoder refinement arises.  [Checksum.v:512-522] says exactly
        this, and says that this file proves the closed form.
      * NOT small, and it is what §4 is: the ENCODER accumulates INCREMENTALLY.
        [Deflate.read_buf] (:284) applies [adler32_z (zs_adler st) false dat] once
        per read chunk, while [TrailerMatchesPayload] states the closed form over
        the WHOLE payload.  Those agree only via a chunk-composition law

          adler32_z (adler32_z a false xs) false ys = adler32_z a false (xs ++ ys)

        and that law has to cross [adler32_z]'s FOUR return paths ([len = 1],
        [isnull], [len < 16], [len >= 16] with NMAX blocking) — because the
        blocking of [xs ++ ys] is not the concatenation of the blockings of [xs]
        and [ys].  The tree's own note names the residue: "the case split over the
        four return paths and the range facts that turn the conditional
        subtractions into [mod]".

    So §4 needs the case split and the range facts named above.  The phrase
    "both sides call one function" is the
    decode-side sentence from [Checksum.v] applied to the encode-side question.

    WHAT THIS FILE DOES.  The part every version of the law needs, and the part
    the [len = 1] quirk threatens: the WELL-FORMEDNESS invariant.  Chunk k+1 reads
    its incoming adler by splitting it at bit 16 ([Z.land _ 65535] and
    [Z.land (Z.shiftr _ 16) 65535]), and that split is only exact if the previous
    chunk returned both halves below [ADLER_BASE].  [Checksum.v:415-419] records
    that the [len = 1] path can return [sum2 >= BASE] for a malformed argument, so
    the invariant is not free.

    WHAT IT CONTAINS, beyond the foundation the header above describes.
    §4 is CLOSED: [adler32_z_chunk] is the composition law and
    [adler32_z_chunks] the multi-chunk fold that [read_buf] actually produces,
    both via [adler32_z_closed_form] ("[ad_run] once, then one [mod]"), which
    is the closed form [Checksum.v] says this file proves.

    THE ALGEBRA ALREADY EXISTS in the tree: [ZChecksum.adl_raw_mod] (the deferral
    congruence), [ZChecksum.adl_canon], [ZChkAdl.adl_raw_app], [ZChkAdl.condsub],
    and inside [Checksum.v] itself [ad_run_cong] / [ad_mod_cong] /
    [ad_do16_split].

    Three structures that look expensive are free: the [len >= 16] path
    (every exit is [ad_mod]-reduced), the NMAX blocking (the residue invariant
    needs no index arithmetic), and [ad_inner]'s iteration count (the proof never
    mentions it).  They come from the shape of the CODE; none of it appears
    in the PROOF. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Checksum Deflate.
(** [Require] WITHOUT [Import], deliberately: [Common/ZChecksum] defines its own
    [NMAX] (and [ABASE]), so importing it would silently shadow
    [Checksum.NMAX] — the constant this file's NMAX-blocking reasoning is about.
    Only two names are needed from it and both are cited fully qualified. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Common Require ZChecksum.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GtAdlerChunk () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes4list00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum5ad_wfK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic3and00C46Stdlib5Lists4List2InC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes4list01C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib4Init9Datatypes6lengthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum9adler32_zC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk9ad_closedC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC56Stdlib6ZArith6BinInt1Z4landK47Corelib7Numbers7BinNums8positive01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk:land16_modC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z3lebC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum:ADLER_BASEC56Stdlib6ZArith6BinInt1Z3addC47Corelib5Lists7ListDef3nthK47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum7a_adlerC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum6ad_runK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum4AdSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum6a_sum2I47Corelib4Init9Datatypes4prod00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum4AdSt00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum7ad_nmaxK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3divC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum4NMAXC56Stdlib5Arith8PeanoNat3Nat3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum8ad_blk16C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Checksum6ad_modC56Stdlib6ZArith6BinInt1Z6eqb_eqC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z6ltb_ltC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk<ad_run_boundK46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega5Tauto4kind02K46Stdlib9micromega5Tauto8GFormula02C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk;csub_is_modK46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C47Corelib4Init5Logic8eq_transC57Corelib7BinNums6IntDef1Z3lorC57Corelib7BinNums6IntDef1Z6shiftlC57Corelib7BinNums6IntDef1Z6moduloC57Corelib7BinNums6IntDef1Z4landC57Corelib7BinNums6IntDef1Z6shiftrC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z6ltb_geC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk?ad_nmax_samemodC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk9AdSameModC47Corelib4Init9Datatypes3fstC47Corelib4Init9Datatypes3sndC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunkAad_nmax_id_or_modI47Corelib4Init5Logic2or00K47Corelib4Init9Datatypes4prod01I47Corelib4Init5Logic2ex00I47Corelib4Init9Datatypes3nat00C56Stdlib5Arith8PeanoNat3Nat6eqb_eqC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk6AdWfStC46Stdlib9micromega;ZifyClasses7rew_iffC46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunk9ad_mod_wfC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z9mod_smallI47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit<GtAdlerChunkBad_blk16_preserves".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ######################################################################### *)
(* 1.  The bit-16 split, which nothing in the tree had                        *)
(* ######################################################################### *)

Lemma land16_mod : forall x, Z.land x 65535 = x mod 65536.
Proof.
  intros x. replace 65535 with (Z.ones 16) by (rewrite Z.ones_equiv; reflexivity).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

(** The two halves occupy disjoint bit ranges, which is what makes [Z.lor] the
    same as addition here — the step that lets the split be arithmetic instead of
    bit-twiddling from then on. *)
Lemma land_disjoint_shiftl16 : forall a s,
  0 <= a < 65536 -> 0 <= s -> Z.land a (Z.shiftl s 16) = 0.
Proof.
  intros a s Ha Hs.
  destruct (Z.eq_dec a 0) as [->|Hne]; [apply Z.land_0_l|].
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.bits_0, Z.land_spec.
  destruct (Z_lt_le_dec n 16) as [Hlt | Hge].
  - rewrite Z.shiftl_spec_low by lia. apply andb_false_r.
  - rewrite (Z.bits_above_log2 a n); [apply andb_false_l | lia |].
    assert (Z.log2 a < 16) by (apply Z.log2_lt_pow2; lia). lia.
Qed.

Lemma lor_is_add16 : forall a s,
  0 <= a < 65536 -> 0 <= s -> Z.lor a (Z.shiftl s 16) = a + s * 65536.
Proof.
  intros a s Ha Hs.
  assert (Hd : Z.land a (Z.shiftl s 16) = 0)
    by (apply land_disjoint_shiftl16; assumption).
  (* [Z.add_nocarry_lor] does not exist; the pair that does is
     [Z.lxor_lor] (disjoint bits make xor and or agree) composed with
     [Z.add_nocarry_lxor].  Named here because the missing-lemma guess costs a
     compile each time. *)
  rewrite <- (Z.lxor_lor a (Z.shiftl s 16) Hd).
  rewrite <- (Z.add_nocarry_lxor a (Z.shiftl s 16) Hd).
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma lor_split_low : forall a s,
  0 <= a < 65536 -> 0 <= s -> Z.land (Z.lor a (Z.shiftl s 16)) 65535 = a.
Proof.
  intros a s Ha Hs.
  rewrite (lor_is_add16 a s Ha Hs), land16_mod.
  (* [Z.mod_add], not [Z.add_mul_mod_distr_r]: the goal's shape is
     [(a + s * c) mod c], which is the former's pattern exactly.  The latter
     wants [(a * c + b) mod (d * c)] and reports "no subterm matching" — an
     error about the PATTERN, not about the arithmetic. *)
  rewrite Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

Lemma lor_split_high : forall a s,
  0 <= a < 65536 -> 0 <= s < 65536 ->
  Z.land (Z.shiftr (Z.lor a (Z.shiftl s 16)) 16) 65535 = s.
Proof.
  intros a s Ha Hs.
  rewrite (lor_is_add16 a s Ha (proj1 Hs)).
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 16) with 65536 by reflexivity.
  rewrite Z.div_add by lia.
  replace (a / 65536) with 0 by (symmetry; apply Z.div_small; lia).
  rewrite Z.add_0_l, land16_mod. apply Z.mod_small. lia.
Qed.

(* ######################################################################### *)
(* 2.  Well-formedness of an adler value, and why it is the load-bearing part  *)
(* ######################################################################### *)

(** "Both halves below BASE" — exactly the shape the NEXT chunk's split assumes,
    and exactly what [Checksum.v:415-419] warns the [len = 1] path can break for a
    malformed argument. *)
Definition AdWf (a : Z) : Prop :=
  0 <= Z.land a 65535 < ADLER_BASE
  /\ 0 <= Z.land (Z.shiftr a 16) 65535 < ADLER_BASE.

(** A value assembled from two in-range halves is well-formed: the split
    lemmas run the other way. *)
Lemma adwf_of_halves : forall a s,
  0 <= a < ADLER_BASE -> 0 <= s < ADLER_BASE -> AdWf (Z.lor a (Z.shiftl s 16)).
Proof.
  intros a s Ha Hs. unfold ADLER_BASE in *. split.
  - rewrite (lor_split_low a s ltac:(lia) ltac:(lia)). unfold ADLER_BASE. lia.
  - rewrite (lor_split_high a s ltac:(lia) ltac:(lia)). unfold ADLER_BASE. lia.
Qed.

(** The initial value the encoder starts from ([Deflate.deflate_reset], written
    in the tree's own idiom as [adler32_z 0 true []]) is well-formed — checked by
    computation rather than by reading it as 1. *)
Lemma adler_init_is_1 : adler32_z 0 true [] = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma adwf_init : AdWf (adler32_z 0 true []).
Proof.
  (* compute the VALUE, then the two halves — not [vm_compute] on the whole
     [AdWf], which leaves [Z.le] in its raw comparison form and no tactic
     applies (the same shape as reducing a comparison and losing [lia]). *)
  rewrite adler_init_is_1. unfold AdWf.
  assert (H1 : Z.land 1 65535 = 1) by reflexivity.
  assert (H2 : Z.land (Z.shiftr 1 16) 65535 = 0) by reflexivity.
  rewrite H1, H2. unfold ADLER_BASE. split; lia.
Qed.

(* ######################################################################### *)
(* 3.  The growth bound, which is what turns a conditional subtraction into a  *)
(*     [mod] on the short paths                                               *)
(* ######################################################################### *)

Lemma ad_run_bound : forall l s,
  (forall b, In b l -> 0 <= b < 256) ->
  0 <= a_adler s ->
  a_adler s <= a_adler (ad_run s l)
  /\ a_adler (ad_run s l) <= a_adler s + 255 * Z.of_nat (length l).
Proof.
  induction l as [|b r IH]; intros s Hb Hs; unfold ad_run in *; cbn [fold_left length].
  - cbn. lia.
  - assert (Hb0 : 0 <= b < 256) by (apply Hb; left; reflexivity).
    assert (Hrest : forall x, In x r -> 0 <= x < 256)
      by (intros x Hx; apply Hb; right; exact Hx).
    destruct (IH (ad_do1 s b) Hrest ltac:(cbn [ad_do1 a_adler]; lia)) as [Hlo Hhi].
    cbn [ad_do1 a_adler] in Hlo, Hhi |- *.
    rewrite Nat2Z.inj_succ. lia.
Qed.

(** So on the [len < 16] path the single conditional subtraction IS exact: the
    running adler cannot exceed [2 * ADLER_BASE], because it starts below BASE and
    fewer than sixteen bytes add at most 3825. *)
Lemma short_path_one_subtraction : forall s l,
  (forall b, In b l -> 0 <= b < 256) ->
  0 <= a_adler s < ADLER_BASE ->
  (length l < 16)%nat ->
  a_adler (ad_run s l) < 2 * ADLER_BASE.
Proof.
  intros s l Hb Hs Hlen.
  destruct (ad_run_bound l s Hb ltac:(lia)) as [_ Hhi].
  assert (Z.of_nat (length l) <= 15) by lia.
  unfold ADLER_BASE in *. lia.
Qed.

(* ######################################################################### *)
(* 4.  THE CHUNK'S WELL-FORMEDNESS IS FREE BY CONSTRUCTION                     *)
(* ######################################################################### *)

(** A loop-invariant field [dli_bytes : Forall IsByte (zs_in (d_strm s))] could
    supply a byte premise for the §4 walk ("[read_buf]'s [map u8] is an identity
    only on bytes"), but no such field is in this tree.

    **Checked, and the answer is better than the field: for the ADLER's premise the
    obligation does not arise at all.** [ad_wf] ([Checksum.v]) demands
    [forall b, In b bs -> 0 <= b < 256] of the CHUNK, and [read_buf] hands
    [adler32_z] the chunk [map u8 (firstn len (zs_in st))] — every element of which
    is [u8 x = x mod 256], in range unconditionally.  So no invariant field, no
    premise, nothing to thread.

    AND THIS IS THE SAME [map u8] AS THE ONE THAT NEEDS A RANGE PREMISE, WITH THE
    OPPOSITE CONSEQUENCE.  In [read_buf] the [map u8] is what BREAKS
    byte-level conservation without a range hypothesis, because it changes values.
    Here it is what GUARANTEES the range, because it normalises them.  The same
    mechanism cuts both ways elsewhere too: [mkCodeT]'s truncation makes
    writer provenance irrelevant for the SIGN while destroying strict POSITIVITY;
    [sub_dist]'s classifier excludes the unwritten default at one polarity and
    includes it at the other; and [u8] destroys conservation while establishing
    range.  **The lesson is not about any of the three: it is that "same mechanism"
    is never a reason to expect the same consequence.** *)
Lemma in_map_u8_is_byte : forall l b, In b (map u8 l) -> 0 <= b < 256.
Proof.
  intros l b Hin. apply in_map_iff in Hin as [x [<- _]].
  unfold u8. apply Z.mod_pos_bound. lia.
Qed.

Theorem read_buf_chunk_ad_wf : forall wrap size st,
  ad_wf false (fst (read_buf wrap size st)).
Proof.
  intros wrap size st. unfold ad_wf. split; [| discriminate].
  unfold read_buf. cbv zeta.
  destruct (Z.eqb (if Z.ltb size (zlen (zs_in st)) then size else zlen (zs_in st)) 0);
    cbn [fst].
  - intros b Hin. cbn [In] in Hin. exact (False_ind _ Hin).
  - intros b Hin. exact (in_map_u8_is_byte _ b Hin).
Qed.

(* ######################################################################### *)
(* 5.  [AdWf] IS PROVABLY THE RIGHT GUARD — the witness is outside its class   *)
(* ######################################################################### *)

(** Two earlier chunking Props, stated at the hypothesis [0 <= init], are refuted by
    the witness below, which fails [AdWf].  That does not make the [AdWf]-guarded
    form TRUE, so what is proved here is: **[AdWf] EXCLUDES the witness, and
    excludes it for the right reason.**

    The witness is chosen so that a range hypothesis cannot see the defect: its LOW
    half is a perfectly legal adler ([65265 < ADLER_BASE]) and only its HIGH half is
    out of range ([65534 >= 65521]).  So [0 <= init] admits it, and [AdWf] does not —
    which is exactly what makes [AdWf] load-bearing rather than hygiene.

    The mechanism is the [len = 1] fast path ([Checksum.v:415-419]): it normalises
    with a SINGLE conditional subtraction instead of a [mod], so a high half starting
    in [BASE .. 65535] comes back [>= BASE], while the [len < 16] path takes a [mod].
    The byte 255 is picked so [adl0 + 255 = 65520], one below [ADLER_BASE] —
    the point at which one subtraction is insufficient.  That is the same quirk this
    file's [AdWf] was written for, here in the form of a refutation. *)
Definition bad_init : Z := Z.lor 65265 (Z.shiftl 65534 16).

Lemma bad_init_low_is_legal : Z.land bad_init 65535 = 65265.
Proof. unfold bad_init. apply lor_split_low; lia. Qed.

Lemma bad_init_high_is_out_of_range : Z.land (Z.shiftr bad_init 16) 65535 = 65534.
Proof. unfold bad_init. apply lor_split_high; lia. Qed.

Theorem adwf_excludes_bad_init : ~ AdWf bad_init.
Proof.
  intros [_ Hhi]. rewrite bad_init_high_is_out_of_range in Hhi.
  unfold ADLER_BASE in Hhi. lia.
Qed.

(** And the precise shape of the exclusion, which is the part a reader needs: the
    witness is a LEGAL-LOOKING adler.  A hypothesis about the value as a whole — or
    about its low half, or [0 <= init] — cannot reject it; only a two-halves
    condition can.  So the guard cannot be weakened to a range on the value. *)
Theorem bad_init_fails_only_in_the_high_half :
  (0 <= Z.land bad_init 65535 < ADLER_BASE)
  /\ ~ (Z.land (Z.shiftr bad_init 16) 65535 < ADLER_BASE)
  /\ 0 <= bad_init.
Proof.
  rewrite bad_init_low_is_legal, bad_init_high_is_out_of_range.
  unfold ADLER_BASE. repeat split; try lia.
  unfold bad_init. rewrite lor_is_add16 by lia. lia.
Qed.

(* ######################################################################### *)
(* 6.  THE OUTPUT-RANGE PREMISE                                              *)
(* ######################################################################### *)

(** A range fact the trailer needs: by [ZREmitFace.trailer_bytes_be32] the
    four trailer bytes are [be32 ad], which determines the value only for [0 <= ad < 4294967296] of the adler
    VALUE, and [ad_wf] constrains only the INPUT bytes.  The question is whether the
    fact is a corollary of what the walk already carries.

    ** THE ANSWER IS NO, AND THE REASON MATTERS.

    A guess: "if the walk already carries 'both halves are below BASE' as an
    invariant at each return, the range fact is a corollary."  The walk does carry
    that — it is [AdWf] — **and it is not sufficient.**  [AdWf] constrains the two
    16-bit WINDOWS extracted by [Z.land]/[Z.shiftr]; it says nothing about bits at or
    above 32, which those windows cannot see.  Refuted below with [2 ^ 40], whose
    both halves are 0.

    What DOES give the range is the packed FORM — [Z.lor low (Z.shiftl high 16)] with
    both halves in [0, 65536) — which is how [adler32_z] assembles every one of its
    return values.  So the fact is available from the walk, but as a statement about
    the CONSTRUCTOR rather than about the invariant, and a walk that carried only
    [AdWf] at each return would not yield it.  **That is the difference between
    "the halves are small" and "the value is these halves".** *)
Lemma packed_lt_2_32 : forall a s,
  0 <= a < 65536 -> 0 <= s < 65536 -> 0 <= Z.lor a (Z.shiftl s 16) < 4294967296.
Proof.
  intros a s Ha Hs. rewrite (lor_is_add16 a s Ha (proj1 Hs)). lia.
Qed.

(** And with the halves below [ADLER_BASE], as [ad_mod] leaves them, there is room
    to spare — [65520 * 65536 + 65520], comfortably inside [2 ^ 32]. *)
Corollary packed_adler_lt_2_32 : forall a s,
  0 <= a < ADLER_BASE -> 0 <= s < ADLER_BASE ->
  0 <= Z.lor a (Z.shiftl s 16) < 4294967296.
Proof.
  intros a s Ha Hs. unfold ADLER_BASE in *. apply packed_lt_2_32; lia.
Qed.

(** A REFUTATION: [AdWf] alone does not bound the value,
    because the two extracted halves are blind to bits at or above 32. *)
Theorem adwf_does_not_bound_the_value : ~ (forall a, AdWf a -> a < 4294967296).
Proof.
  intro H.
  assert (Hwf : AdWf (2 ^ 40)).
  { unfold AdWf, ADLER_BASE. split.
    - assert (E : Z.land (2 ^ 40) 65535 = 0) by reflexivity. rewrite E. lia.
    - assert (E : Z.land (Z.shiftr (2 ^ 40) 16) 65535 = 0) by reflexivity.
      rewrite E. lia. }
  pose proof (H (2 ^ 40) Hwf) as Hbad.
  assert (H32 : 4294967296 < 2 ^ 40) by (vm_compute; reflexivity).
  lia.
Qed.

(** ** THE OUTPUT RANGE IS NOT UNCONDITIONAL — REFUTED

    One argument holds this premise "effectively already
    answered: the range is UNCONDITIONAL, because [adler32_z] masks both halves
    before folding", verified at three corners including [init = 2 ^ 40] and the
    malformed witness.  **The three corners vary the INIT.  The defect is in the
    INPUT.**

    Witness: [adler32_z 0 false [1000000] = 56948048463], about 13x over [2 ^ 32].
    The [len = 1] fast path ([Checksum.v:415-419]) adds the element to [adl0] and
    normalises with a SINGLE conditional subtraction rather than a [mod], so a
    non-byte element escapes both halves' bounds and the packed value escapes the
    range.  Contrast, computed at the same shape:

      adler32_z 0 false [255]           = 16711935     in range   (a real byte)
      adler32_z 0 false [1000000; 0]    = 2253275727   in range   (len<16 path MODs)
      adler32_z 0 false [1000000]       = 56948048463  OUT        (len=1 path does not)

    So the range needs [ad_wf] on the INPUT — the same guard, and the same [len = 1]
    deviation, that already refuted the two earlier Props at [0 <= init].  **A third
    statement asserted unconditionally over an object whose fast path
    normalises by subtraction instead of [mod]**; this one is symmetric to the
    first two and shows only when the other parameter varies.  A
    three-corner check that holds [bs] fixed cannot see it. *)
Theorem output_range_is_not_unconditional :
  ~ (forall init bs, 0 <= init -> 0 <= adler32_z init false bs < 4294967296).
Proof.
  intro H.
  pose proof (H 0 [1000000] ltac:(lia)) as Hr.
  assert (Hval : adler32_z 0 false [1000000] = 56948048463)
    by (vm_compute; reflexivity).
  rewrite Hval in Hr. lia.
Qed.

(** And the guarded form is the one that survives, with the contrast pinned so the
    guard's necessity is visible at the two neighbouring shapes. *)
Example range_holds_on_bytes_and_on_the_mod_path :
  adler32_z 0 false [255] < 4294967296
  /\ adler32_z 0 false [1000000; 0] < 4294967296
  /\ ~ (adler32_z 0 false [1000000] < 4294967296).
Proof.
  repeat split; vm_compute; try reflexivity; try discriminate.
Qed.

(** ** THE GUARDED RANGE, at the path where all the risk is

    The shape is settled by an independent refutation
    ([adler32_z 1 false [1000000] = 56948114000]): guarded on the BYTES, FREE in the
    init, because the opening masks of [Checksum.adler32_z] discard bits 16 and up of each
    half so a malformed init cannot escape.  Their target:

      forall ad bs, (forall b, In b bs -> 0 <= b < 256) ->
        0 <= adler32_z ad false bs < 4294967296

    **And their margin analysis says where to spend the effort: the whole risk is in
    the [len = 1] path**, the only one with no [mod] — the other three reduce
    [a_sum2] explicitly ([:438]) or via [ad_mod], and were never at risk.  So that
    path is proved here, with the margin they computed made explicit rather than
    asserted: [adl0 <= 65535] and a byte [< 256] give [s0 <= 131055], and
    [131055 - 65521 = 65534 < 65536].  **It survives by two.**

    A bound with a margin of two is exactly the shape to prove rather than inspect:
    properties of this function asserted by inspection have been refuted before. *)
(** ONE conditional subtraction, bounded — stated at the two input bounds the
    [len = 1] path actually reaches, so each use is a single [destruct] plus [lia].

    NO NESTED destructs over a repeated scrutinee: [repeat (destruct (Z.leb_spec ...))] over a term that
    also appears inside the second conditional multiplies the branches, and every
    branch carries the [Z.land] atoms.  The fix: bound
    each conditional ONCE, in its own lemma, and compose.

    NOTE ON THE FAILURE MODE: the nested version did not hang.  It aborted itself
    with SIGNAL 6 at ~47 GB, which is an OUT-OF-MEMORY abort (an OOM GROWS; flat
    memory is the tell of a conversion blowup). *)
Lemma one_sub_bound_narrow : forall x,
  0 <= x <= 65790 -> 0 <= (if Z.leb ADLER_BASE x then x - ADLER_BASE else x) <= 65520.
Proof. intros x Hx. unfold ADLER_BASE. destruct (Z.leb_spec 65521 x); lia. Qed.

Lemma one_sub_bound_wide : forall x,
  0 <= x <= 131055 -> 0 <= (if Z.leb ADLER_BASE x then x - ADLER_BASE else x) <= 65534.
Proof. intros x Hx. unfold ADLER_BASE. destruct (Z.leb_spec 65521 x); lia. Qed.

(** The [len = 1] path's two halves, with the computed margins as the bounds:
    [a <= 65520] because one subtraction from at most [65535 + 255]; then
    [s <= 65534] because [65535 + 65520 = 131055] and [131055 - 65521 = 65534].
    **It survives by two.** *)
Lemma len1_halves_in_range : forall adler b, 0 <= b < 256 ->
  0 <= (if Z.leb ADLER_BASE (Z.land adler 65535 + b)
        then Z.land adler 65535 + b - ADLER_BASE else Z.land adler 65535 + b) <= 65520.
Proof.
  intros adler b Hb.
  assert (Hlo : 0 <= Z.land adler 65535 < 65536)
    by (rewrite land16_mod; apply Z.mod_pos_bound; lia).
  apply one_sub_bound_narrow. lia.
Qed.

Lemma len1_sum2_in_range : forall adler a,
  0 <= a <= 65520 ->
  0 <= (if Z.leb ADLER_BASE (Z.land (Z.shiftr adler 16) 65535 + a)
        then Z.land (Z.shiftr adler 16) 65535 + a - ADLER_BASE
        else Z.land (Z.shiftr adler 16) 65535 + a) <= 65534.
Proof.
  intros adler a Ha.
  assert (Hhi : 0 <= Z.land (Z.shiftr adler 16) 65535 < 65536)
    by (rewrite land16_mod; apply Z.mod_pos_bound; lia).
  apply one_sub_bound_wide. lia.
Qed.

(** So the risky path's return value is packed from two in-range halves, hence inside
    [2 ^ 32].  The other three paths reduce [a_sum2] by an explicit [mod] and were
    never at risk — which is why the effort went here. *)
Corollary len1_output_in_range : forall adler b, 0 <= b < 256 ->
  0 <= Z.lor
         (if Z.leb ADLER_BASE (Z.land adler 65535 + b)
          then Z.land adler 65535 + b - ADLER_BASE else Z.land adler 65535 + b)
         (Z.shiftl
            (if Z.leb ADLER_BASE (Z.land (Z.shiftr adler 16) 65535
                                  + (if Z.leb ADLER_BASE (Z.land adler 65535 + b)
                                     then Z.land adler 65535 + b - ADLER_BASE
                                     else Z.land adler 65535 + b))
             then Z.land (Z.shiftr adler 16) 65535
                  + (if Z.leb ADLER_BASE (Z.land adler 65535 + b)
                     then Z.land adler 65535 + b - ADLER_BASE
                     else Z.land adler 65535 + b) - ADLER_BASE
             else Z.land (Z.shiftr adler 16) 65535
                  + (if Z.leb ADLER_BASE (Z.land adler 65535 + b)
                     then Z.land adler 65535 + b - ADLER_BASE
                     else Z.land adler 65535 + b)) 16)
       < 4294967296.
Proof.
  intros adler b Hb.
  pose proof (len1_halves_in_range adler b Hb) as Ha.
  pose proof (len1_sum2_in_range adler _ Ha) as Hs.
  apply packed_lt_2_32; lia.
Qed.

(* ######################################################################### *)
(* 8.  CANONICALITY IS A SECOND PROPERTY, AND ONLY ONE PATH THREATENS IT       *)
(* ######################################################################### *)

(** WHAT THE TREE ALREADY PROVES.  The mathematical core of §4 is
    already Qed'd:

      - [Common/ZChecksum.adl_raw_mod] (:490) — THE DEFERRAL CONGRUENCE, the
        exact fact DeclIface §4's prose names ("ZChecksum's deferral
        congruence"): reducing once at the end of a block equals reducing after
        every byte.  This is what licenses NMAX blocking.
      - [Common/ZChecksum.adl_canon] (:512) — CANONICALITY of [adl], with a
        comment that states the same conclusion: "which is
        what lets a CHAIN of [adler32] calls satisfy the next call's
        precondition ... canonicality is a real precondition of the compiled
        code and not a modelling convenience.  (Without it the walk's postcondition
        is FALSE at [len = 1] for a non-canonical input.)"
      - [Z/ZChkAdl.adl_raw_app] (:33) — the append law.
      - [Z/ZChkAdl.condsub] (:61) — the conditional subtraction as an
        EQUALITY with [mod], on [0 <= x < 2 * ABASE].

    So §4 is not "a four-path case split from scratch"; it is a BRIDGE between
    [Checksum.adler32_z] (the tree's transcription, which the interface clause
    names) and [ZChecksum.adl]/[adl_raw] (where the algebra already lives).
    Both constants agree — [ZChecksum.ABASE = 65521 = Checksum.ADLER_BASE] and
    both [NMAX = 5552] — pinned below rather than assumed.

    SUBSUMPTION: [condsub] is STRONGER
    than [one_sub_bound_narrow], because an equality with [mod] yields the
    range and composes, where a range only bounds.  [one_sub_bound_wide] is
    NOT subsumed, and the reason is the interesting one: its domain
    ([x <= 131055]) reaches ABOVE [2 * ABASE - 1 = 131041], and that is exactly
    where [condsub] is false — the conditional subtraction stops being a [mod]
    there.  That gap is not an artifact of the statement; it is the corner
    [Checksum.v:415-419] warns about, and it is where the next result lives. *)

Lemma abase_agrees_with_adler_base : ZChecksum.ABASE = ADLER_BASE.
Proof. reflexivity. Qed.

Lemma nmax_agrees : ZChecksum.NMAX = Checksum.NMAX.
Proof. reflexivity. Qed.

(** ** The two properties, and a single value that separates them

    "The output range" has been used for two different Props, and
    they are not the same one:

      FITS-WORD    [0 <= adler32_z a isnull bs < 2 ^ 32]
                   — guarded on the BYTES, FREE in the init (adopted
                     after two independent refutations of the unguarded form).
      CANONICAL    [AdWf (adler32_z a isnull bs)], both halves below BASE
                   — what the NEXT chunk's bit-16 split needs, hence what the
                     composition law consumes.

    They differ, and one value shows it: with [a = 2 ^ 32 - 16] (low half 65520,
    high half 65535 — a legal word, NOT canonical) and the single byte [0],

      adler32_z (2^32 - 16) false [0] = 4294901744

    which is BELOW [2 ^ 32] (fits-word holds) and whose high half is 65534,
    ABOVE BASE (canonical fails).  The byte is a real byte, so [ad_wf] holds:
    the separation is not reached through a malformed input, only through a
    non-canonical init.  **So fits-word cannot be strengthened to canonicality
    by adding a byte hypothesis; it needs a hypothesis on the init, and that is
    a different guard from the one already settled.**

     For fits-word the [len = 1] margin is two (65534 < 65536); for
    canonicality the same 65534 is a FAILURE by fourteen: the two properties
    have different ceilings. *)

Definition noncanon_init : Z := 4294967280.

Lemma noncanon_init_is_not_adwf : ~ AdWf noncanon_init.
Proof.
  unfold AdWf, noncanon_init, ADLER_BASE.
  intros [_ Hh].
  assert (Hv : Z.land (Z.shiftr 4294967280 16) 65535 = 65535) by reflexivity.
  rewrite Hv in Hh. lia.
Qed.

Theorem len1_does_not_restore_canonicality :
  ad_wf false [0]
  /\ 0 <= adler32_z noncanon_init false [0] < 4294967296
  /\ ~ AdWf (adler32_z noncanon_init false [0]).
Proof.
  split; [split; [intros b Hin; cbn in Hin; destruct Hin as [<-|[]]; lia
                 | discriminate]|].
  assert (Hval : adler32_z noncanon_init false [0] = 4294901744)
    by (vm_compute; reflexivity).
  rewrite Hval. split; [lia|].
  unfold AdWf, ADLER_BASE. intros [_ Hh].
  assert (Hv : Z.land (Z.shiftr 4294901744 16) 65535 = 65534) by reflexivity.
  rewrite Hv in Hh. lia.
Qed.

(** ** The state-level invariant, and the structural surprise

    Where the cost might be expected: the [len >= 16] path, with NMAX blocking,
    [ad_inner]'s 347 iterations and a fuelled outer loop.  Where it actually is:
    NOWHERE.  **Every exit of that path passes through [ad_mod], so it needs no
    bound on anything** — not on the bytes, not on the init.  The fuelled loop
    either ran at least once (and its state is [ad_mod]-reduced) or did not run
    at all (and then its residue is the whole input list, which the [length = 0]
    test excludes).  The expensive-looking path is the free one.

    The one that costs is [len < 16], which reduces [a_sum2] by a [mod] but the
    ADLER half by a single conditional subtraction — so it needs the growth
    bound ([ad_run_bound]) to know the operand is below [2 * BASE]. *)

Definition AdWfSt (s : AdSt) : Prop :=
  0 <= a_adler s < ADLER_BASE /\ 0 <= a_sum2 s < ADLER_BASE.

Lemma ad_mod_wf : forall s, AdWfSt (ad_mod s).
Proof.
  intros s. unfold AdWfSt, ad_mod. cbn [a_adler a_sum2].
  split; apply Z.mod_pos_bound; unfold ADLER_BASE; lia.
Qed.

(** The fuelled NMAX loop leaves a state that is either untouched or reduced.
    Stated as a disjunction over the WHOLE pair, so the "untouched" case carries
    the residue and can be refuted by the caller's [length] test. *)
Lemma ad_nmax_id_or_mod : forall f s l,
  ad_nmax f s l = (s, l) \/ exists s', fst (ad_nmax f s l) = ad_mod s'.
Proof.
  induction f as [|f IH]; intros s l; cbn [ad_nmax].
  - left. reflexivity.
  - destruct (Z.leb Checksum.NMAX (Z.of_nat (length l))) eqn:E.
    + destruct (ad_inner 347%nat s l) as [s1 l1] eqn:E2.
      destruct (IH (ad_mod s1) l1) as [H|[s2 H]].
      * right. exists s1. rewrite H. reflexivity.
      * right. exists s2. exact H.
    + left. reflexivity.
Qed.

(* ######################################################################### *)
(* 9.  ONE CASE ANALYSIS, TWO CONSUMERS                                       *)
(* ######################################################################### *)

(** The conditional subtraction, NAMED.  Everything above states it inline, which
    is why those statements are unreadable and why a first proof of one of them
    is very costly: the term appears twice in the [len = 1] path and an
    inline [destruct] over a repeated scrutinee multiplies branches.  With a name
    it is one atom, each bound is one [destruct], and the composition is free. *)
Definition csub (x : Z) : Z := if Z.leb ADLER_BASE x then x - ADLER_BASE else x.

(** [csub] IS [mod ADLER_BASE] exactly on [0 <= x < 2 * ADLER_BASE], which is
    [Z/ZChkAdl.condsub] (:61) at the model's polarity.  Their form tests
    [Z.leb x 65520] because that is the branch the compiled code emits; the two
    are the same function with the arms swapped, and the bridge is Qed'd below so
    a consumer can move between the model and the walk without re-deriving it. *)
Lemma csub_is_mod : forall x, 0 <= x < 2 * ADLER_BASE -> csub x = x mod ADLER_BASE.
Proof.
  intros x Hx. unfold csub, ADLER_BASE in *.
  destruct (Z.leb_spec 65521 x) as [H|H].
  - rewrite <- (Z.mod_add x (-1) 65521) by lia. symmetry. apply Z.mod_small. lia.
  - symmetry. apply Z.mod_small. lia.
Qed.

Lemma csub_polarity : forall x, csub x = if Z.leb x 65520 then x else x - ADLER_BASE.
Proof.
  intros x. unfold csub, ADLER_BASE.
  destruct (Z.leb_spec 65521 x); destruct (Z.leb_spec x 65520); try reflexivity; lia.
Qed.

Corollary csub_range : forall x, 0 <= x < 2 * ADLER_BASE -> 0 <= csub x < ADLER_BASE.
Proof.
  intros x Hx. rewrite (csub_is_mod x Hx).
  apply Z.mod_pos_bound. unfold ADLER_BASE. lia.
Qed.

(** AND THE DOMAIN WHERE IT STOPS BEING A [mod], which is the whole content of the
    [len = 1] corner: [csub] still lands inside a 16-bit half up to 131055, but it
    lands at or above BASE from 131042 on.  That window [131042 .. 131055] is
    exactly fourteen wide, it is unreachable from a canonical init (which caps the
    sum at 131040), and it is where [noncanon_init] sits. *)
Lemma csub_fits_half : forall x, 0 <= x <= 131055 -> 0 <= csub x < 65536.
Proof.
  intros x Hx. unfold csub, ADLER_BASE. destruct (Z.leb_spec 65521 x); lia.
Qed.

(** The tight low-half bound, RE-EXPRESSED rather than re-proved: this is
    [one_sub_bound_narrow] in the [csub] vocabulary, and it cites it instead of
    repeating the [destruct]/[lia].  Keeping both forms is deliberate — a consumer
    cites the raw one — but only one of them carries a proof. *)
Corollary csub_le_65520 : forall x, 0 <= x <= 65790 -> 0 <= csub x <= 65520.
Proof. intros x Hx. unfold csub. apply one_sub_bound_narrow. exact Hx. Qed.

Lemma csub_escapes_base_above_2base : forall x,
  2 * ADLER_BASE <= x <= 131055 -> ADLER_BASE <= csub x.
Proof.
  intros x Hx. unfold csub, ADLER_BASE in *.
  destruct (Z.leb_spec 65521 x); lia.
Qed.

Lemma adwf_one : AdWf 1.
Proof.
  unfold AdWf.
  assert (H1 : Z.land 1 65535 = 1) by reflexivity.
  assert (H2 : Z.land (Z.shiftr 1 16) 65535 = 0) by reflexivity.
  rewrite H1, H2. unfold ADLER_BASE. split; lia.
Qed.

(** The [len = 1] path as a [reflexivity] lemma — the reduction packaged rather
    than performed by a tactic, the idiom [Z/ZChkAdl] adopted for the same
    reason (neither [cbn] nor [simpl] points at the right subterm here). *)
Lemma adler32_z_len1_csub : forall a b,
  adler32_z a false [b]
  = Z.lor (csub (Z.land a 65535 + b))
          (Z.shiftl (csub (Z.land (Z.shiftr a 16) 65535 + csub (Z.land a 65535 + b))) 16).
Proof. reflexivity. Qed.

(** ** THE SHARED CASE ANALYSIS

    Off the [len = 1] path, the result is packed from two halves that are BOTH
    below BASE — with no hypothesis on the init at all.  This is the one pass over
    [adler32_z]'s structure; canonicality and fits-word are both corollaries of
    it, which is the point (publish for the furthest consumer: a case analysis
    re-done per property is the same work twice and drifts).

    Per path: [isnull] returns 1; [len < 16] mods [a_sum2] and needs the growth
    bound for the adler half; [len >= 16] passes every exit through [ad_mod] and
    so needs nothing. *)
Lemma adler32_z_packed_off_len1 : forall a isnull bs,
  ad_wf isnull bs -> Z.of_nat (length bs) <> 1 ->
  exists lo hi, adler32_z a isnull bs = Z.lor lo (Z.shiftl hi 16)
             /\ 0 <= lo < ADLER_BASE /\ 0 <= hi < ADLER_BASE.
Proof.
  intros a isnull bs [Hb Hnull] Hlen.
  assert (Hmask : 0 <= Z.land a 65535 < 65536)
    by (rewrite land16_mod; apply Z.mod_pos_bound; lia).
  unfold adler32_z. cbv zeta.
  destruct (Z.eqb (Z.of_nat (length bs)) 1) eqn:E1.
  { apply Z.eqb_eq in E1. lia. }
  destruct isnull.
  { exists 1, 0. split; [reflexivity|]. unfold ADLER_BASE. lia. }
  destruct (Z.ltb (Z.of_nat (length bs)) 16) eqn:E3.
  - (* len < 16: the adler half is one conditional subtraction, so it needs the
       growth bound; [Z.land a 65535 <= 65535] plus fifteen bytes is 69360, and
       69360 < 2 * ADLER_BASE = 131042 with room to spare. *)
    apply Z.ltb_lt in E3.
    destruct (ad_run_bound bs
                {| a_adler := Z.land a 65535 ; a_sum2 := Z.land (Z.shiftr a 16) 65535 |}
                Hb ltac:(cbn [a_adler]; lia)) as [Hge Hle].
    cbn [a_adler] in Hge, Hle.
    assert (Hlen15 : Z.of_nat (length bs) <= 15) by lia.
    match goal with
    | |- exists lo hi, Z.lor _ (Z.shiftl (?S mod _) _) = _ /\ _ =>
        exists (csub (a_adler (ad_run {| a_adler := Z.land a 65535 ;
                                         a_sum2 := Z.land (Z.shiftr a 16) 65535 |} bs))),
               (S mod ADLER_BASE)
    end.
    split; [reflexivity|]. split.
    + apply csub_range. unfold ADLER_BASE in *. lia.
    + apply Z.mod_pos_bound. unfold ADLER_BASE. lia.
  - (* len >= 16: EVERY exit is [ad_mod]-reduced, so no bound is needed.  The
       fuelled NMAX loop either ran (reduced state) or did not (residue is the
       whole input, which the [length = 0] test excludes because len >= 16). *)
    apply Z.ltb_ge in E3.
    match goal with
    | |- context[ad_nmax ?f ?s ?l] =>
        assert (Hdisj : ad_nmax f s l = (s, l)
                        \/ exists s', fst (ad_nmax f s l) = ad_mod s')
          by (apply ad_nmax_id_or_mod);
        destruct (ad_nmax f s l) as [st1 l1] eqn:E4
    end.
    destruct (Nat.eqb (length l1) 0) eqn:E5.
    + apply Nat.eqb_eq in E5.
      assert (Hwf : AdWfSt st1).
      (* NO [rewrite E4 in H]: [destruct ... eqn:E4] has ALREADY substituted the
         pattern into [Hdisj], so the hypothesis reads [(st1, l1) = (s, l)] and a
         rewrite reports "found no subterm" — an error about what the tactic
         already did, not about the fact. *)
      { destruct Hdisj as [H|[s' H]].
        - injection H as _ Hl1. subst l1. lia.
        - cbn [fst] in H. subst st1. apply ad_mod_wf. }
      exists (a_adler st1), (a_sum2 st1). split; [reflexivity|]. exact Hwf.
    + match goal with
      | |- context[ad_blk16 ?f ?s ?l] => destruct (ad_blk16 f s l) as [sa l2] eqn:E6
      end.
      exists (a_adler (ad_mod (ad_run sa l2))), (a_sum2 (ad_mod (ad_run sa l2))).
      split; [reflexivity|]. apply ad_mod_wf.
Qed.

(** THE SHARPENING that makes the composition law's guard cheap: three of the four
    paths RESTORE canonicality, with no hypothesis on the incoming adler.  So the
    invariant is owed at exactly one chunk length. *)
Theorem adler32_z_restores_adwf : forall a isnull bs,
  ad_wf isnull bs -> Z.of_nat (length bs) <> 1 -> AdWf (adler32_z a isnull bs).
Proof.
  intros a isnull bs Hwf Hlen.
  destruct (adler32_z_packed_off_len1 a isnull bs Hwf Hlen) as [lo [hi [Heq [Hlo Hhi]]]].
  rewrite Heq. apply adwf_of_halves; assumption.
Qed.

(** The [len = 1] path with the guard: a canonical init caps the sum2 operand at
    [65520 + 65520 = 131040], one short of the window where [csub] escapes BASE.
    **The guard buys exactly two.** *)
Lemma len1_adwf_guarded : forall a b,
  AdWf a -> 0 <= b < 256 -> AdWf (adler32_z a false [b]).
Proof.
  intros a b [Hlo Hhi] Hb.
  rewrite adler32_z_len1_csub.
  assert (Hu : 0 <= csub (Z.land a 65535 + b) < ADLER_BASE)
    by (apply csub_range; unfold ADLER_BASE in *; lia).
  apply adwf_of_halves; [exact Hu|].
  apply csub_range. unfold ADLER_BASE in *. lia.
Qed.

Theorem adler32_z_preserves_adwf : forall a isnull bs,
  AdWf a -> ad_wf isnull bs -> AdWf (adler32_z a isnull bs).
Proof.
  intros a isnull bs Ha Hwf.
  destruct (Z.eq_dec (Z.of_nat (length bs)) 1) as [E|E].
  - destruct Hwf as [Hb Hnull].
    assert (Hl : length bs = 1%nat) by lia.
    destruct bs as [|x [|y r]]; try (cbn in Hl; discriminate).
    destruct isnull; [specialize (Hnull eq_refl); discriminate|].
    apply len1_adwf_guarded; [exact Ha|apply Hb; left; reflexivity].
  - apply adler32_z_restores_adwf; assumption.
Qed.

(** ** The fits-word property, generalised from one path to all four

    A statement at [len = 1] alone would follow the margin analysis, which puts all
    the risk there; the generalisation costs nothing extra:
    off that path the halves are below BASE, and on it they are below 65536.
    **Free in the init entirely** — not even [0 <= a], because both halves are
    masked and [Z.land _ 65535] lands in [0, 65536) for every integer, negatives
    included. *)
Theorem adler32_z_fits_word : forall a isnull bs,
  ad_wf isnull bs -> 0 <= adler32_z a isnull bs < 4294967296.
Proof.
  intros a isnull bs Hwf.
  destruct (Z.eq_dec (Z.of_nat (length bs)) 1) as [E|E].
  - destruct Hwf as [Hb Hnull].
    assert (Hl : length bs = 1%nat) by lia.
    destruct bs as [|x [|y r]]; try (cbn in Hl; discriminate).
    destruct isnull; [specialize (Hnull eq_refl); discriminate|].
    assert (Hbx : 0 <= x < 256) by (apply Hb; left; reflexivity).
    assert (Hmask : 0 <= Z.land a 65535 < 65536)
      by (rewrite land16_mod; apply Z.mod_pos_bound; lia).
    assert (Hmaskh : 0 <= Z.land (Z.shiftr a 16) 65535 < 65536)
      by (rewrite land16_mod; apply Z.mod_pos_bound; lia).
    rewrite adler32_z_len1_csub.
    (* The low half needs the TIGHT bound [<= 65520], not merely [< 65536]: the
       high half's operand is [65535 + csub_low], and with [csub_low <= 65535]
       that is 131070, past [csub_fits_half]'s domain.  With [csub_low <= 65520]
       it is 131055 — the domain boundary EXACTLY.  This is where "survives by
       two" actually lives, and it is an equality, not a margin with slack. *)
    assert (Hu : 0 <= csub (Z.land a 65535 + x) <= 65520)
      by (apply csub_le_65520; lia).
    apply packed_lt_2_32; [lia|].
    apply csub_fits_half. lia.
  - destruct (adler32_z_packed_off_len1 a isnull bs Hwf E) as [lo [hi [Heq [Hlo Hhi]]]].
    rewrite Heq. apply packed_adler_lt_2_32; assumption.
Qed.

(* ######################################################################### *)
(* 10.  THE CLOSED FORM that [Checksum.v] names                                *)
(* ######################################################################### *)

(** [Checksum.v:512-522] names the adler closed form as proved here and describes it
    precisely: *"[adler32_z] vs [ad_run] then one [mod]. [ad_run_cong] is the
    inductive core; the proof is the case split over the four return
    paths and the range facts that turn the conditional subtractions into
    [mod]."*  Section 9 above is that case split and those range facts.  This
    section assembles them, so the item closes on its own terms.

    And the tree had already built more of the core than its note claims — three
    more Qed'd facts:

      [Checksum.v]     [ad_do16_split]  DO16 on >=16 bytes is [ad_run] on the prefix
      [Checksum.v]     [ad_run_cong]    reducing the state before a block is sound
      [Checksum.v]     [ad_mod_cong]    and [ad_mod] does not move anything mod BASE

    THE BLOCKING NEEDS NO INDEX ARITHMETIC.  A plan of
    [ad_inner n s l = (ad_run s (firstn (16*n) l), skipn (16*n) l)] and the
    [firstn]/[skipn]/[min] juggling that goes with it is
    unnecessary: state the invariant as **"running the RESIDUE from the CURRENT
    state"**, and every consumption step preserves it EXACTLY while every
    reduction step preserves it mod BASE.  The consumed prefix never has to be
    named, so no length hypothesis is needed either — [ad_don] on a short list
    consumes all of it and the equation still holds. *)

Lemma ad_run_cons : forall s b r, ad_run s (b :: r) = ad_run (ad_do1 s b) r.
Proof. reflexivity. Qed.

Lemma ad_run_app : forall xs ys s, ad_run s (xs ++ ys) = ad_run (ad_run s xs) ys.
Proof. intros xs ys s. unfold ad_run. apply fold_left_app. Qed.

(** UNCONDITIONAL, and that is the point: [ad_don] either takes [n] bytes or
    exhausts the list, and in both cases what remains to run is unchanged. *)
Lemma ad_don_preserves : forall n s l,
  ad_run (fst (ad_don n s l)) (snd (ad_don n s l)) = ad_run s l.
Proof.
  induction n as [|n IH]; intros s l; cbn [ad_don].
  - reflexivity.
  - destruct l as [|b r]; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma ad_inner_preserves : forall n s l,
  ad_run (fst (ad_inner n s l)) (snd (ad_inner n s l)) = ad_run s l.
Proof.
  induction n as [|n IH]; intros s l; cbn [ad_inner].
  - reflexivity.
  - pose proof (ad_don_preserves 16%nat s l) as H.
    destruct (ad_do16 s l) as [s' l'] eqn:E.
    unfold ad_do16 in E. rewrite E in H. cbn [fst snd] in H.
    rewrite IH, H. reflexivity.
Qed.

Lemma ad_blk16_preserves : forall f s l,
  ad_run (fst (ad_blk16 f s l)) (snd (ad_blk16 f s l)) = ad_run s l.
Proof.
  induction f as [|f IH]; intros s l; cbn [ad_blk16].
  - reflexivity.
  - destruct (Z.leb 16 (Z.of_nat (length l))) eqn:E16; [|reflexivity].
    pose proof (ad_don_preserves 16%nat s l) as H.
    destruct (ad_do16 s l) as [s' l'] eqn:E.
    unfold ad_do16 in E. rewrite E in H. cbn [fst snd] in H.
    rewrite IH, H. reflexivity.
Qed.

Definition AdSameMod (u v : AdSt) : Prop :=
  a_adler u mod ADLER_BASE = a_adler v mod ADLER_BASE
  /\ a_sum2 u mod ADLER_BASE = a_sum2 v mod ADLER_BASE.

Lemma adsamemod_refl : forall u, AdSameMod u u.
Proof. intros u. split; reflexivity. Qed.

Lemma adsamemod_trans : forall u v w, AdSameMod u v -> AdSameMod v w -> AdSameMod u w.
Proof. intros u v w [A1 B1] [A2 B2]. split; congruence. Qed.

(** The one place a reduction happens mid-stream, discharged by the tree's own
    [ad_run_cong] and [ad_mod_cong] rather than re-derived. *)
Lemma ad_run_ad_mod_samemod : forall s l, AdSameMod (ad_run (ad_mod s) l) (ad_run s l).
Proof.
  intros s l. destruct (ad_mod_cong s) as [Ha Hs].
  destruct (ad_run_cong l (ad_mod s) s Ha Hs) as [A B]. split; assumption.
Qed.

(** The fuelled NMAX loop is sound: reduce every 5552 bytes or never, the answer
    mod BASE is the same.  No fuel side condition, no length side condition. *)
Lemma ad_nmax_samemod : forall f s l,
  AdSameMod (ad_run (fst (ad_nmax f s l)) (snd (ad_nmax f s l))) (ad_run s l).
Proof.
  induction f as [|f IH]; intros s l; cbn [ad_nmax].
  - apply adsamemod_refl.
  - destruct (Z.leb Checksum.NMAX (Z.of_nat (length l))) eqn:EN; [|apply adsamemod_refl].
    pose proof (ad_inner_preserves 347%nat s l) as H.
    destruct (ad_inner 347%nat s l) as [s' l'] eqn:E.
    cbn [fst snd] in H.
    eapply adsamemod_trans; [apply IH|].
    eapply adsamemod_trans; [apply ad_run_ad_mod_samemod|].
    rewrite H. apply adsamemod_refl.
Qed.

(** ** The closed form *)

Definition ad_state0 (a : Z) : AdSt :=
  {| a_adler := Z.land a 65535 ; a_sum2 := Z.land (Z.shiftr a 16) 65535 |}.

Definition ad_closed (a : Z) (bs : list Z) : Z :=
  Z.lor (a_adler (ad_run (ad_state0 a) bs) mod ADLER_BASE)
        (Z.shiftl (a_sum2 (ad_run (ad_state0 a) bs) mod ADLER_BASE) 16).

Lemma ad_closed_is_adwf : forall a bs, AdWf (ad_closed a bs).
Proof.
  intros a bs. unfold ad_closed.
  apply adwf_of_halves; apply Z.mod_pos_bound; unfold ADLER_BASE; lia.
Qed.

Lemma ad_run_singleton : forall s b,
  ad_run s [b] = {| a_adler := a_adler s + b ; a_sum2 := a_sum2 s + (a_adler s + b) |}.
Proof. reflexivity. Qed.

(** OFF the [len = 1] path the closed form needs NO hypothesis on the init — the
    same asymmetry as canonicality, and for the same reason.  [isnull] must be
    false: at [isnull = true] the function returns 1 rather than the accumulated
    value ([adler32.c:80-81], the deferred NULL test noted at [Checksum.adler32_z]),
    so the closed form is genuinely false there and the boolean is a real side
    condition, not an artifact. *)
Lemma adler32_z_closed_form_nn : forall a bs,
  ad_wf false bs -> Z.of_nat (length bs) <> 1 ->
  adler32_z a false bs = ad_closed a bs.
Proof.
  ltac2:(KReplay.run1 (kr_t_GtAdlerChunk ()) [] "p%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000NS11Q10O1g000ng002KS12f0O2g002kS13Q10g003FS14Q10f0f2O3Q13g003]S15g0049S16f1O2S17g004WS18f1g0053S19g005QS1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g0066S1;O1O1S1<O1S1=O1S1>O1O1O1O1S1?O1O2O2S1@pB1000i201bpB1120g006[S1Ag0075S1BQ12g007US1CO3S1DQ1AQ11Q10O1f2g0085S1EQ10O1O3pB1000g008US1FQ1AQ10g008nS1Gg009NS1HQ10f2O2O1Q19Q1;O1O3O1Q1AQ10g009nS1If4Q12f3O3g00;OS1Jf4f3O2O3pB1000f0Q10Q14Q10f0f4O3Q1@pB1000pB1120Q1DQ1AQ11Q10O1f5Q1EQ10O1O3pB1000Q1FQ1AQ10Q1GQ1HQ10f5O2S1KO1Q19Q1;O1O3O1g00<fS1LQ10g00=DS1Mf7Q19Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1?O1O1O1O1O1O1O1O1O1S1NO2Q10Q13Q15Q16f0O2S1OQ18f0Q1NO2O2i211zpB0121g00=dS1Pf7Q1Ng00>KS1QQ1HQ10f6O2S1RO1Q15Q16Q1GQ1RO1O2Q1Eg00?0S1SO1Q11Q1SO1g00?\S1TQ10O1g00@:S1UQ10O1g00@XS1Vg00A<S1WQ10O1g00AgS1Xg00BFS1YQ1Yg00BfS1Zg00CFS1[Q10g00D1S1\Q10Q16O2S1]g00DTS1^Q1\Q10Q1NO2S1_O4g00E;S1`O7g00E[Q1WQ10O1Q1ZO2S1ag00F=f0f2g00FoS1bQ1BQ1CO2Q1AQ1Bg00GIf0f2O2Q1CO3dg00H5Q10Q16f1O3O4S1ci224__ffpB2122i238__varmappB2123i245__witpB2124Q18Q16Q1NO2f0i257__arithpB2125i264cstrpB2126O3g00HTS1df7Q19g00I2S1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1;O1O1S1fO1S1gO1O1O1O1S1hO1O1O1O1S1iO1O1O1O1O1S1jO2S1kg00IWf7O1O6Q13Q15Q16Q1kO2Q18Q1kQ1NO2O2g00JoS1lQ1GQ1HQ10f7O2S1mO1S1nQ19Q1;O1O2S1oQ1BQ1bQ1Bf0O2S1pQ1AQ1BQ1lQ1GQ1HQ10f8O2S1qO1Q19Q1;O1O2f0O3Q1BQ1AQ1BQ1lQ1GQ1HQ10f:O2S1rO1S1sQ19Q1;O1O2f0O3Q1AQ10Q1BQ10f1g00KLS1tQ1BQ10g00KiS1ug00LFS1vg00MhS1wQ1df<Q1jO2S1xg00NES1yQ10g00NaS1zf;Q16O4O2S1{O2g00O@S1|Q1{Q1vO2Q1{n0100000020000S1}g00O]S1~Q1BQ10Q1uQ1vQ1wQ1dg00P=S20f<Q19Q1>O1S21O2Q1jO2S22Q1}O2S23O2Q1|Q23Q1vO2Q23n0100000020101Q21O2O2Q1BQ10g00P]S24Q1GQ1HQ10f;O2S25O1S26Q21O2S27Q1tQ1BQ10Q1uQ1vg00Q:S28g00RYS29g00T7S2:Q1xQ22O2S2;f;O2S2<O1S2=O2Q1|Q2=Q1vO2Q2=n0100000020101Q1~Q1Mg00UUS2>Q2<O1Q1vO2Q21O2S2?O2g00W3S2@g00WSS2AQ11Q10O1Q10g00Y1S2Bg00ZPS2Cg00ZoS2Dg00[OS2EQ26g00[lS2FO2O1O1Q2;f;O3Q1tQ28Q1BQ2Ag00]HS2GQ1HQ10f0O2Q1zO2S2Hf1Q2@Q2AQ11Q10O1Q2Ag00]hS2IQ2CQ2DQ2EQ1GQ1HQ10f=O2O1S2JQ21O2O1O1f1f0O3g00_HS2KQ29f1f0O2O1S2Li271xi282sai292l2n2001127000120128129n0100000020000S2MO1Q1~Q2>Q2MO1Q21O2O2i2:3st1i2;2l1n200112700012112:12;n0100000020101n0100000020101Q1tQ1MQ2=Q1vO2Q2?O2O3i2<2E1pB112<f1Q1AQ1BQ1lQ1GQ1HQ10f9O2S2NO1S2OQ19Q1;O1O2S2PQ1CO3Q10Q10Q13Q1AQ1BQ1lf1f0O2Q1CO3Q1AQ10f2f1O3pB1000S2QQ1AQ10f1f0O3Q1AQ1BQ1lf2f1O2Q1CO3S2RpB1000Q2RQ1AQ10f3f2O3pB1000g00`ff1f0O2f1n2001000000120000000i2=1mpB012=i2>1npB012>Q10Q10Q2QpB112=pB112>f0Q26Q19Q1;O1f1O3Q1AQ10Q26Q19Q1;O1O3Q1QQ1HQ10f<O2S2SO1Q15Q16Q1GQ2SO1S2TO2g00aFS2UQ2>Q29Q2:Q1df>Q1jO2Q1dQ20f>Q21O2Q1jO2O2f=O2O1S2VQ1vO2Q15Q16Q2VO2Q15Q16Q1vO2S2WQ15Q16Q1MQ2>Q29Q2:Q1df@Q1jO2Q1dQ20f@Q21O2Q1jO2O2S2Xf?O2S2YO1Q1vO2O2pB1000pB1000Q2UQ28Q29Q2:Q1df?Q1jO2Q1dQ20f?Q21O2Q1jO2O2S2Zf>O2S2[O1S2\Q1vO2Q15Q16Q2\O2Q2WQ15Q16Q1MQ28Q29Q2:Q1dfAQ1jO2S2]Q1dQ20fAQ21O2Q1jO2O2S2^f@O2O1S2_Q1vO2S2`O2pB1000pB1000g00b7S2aQ28Q2YO1S2bQ1vO2Q1FQ1AQ10Q1vQ16O3S2cO1S2dQ1AQ10Q2_Q1wg00bXS2eQ1vQ2EQ2_Q1vO2O2Q2`O2O3pB1000Q1PQ2_Q1vO2Q18Q16Q1vO2S2fQ13Q15Q16Q1MQ28Q29Q2:Q1dfBQ1jO2S2gQ1dQ20fBQ21O2Q1jO2O2S2hfAO2S2iO1S2jQ1vO2S2kO2Q18Q2kQ1vO2O2pB1000g00c5S2lQ2jQ1vO2Q18Q1vQ16O2S2mQ13Q18Q1vQ1MQ28Q29Q2:Q1dfCQ1jO2S2nQ1dQ20fCQ21O2Q1jO2O2S2ofBO2O1S2pQ1vO2S2qO2Q15Q2qQ16O2O2pB1000g00c\S2rQ2pQ1vO2Q2cQ1AQ10Q2EQ28Q29Q2:Q1dfDQ1jO2S2sQ1dQ20fDQ21O2Q1jO2O2S2tfCO2O1S2uQ1vO2Q16O3pB1000g00dBS2vQ2uQ1vO2Q2cQ1AQ10Q1MQ28Q29Q2:Q1dfEQ1jO2Q1dQ20fEQ21O2Q1jO2O2S2wfDO2O1S2xQ1vO2Q2xO3pB1000Q2EQ2xQ1vO2Q10Q1MQ28Q29Q2:Q1dfFQ1jO2S2yQ1dQ20fFQ21O2Q1jO2O2fEO2S2zO1Q1vO2Q10Q2aQ2>Q29Q2:Q1dfGQ1jO2Q1dQ20fGQ21O2Q1jO2O2S2{fFO2S2|O1Q1vO2Q2dQ1AQ10Q2>Q29Q2:Q1dfHQ1jO2S2}Q1dQ20fHQ21O2Q1jO2O2S2~fGO2S30O1S31Q1wQ2eQ1vQ2EQ31Q1vO2O2Q1MQ31Q1vO2S32O2O3pB1000Q1PQ31Q1vO2Q2fQ13Q15Q16Q1MQ2>Q29Q2:Q1dfIQ1jO2S33Q1dQ20fIQ21O2Q1jO2O2fHO2S34O1S35Q1vO2S36O2Q18Q36Q1vO2O2pB1000Q2lQ35Q1vO2Q2mQ13Q18Q1vQ1MQ2>Q29Q2:Q1dfJQ1jO2S37Q1dQ20fJQ21O2Q1jO2O2S38fIO2S39O1S3:Q1vO2S3;O2Q15Q3;Q16O2O2pB1000Q2rQ3:Q1vO2Q2cQ1AQ10Q2EQ2>Q29Q2:Q1dfKQ1jO2S3<Q1dQ20fKQ21O2Q1jO2O2fJO2S3=O1S3>Q1vO2Q16O3pB1000Q2vQ3>Q1vO2Q2cQ1AQ10Q1MQ2>Q29Q2:Q1dfLQ1jO2Q1dQ20fLQ21O2Q1jO2O2fKO2S3?O1S3@Q1vO2S3AQ3@O3pB1000Q2EQ3@Q1vO2Q10Q1MQ2>Q29Q2:Q1dfMQ1jO2S3BQ1dQ20fMQ21O2Q1jO2O2fLO2S3CO1Q1vO2Q10Q13Q15Q16Q1dfNQ1jO2S3DO2Q18Q3DQ1NO2Q1AQ10Q1tQ1BQ10Q1uQ1vQ1wQ1dfOQ1jO2Q1yQ10Q1zfNQ16O4O2S3EO2Q1|Q3EQ1vO2Q3En0100000020000S3FQ1~Q1BQ10Q1uQ1vQ1wQ1dQ20fOQ21O2Q1jO2Q3FO2S3GO2Q1|Q3GQ1vO2Q3Gn0100000020101Q21O2O2Q1tf8Q1~f1Q21O2O2O3fFQ15Q16Q1dfPQ1jO2O2Q18Q1dfQQ1jO2Q1NO2p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10g00dhS3HQ1Sg00eHS3Ig00f4S3JQ10g00f]Q10g00gFQ10g00ggQ1;O1O2g00hES3KQ10Q2CQ1zO1O2S3LO3Q3KQ10Q1zO2S3MO3g00hnS3NO2S3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ3HQ1SQ3OQ1EQ1SO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q11Q1SO1g00iZS3PQ10Q3PQ10Q3PQ10g00j8S3QQ10f5O2f8Q1TQ10O1O4f8Q3PQ10Q3QQ10f7O2f3Q1TQ10O1O4O4f8Q3PQ10Q3PQ10Q3QQ10f6O2f2Q1TQ10O1O4f1Q3PQ10Q3QQ10f8O2f4Q1TQ10O1O4O4O4Q1UQ10O1g00jVS3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10g00k:S3SQ10Q1:Q1eQ1;O1O1O2S3Tg00k]S3UQ1]O4Q1`O7S3Vg00lDS3WQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3SQ10Q1fO2S3XQ3UQ3SQ10Q1eQ1:Q1;O1O1S3YO2S3ZO4Q1`O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3VQ3WQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3SQ10Q1eQ3YO1O2S3[Q3UQ1]O4Q1`O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3TQ1^Q1]O4Q1`O7S3\Q3WQ1YO1g00lfS3]Q1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3TQ1^Q3XO4Q1`O7g00mJS3^Q1WQ10O1Q1XQ1YQ1YQ1Zf:O6O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q1]Q1^Q3TO4Q1`O7S3_Q3WQ1YO1Q3]Q1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q1]g00mnS3`Q3XO4Q1`O7Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3XQ1^Q3TO4Q1`O7O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1Zg00nUS3aQ1WQ10O1Q1XQ1YQ1YQ1ZQ3VO6S3bQ3WQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3ZQ3Ug00o9S3cQ10g00o\S3dQ10Q3TQ3[O3Q3XO3O4Q1`O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3VQ3WQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3SQ10Q1eQ1<O1O2S3eQ3UQ3SQ10Q1=O2S3fO4Q1`O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3\Q3WQ1YO1Q3]Q1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3TQ1^Q3eO4Q1`O7Q3^Q1WQ10O1Q1XQ1YQ1YQ1Zf;O6O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3_Q3WQ1YO1Q3]Q1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q1]Q3`Q3eO4Q1`O7Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3eQ1^Q3TO4Q1`O7O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3bQ3WQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3fQ3UQ3cQ10Q3dQ10Q3TQ3SQ10Q1:Q3YO1O2O3Q3eO3O4Q1`O7O8Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3SQ10Q1eQ1;O1O2S3gQ3UQ1\Q10Q19Q1;O1O2S3hO4Q1`O7S3iQ3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3aQ1WQ10O1Q1XQ1YQ1YQ1ZQ3iO6Q3WQ1YO1Q3^Q1WQ10O1Q1XQ1YQ1YQ1Zf<O6O8O8O8O8O8O8O8O8O8O8O8Q1aQ1cpB2122pB2123pB2124i2?4__x1pB012?i2@4__x2pB012@i2A4__x3pB012Ai2B4__x4pB012Bi2C4__x5pB012Ci2D4__x6pB012Di2E4__x7pB012Ei2F4__x8pB012Fi2G4__p1pB012Gi2H4__p2pB012Hi2I4__p3pB012Ip-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q1AQ10f2Q16O3Q1AQ10f4f2O3pB1000Q1AQ10f3Q16O3Q1AQ10f9Q16O3pB1000Q18f4Q16O2Q13Q18f5f6O2f;O2pB1000Q18Q16f5O2Q13Q15Q16f7O2S3jQ18f7f6O2O2pB1000Q1AQ10f6Q16O3g010?S3kpB1000Q1AQ10f6Q1wQ2ef7f<O2f8O2O3pB1000Q1AQ10f7Q16O3Q1AQ10f;f:O3pB1000Q18f8Q16O2Q13Q18f9f<O2f@O2pB1000Q18Q16f9O2Q13Q15Q16f=O2Q18f=f:O2O2pB1000Q1AQ10f:Q16O3Q3kpB1000Q1AQ10f=Q1wQ2ef;f?O2f>O2O3pB1000Q1AQ10f9Q19Q1;O1O3Q1AQ10f:Q19Q1;O1O3Q3kpB1000fEpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112?pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112GpB112HpB112If0Q1AQ10Q1tQ1BQ10Q1uQ1vQ1wQ1dfSQ1jO2S3lQ1yQ10Q1zfRQ16O4O2S3mO2Q1|Q3mQ1vO2Q3mn0100000020000S3nQ1~Q1BQ10Q1uQ1vQ1wQ1dQ20fSQ21O2Q1jO2S3oQ3nO2S3pO2Q1|Q3pQ1vO2Q3pn0100000020101Q21O2O2Q1tf<Q1~f5Q21O2O2O3Q15f<Q16O2Q15f5Q16O2f6f=f<Q28Q29Q2:Q3lQ3oO2fRO2S3qO1S3rf5Q1vQ2>Q3qO1S3sQ1GQ1HQ10fRO2O1S3tf7f8f9f:f;f>f@fAfBfFfLOFpB2125i2J3H10pB012Ji2K2H9pB012Kf1f0O2n2011000010121000000i2L2r0pB212Li2M2q0pB212Mi2N2H8pB212Ni2O2H7pB212Oi2P2H6pB212Pi2Q2H5pB212Qi2R2H4pB212Ri2S1rpB212Si2T1qpB212Ti2U2H3pB212Ui2V2H2pB212Vi2W2H1pB212Wi2X2H0pB212Xi2Y1HpB212Yi2Z6__sat2pB212Zi2[6__sat3pB212[pB2126pB212<pB212YpB012<Q1AQ1BQ2PQ12O3Q24Q1sQ21O2Q1BQ1pQ1AQ1BQ27f0O3Q1BQ1AQ1BQ24Q2JQ21O2f0O3Q1AQ10Q1BQ10f1Q1tQ1BQ10Q1uQ1vQ2\O2Q1|Q2\Q1vO2Q2\n0100000020101Q1~Q1MQ2>Q2[O1Q1vO2Q21O2S3uO2Q2@Q2AQ11Q10O1Q10Q2BQ2CQ2DQ2EQ1GQ1HQ10f>O2O1S3vQ2FO2O1O1Q2Zf>O3Q1tQ28Q1BQ2AQ2Hf1Q2@Q2AQ11Q10O1Q2AQ2IQ2CQ2DQ2EQ1GQ1HQ10f@O2O1S3wQ21O2O1O1f1f0O3Q2Ln2001127000120128129n0100000020000S3xO1Q1~Q2>Q3xO1Q21O2O2n200112700012112:12;n0100000020101Q1tQ1MQ2\Q1vO2Q3uO2O3i2\2E3pB112\f1Q1AQ1BQ24Q2TQ21O2S3yQ1CO3Q10Q10Q13Q1AQ1BQ24f1f0O2S3zQ1CO3Q18f2f1O2pB1000S3{Q18f1f0O2Q1AQ1BQ24f2f1O2S3|Q1CO3S3}pB1000Q3}Q18f3f2O2pB1000g010\f1f0O2f1n2001000000120000000pB012=pB012>Q10Q10Q3{pB112=pB112>f0Q3vQ21f1O3S3~Q18Q3vQ21O2g011<f?Q2Xf;Q1QQ1HQ10f?O2S40O1Q15Q16Q1GQ40O1S41O2Q13Q15Q16Q2]O2Q18Q2]Q1NO2Q15Q16Q2gO2f9Q15Q16Q2nO2Q18Q2sQ1NO2Q10Q1EQ1SO1Q11Q1SO1Q3QQ10f1O2S42Q1UQ10O1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q1]Q3`Q3SQ10Q1;O2S43O4Q1`O7S44Q3WQ1YO1Q44O8Q1aQ1cpB2122pB2123pB2124pB012?Q10Q1OQ17pB1000pB112?f0Q2yf2O2pB2125pB012XpB012Yf1f0O2n2011000000121000000pB2126Q15Q16Q28Q2XO1S45O2eO4Q13Q15Q45Q2bO2Q15Q2bQ1wQ45Q2eQ19Q1hO1S46Q41O2O2O2O2Q13Q15Q28Q2^O1S47Q2_O2Q15Q2_Q1wQ47Q2eQ46Q3wO2O2O2Q1AQ10Q1tQ1BQ10Q1uQ1vQ2jO2Q1|Q2jQ1vO2Q2jn0100000020101Q1~Q1MQ2>Q2iO1Q1vO2Q21O2S48O2Q1tQ2kQ48O2O3f0Q15Q28Q2oO1Q2pO2Q15Q2uQ1wQ28Q2tO1Q2eQ46Q1GQ1HQ10fCO2O1O2O2O2Q1QQ1HQ10fDO2S49O1Q15Q16Q1GQ49O1S4:O2Q13Q15Q16Q2yO2Q18Q2yQ1NO2Q15Q1GQ1HQ10fFO2S4;O1S4<Q19Q1gO1S4=O2f>Q15Q16Q2}O2S4>Q18Q33Q1NO2Q10Q1EQ1SO1Q11Q1SO1Q42Q1UQ10O1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q43Q1^Q1\Q10Q21O2S4?O4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1Zg012VS4@Q1WQ10O1Q1XQ1YQ1YQ1VQ1WQ10O1Q1XQ1YQ1Yg013:S4AQ1[Q10Q43Q3UQ3hO4S4BQ1`O7g013ZQ1WQ10O1Q1XQ1YQ1YQ4AO5S4CO6S4DQ3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3aQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ4BQ1`O7O6S4EQ3WQ1YO1Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q43Q3`Q1\Q10Q4=O2S4FO4Q1`O7O8O8O8Q1aQ1cpB2122pB2123pB2124pB012?Q10Q18f0Q21O2Q1AQ1BQ1lf1Q19Q1;O1O2Q12O3Q1AQ10f2Q19Q1;O1O3Q3kpB1000Q15f3Q4=O2pB1000pB1000pB1000pB112?f0Q1GQ1HQ10fJO2O1f;f@fDO4pB2125pB012XpB012Yf1f0O2n2011000000121000000pB2126Q15Q4:Q4=O2Q1bQ10Q1~Q1MQ2>Q2zO1Q1vO2Q21O2S4GO2Q1AQ10Q4GQ4GO3g014>Q28Q2|O1S4HQ1QQ4;O1Q15Q16Q4<O2Q13Q4>Q18Q2}Q1NO2Q13Q15Q16Q28Q34O1S4IO2Q18Q4IQ2eQ19Q1:Q1;O1O1S4JQ19Q1eQ1:Q1:Q1:Q1iO1O1O1O1O1S4KO2S4LO2O2f@Q15Q16Q37O2Q18Q3<Q1NO2Q10Q10Q10Q3HQ1SQ3IQ3JQ10Q3KQ10Q2CQ2CQ2CQ2CQ2CQ2CQ1zO1O1S4MO1S4NO1O1S4OO1S4PO2S4QQ3JQ10g015WS4RQ10g016@Q10Q46O2S4SQ3LO3Q3JQ10Q3KQ10Q4NO2Q3MO3S4TO3O3Q3NO2Q3HQ1SQ3IQ3JQ10Q3KQ10Q4OO2Q3JQ10Q3KQ10Q4MO2Q3MO3O3Q3NO2S4UQ3HQ1SQ3IQ3JQ10Q4RQ10Q4SQ3KQ10Q2CQ4PO1O2O3Q3JQ10Q4QQ4TO3O3Q3NO2Q3HQ1SQ4UQ1EQ1SO1O3O3O3O3Q11Q1SO1Q3PQ10Q3QQ10f2O2f1Q3QQ10f3O2O4Q1UQ10O1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3SQ10Q1:Q1;O1O2S4VQ3`Q4FO4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q43Q3`Q3cQ10Q3gQ3dQ10Q1\Q10Q46O2Q4VO3O3O4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3gQ3`Q43O4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ4@Q1WQ10O1Q1XQ1YQ1YQ1VQ1WQ10O1Q1XQ1YQ1YQ4AQ1[Q10Q4VQ3UQ3hO4S4WQ1`O7Q4CO6Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q3gQ1^Q1_O4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q1]Q3`Q3gO4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ3aQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ4WQ1`O7O6Q3WQ1YO1Q3]Q1WQ10O1Q1XQ1YQ1YQ1ZQ44Q1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q43Q1^Q3dQ10Q1\Q10Q4JO2Q1\Q10Q4KO2O3O4Q1`O7O7O8O8O8O8O8O8O8Q1aQ1cpB2122pB2123pB2124pB012?pB012@pB012AQ10Q10Q10Q15f1Q4=O2Q15f1Q1wf3Q2eQ46f2O2O2O2Q15f4f2O2Q1AQ1BQ1lf4Q19Q1;O1O2Q12O3Q18f6Q1NO2Q3jQ1AQ10f7Q19Q1;O1O3Q3kpB1000Q13Q3jQ18f7Q4LO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112?pB112@pB112Af0Q3BQ1GQ1HQ10fLO2O1Q28Q3CO1S4Xf7f8f9fBf1f2fFO:pB2125pB012XpB012Yf1f0O2n2011000010121000000pB2126Q13Q15Q16Q4HO2Q18Q4HQ2eQ4JQ1vO2O2O2eO2Q1AQ10Q1BQ10Q1uQ1vQ4HO2Q1|Q4HQ1vO2Q4Hn0100000020101Q1MQ4HQ1vO2O3Q1AQ10Q1BQ10Q1uQ1vQ28Q30O1S4YO2Q1|Q4YQ1vO2Q4Yn0100000020101Q1MQ4YQ1vO2S4ZO3Q1AQ10Q1~Q36Q21O2S4[Q4[O3g016iS4\Q10g017GS4]Q1BQ10Q1uQ1vQ28Q39O1S4^O2Q1|Q4^Q1vO2Q4^n0100000020101S4_g017fS4`g018HS4aQ2>Q29Q2:g018jS4bfJQ1jO2Q4bg019JS4cfJQ21O2Q1jO2O2fIO2S4dO1Q1vO2Q21O2S4eO2Q4]Q4aQ28Q4dO1Q1vO2S4fQ4eO2S4gQ4gg019lS4hQ10Q10pB1120Q10Q10Q10pB1120f0Q4`Q4aQ2>Q29Q2:Q4bfKQ1jO2Q4bQ4cfKQ21O2Q1jO2O2fJO2O1Q1vO2Q21O2O1i2]1fpB012]Q4]Q4_O1S4iQ4]Q4fO1S4jQ4\Q10Q10pB1120Q4iQ4iQ4jQ4hQ10Q10Q10pB1120i2^1apB112^S4kQ10Q10pB1120Q4kf0Q1BQ10Q1uQ1vQ28Q3=O1S4lO2Q1|Q4lQ1vO2Q4ln0100000020101O1pB012]Q4]Q4]Q1bQ4kQ4]O2O6Q4hQ10Q10Q10pB1120Q4]Q4_Q4ff1O6O6O6Q4hQ10Q10Q4jQ4eQ4eQ1bQ10Q4eO2O6O6pB012XpB012Yf0O1pB212Yf0O1pB212Yi2_6Hlen15pB212_i2`3HlepB012`i2a3HgepB012af1f0O2n2111000010121000000i2b2a0pB212bpB212\pB212YpB012\Q1AQ1BQ3yQ12O3Q10Q10Q13Q1AQ1BQ3zQ12O3Q15f1f2O2pB1000S4mQ15f0f1O2Q1AQ1BQ3|Q12O3S4npB1000Q4nQ15f2f3O2pB1000g01:If1f0O2f1n2001000000120000000i2c1ypB012cpB0127Q10Q10Q4mpB112cpB1127Q3~Q15Q21Q3vO2g01:iQ2CQ2DQ2EQ41Q2FO2O1O1S4oQ2Xf?O3g01<FS4pQ29g01=]S4qQ2AQ11Q10O1Q2BQ4oQ2Xf?O3S4rO3g01>:S4sQ2AQ11Q10O1Q4rO3O2Q2YO2g01>WQ2CQ2DQ2EQ3wQ2FO2O1O1S4tQ2^f@O3g01@6S4uQ1AQ2@Q2AQ11Q10O1O2S4vQ2BQ4tQ2^f@O3g01@PS4wQ2AQ11Q10O1Q2^f@O4O3g01A0S4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q2BQ2CQ2DQ2EQ1GQ1HQ10fAO2O1Q2FO2O1O1Q2hfAO3S4yO3Q2Kf0O1O3i2d2s'pB012dO2O2Q4yQ4vQ1bQ4vf0O2S4zQ1AQ4vQ2BQ2CQ2DQ2EQ1GQ1HQ10fBO2O1Q2FO2O1O1Q2ofBO3f0O3Q2@Q2AQ11Q10O1Q1AQ4vQ2BQ2CQ2DQ2EQ4:Q2FO2O1O1Q2wfDO3f0O3Q4pQ29Q4qQ2AQ11Q10O1f1O3Q4sQ2AQ11Q10O1f1O3O2S4{Q2zO2Q4uQ1AQ4vf2Q4wQ2AQ11Q10O1Q2{fFO4O3Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1f3O3Q2Kf0O1O3pB012dO2O2Q1AQ10Q2@Q2AQ11Q10O1Q10f3Q1tQ28Q1BQ2AQ2Hf1Q2@Q2AQ11Q10O1Q2AQ2IQ2CQ2DQ2EQ1GQ1HQ10fIO2O1Q21O2O1O1f1f0O3Q2Ln2001127000120128129n0100000020000S4|O1Q1~Q2>Q4|O1Q21O2O2n200112700012112:12;Q1tQ4ZQ1~Q32Q21O2O2O3i2e5HdisjpB112ei2f3HsmpB112fi2g2E4pB112gf1Q2AQ11Q10O1Q1AQ4vQ2BQ2CQ2DQ2EQ1GQ1HQ10fGO2O1Q2FO2O1O1Q2~fGO3Q4wQ2AQ11Q10O1f1f0O4S4}O3Q4pQ29Q4qQ2AQ11Q10O1Q4wQ2AQ11Q10O1f2f1O4S4~O3Q4sQ2AQ11Q10O1Q4~O3O2S50Q34O2Q4uQ1AQ4vQ4wQ2AQ11Q10O1f3f2O4Q4wQ2AQ11Q10O1Q38fIO4O3Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q4wQ2AQ11Q10O1f4f3O4O3Q2Kf0O1O3pB012dO2O2Q13Q1AQ10Q1MQ28Q29f4f3O2S51O1Q1vO2Q1MQ4lQ1vO2O3Q1AQ10Q1MQ2>Q51O1Q1vO2Q1MQ3>Q1vO2O3Q1AQ10Q1tQ28Q1BQ2AQ2GQ1HQ10f4O2S52Q1zO2f5Q2@Q2AQ11Q10O1Q2AQ2IQ2CQ2DQ2EQ1GQ1HQ10fKO2O1Q21O2O1O1f5f4O3Q2Ln2001127000120128129n0100000020000S53O1Q1~Q2>Q53O1Q21O2O2Q1tQ1MQ28Q3?O1Q1vO2Q1~Q3AQ21O2O2O3f1Q1AQ10Q1MQ28Q29f6f5O2O1Q1vO2Q1MQ4XQ1vO2O3Q1AQ10Q1MQ2>Q29f7f6O2O1Q1vO2Q1MQ2>Q29Q2:Q3DQ1dQ20fNQ21O2Q1jO2O2fMO2O1Q1vO2O3Q2GQ1mQ1zO2Q1BQ1pQ1AQ1BQ2GQ1qQ1zO2f0O3Q1BQ1AQ1BQ2GQ1rQ1zO2f0O3Q1AQ10Q1tQ28Q1BQ2Af1f<Q2@Q2AQ11Q10O1Q2AQ2IQ2CQ2DQ2EQ3tQ21O2O1O1f<f;O3S54Q2Ln2001127000120128129n0100000020000S55O1Q1~Q2>Q55O1Q21O2O2Q1tQ1MQ3rQ1vO2Q1~Q1MQ3sQ1vO2Q21O2O2O3i2h2E5pB112hf1Q1AQ1BQ2GQ2NQ1zO2S56Q1CO3g01AJS57Q57Q13Q1AQ1BQ2Gf1f0O2Q1CO3Q1AQ57f2f1O3pB1000S58Q1AQ57f1f0O3S59Q1AQ1BQ2Gf2f1O2Q1CO3S5:pB1000Q5:Q1AQ57f3f2O3pB1000g01Aif1f0O2f1n2001000000120000000pB012=pB012>Q57Q57Q58pB112=pB112>f0Q25Q1zf1O3Q1AQ57Q25Q1zO3Q4uQ1AQ4vQ4wQ2AQ11Q10O1f=f<O4Q4wQ2AQ11Q10O1Q2:Q1dfTQ1jO2Q1dQ20fTQ21O2Q1jO2O2fSO4O3Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q4wQ2AQ11Q10O1f>f=O4S5;O3Q2Kf0O1O3pB012dO2g01BLS5<f>O1f9Q1AQ4vQ5;Q4wQ2AQ11Q10O1Q2:Q1dfUQ1jO2Q1dQ20fUQ21O2Q1jO2O2S5=fTO4O3Q4hQ4vQ11Q10O1Q4vQ2@Q2AQ11Q10O1Q11Q10O1f0f0i2i1pi2j1ln200112i00012012^12ji2k1epB012kQ4wQ2AQ11Q10O1f?f>O4S5>Q4wQ2AQ11Q10O1Q2:Q1dfVQ1jO2Q1dQ20fVQ21O2Q1jO2O2S5?fUO4f0O6Q1AQ11Q10O1f>fUO3Q4hQ4vQ2AQ4vQ2@Q2AQ11Q10O1Q2Af0f1n200112i00012012^12jpB012kQ4wQ2AQ11Q10O1f@f?O4S5@Q4wQ2AQ11Q10O1Q2:Q1dfWQ1jO2Q1dQ20fWQ21O2Q1jO2O2S5AfVO4f1O6Q1AQ2Af@Q5AO3Q1AQ2AfAQ2:Q1dfXQ1jO2Q1dQ20fXQ21O2Q1jO2O2S5BO3Q1AQ11Q10O1fAfXO3Q1LQ11Q10O1fYQ11Q10O1Q1AQ4vQ2BQ2CQ2DQ2EQ1GQ1HQ10fZO2O1Q2FO2O1O1Q2:Q1df[Q1jO2Q1dQ20f[Q21O2Q1jO2O2S5CfZO3S5DQ4wQ2AQ11Q10O1fDf0O4O3Q1AQ10Q1MQ28Q29fEf1O2O1Q1vO2Q1MQ28Q29Q2:Q1df\Q1jO2Q1dQ20f\Q21O2Q1jO2O2S5Ef[O2S5FO1Q1vO2S5GO3Q1AQ10Q1MQ2>Q29fFf2O2O1Q1vO2Q1MQ2>Q29Q2:Q1df]Q1jO2Q1dQ20f]Q21O2Q1jO2O2f\O2O1Q1vO2S5HO3Q1AQ57Q1HQ10f3O2Q1zO3Q5<fHO1pB112hi2l3HsspB112li2m3HsapB112mpB112gpB012;Q1AQ4vQ2BQ2CQ2DQ2EQ1GQ1HQ10fYO2O1Q2FO2O1O1Q2:Q1dfZQ1jO2Q1dQ20fZQ21O2Q1jO2O2S5IfYO3S5JQ4wQ2AQ11Q10O1fCfYO4O3Q1AQ10Q1MQ28Q29fDfZO2O1Q1vO2Q1MQ28Q29Q5CfZO2S5KO1Q1vO2S5LO3Q1AQ10Q1MQ2>Q29fEf[O2O1Q1vO2Q1MQ2>Q5FO1Q1vO2S5MO3Q1AQ57Q1HQ10f\O2Q1zO3g01C`Q1AQ57Q1HQ10f]O2S5NQ1zO3Q1AQ10Q1GQ5NO1S5OQ16O3S5Pg01DGQ57Q10Q1AQ57O1Q1GQ1AQ10O1Q57Q57g01DlQ1AQ10Q1Gf1O1Q1Gf0O1O3Q59g01EIf1f0O2O3pB012cpB0127Q5NQ5OQ1bQ10Q5OO2Q1zQ16Q1bQ10Q16O2O<f0O4Q5PQ1QQ1HQ10f^O2S5QO1Q15Q16Q1GQ5QO1O2Q2UQ2>Q29fIf_O2O1S5RQ1vO2Q15Q16Q5RO2Q2WQ15Q16Q1MQ2>Q29fKfaO2S5SO1Q1vO2O2pB1000pB1000Q2UQ2>Q29Q2:Q1dfaQ1jO2Q1dQ20faQ21O2Q1jO2O2f`O2O1S5TQ1vO2Q15Q16Q5TO2Q2WQ15Q16Q1MQ2>Q29Q2:Q1dfcQ1jO2Q1dQ20fcQ21O2Q1jO2O2fbO2S5UO1Q1vO2O2pB1000pB1000Q2UQ28Q5SO1S5VQ1vO2Q15Q16Q5VO2Q2WQ15Q16Q1MQ28Q29fMfcO2O1Q1vO2O2pB1000pB1000Q2UQ28Q5UO1S5WQ1vO2Q15Q16Q5WO2Q2WQ15Q16Q1MQ28Q29Q2:Q1dfeQ1jO2Q1dQ20feQ21O2Q1jO2O2fdO2O1Q1vO2O2pB1000pB1000g01ElQ1GQ1HQ10fcO2O1Q2Ff4O3Q15Q16Q2FO2Q15Q16Q2EQ1GQ1HQ10fdO2O1S5XQ2FO2O2pB1000Q2aQ5XQ2FO2Q1FQ1AQ10Q2FQ16O3S5YO1Q1AQ10Q1GQ1HQ10feO2O1S5ZQ1wQ2eQ2FQ2EQ5ZQ2FO2O2Q1MQ5ZQ2FO2O2O3pB1000Q1PQ5ZQ2FO2Q18Q16Q2FO2Q13Q15Q16Q1MQ1GQ1HQ10ffO2O1S5[Q2FO2S5\O2Q18Q5\Q2FO2O2pB1000Q2lQ5[Q2FO2Q18Q2FQ16O2Q13Q18Q2FQ1MQ1GQ1HQ10fgO2O1S5]Q2FO2S5^O2Q15Q5^Q16O2O2pB1000Q2rQ5]Q2FO2Q5YQ1AQ10Q2EQ1GQ1HQ10fhO2O1S5_Q2FO2Q16O3pB1000Q2vQ5_Q2FO2Q5YQ1AQ10Q1MQ1GQ1HQ10fiO2O1S5`Q2FO2Q5`O3pB1000Q2EQ5`Q2FO2Q10Q1MQ1GQ1HQ10fjO2O1Q2FO2Q10Q2aQ28Q29Q2:Q1dflQ1jO2Q1dQ20flQ21O2Q1jO2O2fkO2O1Q1vO2Q2dQ1AQ10Q28Q29Q2:Q1dfmQ1jO2Q1dQ20fmQ21O2Q1jO2O2flO2O1S5aQ1wQ2eQ1vQ2EQ5aQ1vO2O2Q1MQ5aQ1vO2O2O3pB1000Q1PQ5aQ1vO2Q2fQ13Q15Q16Q1MQ28Q29Q2:Q1dfnQ1jO2Q1dQ20fnQ21O2Q1jO2O2fmO2O1S5bQ1vO2S5cO2Q18Q5cQ1vO2O2pB1000Q2lQ5bQ1vO2Q2mQ13Q18Q1vQ1MQ28Q29Q2:Q1dfoQ1jO2Q1dQ20foQ21O2Q1jO2O2fnO2O1S5dQ1vO2S5eO2Q15Q5eQ16O2O2pB1000Q2rQ5dQ1vO2Q2cQ1AQ10Q2EQ28Q29Q2:Q1dfpQ1jO2Q1dQ20fpQ21O2Q1jO2O2foO2O1S5fQ1vO2Q16O3pB1000Q2vQ5fQ1vO2Q2cQ1AQ10Q1MQ28Q29Q2:Q1dfqQ1jO2Q1dQ20fqQ21O2Q1jO2O2fpO2O1S5gQ1vO2Q5gO3pB1000Q2EQ5gQ1vO2Q10Q1MQ28Q29Q2:Q1dfrQ1jO2Q1dQ20frQ21O2Q1jO2O2fqO2O1Q1vO2Q10Q2aQ28Q29f\frO2O1Q1vO2Q2dQ1AQ10Q28Q29f]fsO2O1S5hQ1wQ2eQ1vQ2EQ5hQ1vO2O2Q1MQ5hQ1vO2O2O3pB1000Q1PQ5hQ1vO2Q2fQ13Q15Q16Q1MQ28Q29f^ftO2O1S5iQ1vO2S5jO2Q18Q5jQ1vO2O2pB1000Q2lQ5iQ1vO2Q2mQ13Q18Q1vQ1MQ28Q29f_fuO2O1S5kQ1vO2S5lO2Q15Q5lQ16O2O2pB1000Q2rQ5kQ1vO2Q2cQ1AQ10Q2EQ28Q29f`fvO2O1S5mQ1vO2Q16O3pB1000Q2vQ5mQ1vO2Q2cQ1AQ10Q1MQ28Q29fafwO2O1S5nQ1vO2Q5nO3pB1000Q2EQ5nQ1vO2Q10Q1MQ28Q29fbfxO2O1Q1vO2Q10Q2aQ2>Q29Q2:Q1dfzQ1jO2Q1dQ20fzQ21O2Q1jO2O2fyO2O1Q1vO2Q2dQ1AQ10Q2>Q29Q2:Q1df{Q1jO2Q1dQ20f{Q21O2Q1jO2O2fzO2O1S5oQ1wQ2eQ1vQ2EQ5oQ1vO2O2Q1MQ5oQ1vO2O2O3pB1000Q1PQ5oQ1vO2Q2fQ13Q15Q16Q1MQ2>Q29Q2:Q1df|Q1jO2Q1dQ20f|Q21O2Q1jO2O2f{O2O1S5pQ1vO2S5qO2Q18Q5qQ1vO2O2pB1000Q2lQ5pQ1vO2Q2mQ13Q18Q1vQ1MQ2>Q29Q2:Q1df}Q1jO2Q1dQ20f}Q21O2Q1jO2O2f|O2O1S5rQ1vO2S5sO2Q15Q5sQ16O2O2pB1000Q2rQ5rQ1vO2Q2cQ1AQ10Q2EQ2>Q29Q2:Q1df~Q1jO2Q1dQ20f~Q21O2Q1jO2O2f}O2O1S5tQ1vO2Q16O3pB1000Q2vQ5tQ1vO2Q2cQ1AQ10Q1MQ2>Q29Q2:Q1dp+01@Q1jO2Q1dQ20p+01@Q21O2Q1jO2O2f~O2O1S5uQ1vO2Q5uO3pB1000Q2EQ5uQ1vO2Q10Q1MQ2>Q29Q2:Q1dp+01AQ1jO2Q1dQ20p+01AQ21O2Q1jO2O2p+01@O2O1Q1vO2Q10Q2aQ2>Q29fjp+01AO2O1Q1vO2Q2dQ1AQ10Q2>Q29fkp+01BO2O1S5vQ1wQ2eQ1vQ2EQ5vQ1vO2O2Q1MQ5vQ1vO2O2O3pB1000Q1PQ5vQ1vO2Q2fQ13Q15Q16Q1MQ2>Q29flp+01CO2O1S5wQ1vO2S5xO2Q18Q5xQ1vO2O2pB1000Q2lQ5wQ1vO2Q2mQ13Q18Q1vQ1MQ2>Q29fmp+01DO2O1S5yQ1vO2S5zO2Q15Q5zQ16O2O2pB1000Q2rQ5yQ1vO2Q2cQ1AQ10Q2EQ2>Q29fnp+01EO2O1S5{Q1vO2Q16O3pB1000Q2vQ5{Q1vO2Q2cQ1AQ10Q1MQ2>Q29fop+01FO2O1S5|Q1vO2Q5|O3pB1000Q2EQ5|Q1vO2Q10Q1MQ2>Q29fpp+01GO2O1Q1vO2Q10Q13Q15Q16Q1dp+01IQ1jO2S5}O2Q18Q5}Q1NO2Q5<frO1p+01AQ15Q16Q1dp+01KQ1jO2O2Q18Q1dp+01LQ1jO2Q1NO2p-0Q10Q1EQ1SO1Q11Q1SO1Q42Q1UQ10O1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q43Q3UQ1]O4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ1VQ1WQ10O1Q1XQ1YQ1YQ1ZQ1[Q10Q4?Q3`Q43O4Q1`O7Q3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ4DQ3WQ1YO1Q3RQ1WQ10O1Q1XQ1YQ1YQ1ZQ4EQ3WQ1YO1Q3^Q1WQ10O1Q1XQ1YQ1YQ1Zf3O6O8O8O8O8Q1aQ1cpB2122pB2123pB2124pB012?pB012Gp-0Q10Q1AQ10f0Q16O3Q15Q21f1O2Q1AQ1BQ1lf2Q19Q1;O1O2Q12O3Q1AQ10f3Q19Q1;O1O3Q3kpB1000f5pB1000pB1000pB1000pB1000pB112?pB112Gf0Q5<fvO1Q1GQ1HQ10p+01MO2O1f^f}p+01Cp+01GO6pB2125i2n3H25pB012ni2o3H24pB012of1f0O2n2011000000121000000i2p2r3pB212pi2q2q3pB212qi2r3H23pB212ri2s3H22pB212si2t3H21pB212ti2u3H20pB212ui2v3H19pB212vi2w2r2pB212wi2x2q2pB212xi2y3H18pB212yi2z3H17pB212zi2{3H16pB212{i2|3H15pB212|i2}3H14pB212}i2~2r1pB212~i302q1pB2130i313H13pB2131i323H12pB2132i333H11pB2133pB212JpB212KpB212LpB212MpB212NpB212OpB212PpB212QpB212RpB212SpB212TpB212UpB212VpB212WpB212XpB212Yi346__sat6pB2134i356__sat7pB2135i366__sat8pB2136i376__sat9pB2137i387__sat10pB2138pB2126i392E0pB2139pB012hpB012lpB012mpB012gfBf0fAf<f;f6O:i3:3Hl1pB013:i3;2_HpB013;f0O1pB212Xf0O1pB212XpB012Yf0O1Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q5>O3Q2Kf0O1O3pB012dO2Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q5@O3Q2Kf0O1O3pB012dQ5<f@O1f0Q2AQ1AQ2AQ4qQ2AQ11Q10O1Q4wQ2AQ11Q10O1fBfAO4O3Q2Kf0O1O3Q1LQ2AQ2Kf1O1Q2AQ1AQ4vQ5DQ4wQ2AQ11Q10O1f0fCO4O3Q1AQ10Q1MQ28Q29f1fDO2O1Q1vO2Q5GO3Q1AQ10Q1MQ2>Q29f2fEO2O1Q1vO2Q5HO3Q5<f3O1pB112lpB112mpB112gpB012:Q1AQ4vQ5JQ4wQ2AQ11Q10O1Q2Kf1O1fBO4O3Q1AQ10Q1MQ28Q29Q2Kf2O1fCO2O1Q1vO2Q5LO3Q1AQ10Q1MQ2>Q29Q2Kf3O1fDO2O1Q1vO2Q5MO3g01F]f4O1pB012lpB012mpB012gfCf0fAf<f;O9pB012YpB012df1f0O2n2001000000121127000pB012Xf0O1n210100000021100011000Q5<f=O1Q11Q10Q1AQ4vQ2BQ2CQ2DQ2EQ1GQ1HQ10fUO2O1S5~Q2FO2O1O1Q5?fUO3Q4wQ2AQ11Q10O1f?f0O4O3Q1AQ10Q1MQ28Q29f@f1O2O1Q1vO2Q1MQ28Q29Q5AfVO2S60O1Q1vO2O3Q1AQ10Q1MQ2>Q29fAf2O2O1Q1vO2Q1MQ2>Q29Q5BfWO2S61O1Q1vO2S62O3Q4uQ1AQ4vQ4wQ2AQ11Q10O1fBf3O4Q4wQ2AQ11Q10O1Q2:Q1dfYQ1jO2Q1dQ20fYQ21O2Q1jO2O2S63fXO4O3Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q4wQ2AQ11Q10O1fCf4O4O3Q2Kf0O1O3pB012dO2O2Q1AQ57Q52Q1zO3Q1AQ10Q1tQ28fDO1Q1~Q2>fDO1Q21O2O2Q1tQ5LQ1~Q1MQ2>Q5KO1Q1vO2S64Q21O2O2O3S65pB112hpB112epB112lpB112mpB112gf=Q1AQ4vQ2BQ2CQ2DQ2EQ1GQ1HQ10fTO2O1Q2FO2O1O1Q5=fTO3Q4wQ2AQ11Q10O1f>Q1EQ10O1O4O3Q1AQ10Q1MQ28Q29f?Q1EQ10O1O2O1Q1vO2Q1MQ28Q29Q5?fUO2O1Q1vO2O3Q1AQ10Q1MQ2>Q29f@Q1EQ10O1O2O1Q1vO2Q1MQ2>Q60O1Q1vO2O3Q4uQ1AQ4vQ4wQ2AQ11Q10O1fAQ1EQ10O1O4Q4wQ2AQ11Q10O1Q5BfWO4O3Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q4wQ2AQ11Q10O1fBQ1EQ10O1O4O3Q2Kf0O1O3pB012dO2O2Q1AQ57Q1HQ10Q1EQ10O1O2Q1zO3Q13Q13Q15Q16Q28fCO1O2Q18Q28fCO1Q1vO2O2Q13Q15Q16Q2>fCO1O2Q18Q2>fCO1Q1vO2O2Q65f5Q13Q15Q16Q28fEO1O2Q18Q28fEO1Q1vO2O2Q13Q15Q16Q2>fFO1O2Q18Q2>fFO1Q1vO2O2g01H4S66Q10Q1MQ28Q29fGQ1EQ10O1O2S67O1Q1vO2S68Q10Q1AQ10Q1tQ28fHO1Q1~Q2>fHO1Q21O2O2S69Q1tf0Q1~Q1MQ2>Q29Q2:Q1df_Q1jO2Q1dQ20f_Q21O2Q1jO2O2f^O2S6:O1Q1vO2Q21O2S6;O2O3pB0121Q66Q10Q1MQ2>Q67O1Q1vO2S6<Q10Q1AQ10Q69Q1tQ1MQ28Q29fHQ1EQ10O1O2O1Q1vO2Q1~f0Q21O2S6=O2O3pB0121Q1LQ10Q28fGO1Q10Q1AQ10Q69Q1tf0Q1~Q1MQ2>fHO1Q1vO2Q21O2O2O3pB0121Q1LQ10Q2>fGO1Q10Q1AQ10Q69Q1tQ28fHO1Q6=O2O3pB0121Q1bQ10Q1tQ28fGO1Q1~Q2>fGO1Q21O2O2S6>O2Q1MQ2>fGO1Q1vO2g01HPS6?Q2>fGO1Q1vf0O3O6Q1MQ28fGO1Q1vO2Q6?Q28fGO1Q1vf1O3O6Q1AQ10Q6>Q1tQ68Q1~Q6<Q21O2O2O3eQ1MQ2>Q29Q2:Q1df^Q1jO2Q1dQ20f^Q21O2Q1jO2O2f]O2S6@O1Q1vO2f6O6Q1MQ28Q6@O1Q1vO2f7O6i3<3HwspB013<i3=3HwapB013=f1f0O2n2001000010121000000pB012hpB012epB012lpB012mpB012gQ10Q11Q10O1Q1AQ4vQ2BQ2CQ2DQ2EQ1GQ1HQ10fXO2O1S6AQ2FO2O1O1Q63fXO3Q4wQ2AQ11Q10O1fBQ3HQ10f1f0O3O4O3Q1AQ10Q1MQ28Q29fCQ3HQ10f2f1O3O2O1Q1vO2Q1MQ28Q29Q5IfYO2O1Q1vO2O3Q1AQ10Q1MQ2>Q29fDQ3HQ10f3f2O3O2O1Q1vO2Q64O3Q4uQ1AQ4vQ4wQ2AQ11Q10O1fEQ3HQ10f4f3O3O4Q4wQ2AQ11Q10O1Q5Ef[O4O3Q4xQ2AQ2AQ1AQ2AQ4qQ2AQ11Q10O1Q4wQ2AQ11Q10O1fFQ3HQ10f5f4O3S6BO4O3Q2Kf0O1O3pB012dO2O2Q1AQ57Q1HQ10Q6BO2Q1zO3Q66Q57Q2CQ1KO1Q57Q57p-0f0Q3kg01I3n0112>00020010000pB012kg01IOQ1zf0O6Q3kg01IkQ1AQ10Q69Q1tQ1MQ28Q6:O1Q1vO2Q6;O2O3f0O2pB212YpB012hpB012epB012lpB012mpB012gi3>2zspB013>pB0121f1f0O2n10112j0102012112112jf<f7f6f:f1O5i3?3HwfpB213?pB212hpB212YpB012hQ1AQ1BQ56Q12O3g01JJQ2CQ2DQ2EQ1GQ1HQ10fQO2O1Q21O2O1O1S6Cf;f:O3Q1AQ2AQ29Q4qQ2AQ11Q10O1Q2IQ6Cf;f:O3S6DO3Q4sQ2AQ11Q10O1Q6DO3O2Q29f;f:O2O3Q54Q4vQ4zQ1AQ4vQ2IQ2CQ2DQ2EQ1GQ1HQ10fSO2O1Q21O2O1O1f=f<O3f0O3Q2@Q2AQ11Q10O1Q1AQ4vQ2IQ2CQ2DQ2EQ5~Q21O2O1O1f?f>O3f0O3Q1AQ2AQ4{Q29f@f?O2O3Q1AQ10Q1tQ28Q2@Q2AQ11Q10O1Q2Af2Q2Ln2001127000120128129S6EO1Q1~Q2>Q6EO1Q21O2O2Q1tQ1MQ28Q61O1Q1vO2Q1~Q62Q21O2O2O3i3@3HbkpB113@i3A2E6pB113Af1Q2AQ11Q10O1Q1AQ4vQ2IQ2CQ2DQ2EQ6AQ21O2O1O1fBfAO3Q4}O3Q1AQ2AQ50Q29fCfBO2O3Q66Q10Q1MQ28Q29fDfCO2S6FO1Q1vO2Q10Q1AQ10Q1tQ28Q2KQ51O1S6GO1Q1~Q2>Q6GO1Q21O2O2S6HQ1tf0Q1~Q5MQ21O2O2O3pB0121Q66Q10Q1MQ2>Q6FO1Q1vO2Q10Q1AQ10Q6HQ1tQ1MQ28Q29fEfDO2O1Q1vO2Q6=O2O3pB0121Q66Q2AQ29f3f2O2S6IQ2AQ1AQ10Q6HQ1tQ1MQ28f0O1Q1vO2Q1~Q1MQ2>f0O1Q1vO2Q21O2O2O3pB012^Q1bQ10Q1tQ1MQ28Q6IO1Q1vO2Q1~Q1MQ2>Q6IO1Q1vO2Q21O2O2S6JO2Q1AQ10Q1tQ28Q2KQ6IO1S6KO1Q1~Q2>Q6KO1Q21O2O2Q6JO3eQ6Ff0O6Q64f<O6Q5Lf=O6pB013@pB013ApB0129pB0128f1f0O2n200112i01012112^12jf0f2O2pB213ApB212ipB213@pB012hn0112001020101f0O1pB212hpB2120pB012lpB012mf1f0O2n2111000010121000000pB012epB012fpB012gpB012;pB012:f1f0O2n200112i01012112^12jf0f3f2O3pB212gpB212ipB212epB212fpB212\pB212YpB012\n0112001020101f0O1pB212\pB2120pB012<n0112001020101f0O1pB212<pB2120Q1AQ10Q1BQ10Q1oQ1tQ1BQ10Q1uQ1vQ1wQ1df8Q1jO2S6LQ1yQ10Q1zf7Q16O4O2S6MO2Q1|Q6MQ1vO2Q6Mn0100000020000S6NQ1~Q1BQ10Q1uQ1vQ1wQ1dQ20f8Q21O2Q1jO2S6OQ6NO2S6PO2Q1|Q6PQ1vO2Q6Pn0100000020101Q21O2O2Q1BQ10Q24Q1nQ21O2Q1tQ1BQ10Q1uQ1vQ28Q29Q2:Q6LQ6OO2S6Qf7O2S6RO1S6SO2Q1|Q6SQ1vO2Q6Sn0100000020101Q1~Q1MQ2>Q6RO1Q1vO2Q21O2S6TO2Q2@Q2AQ11Q10O1Q10Q2BQ2CQ2DQ2EQ1nQ2FO2O1O1Q6Qf7O3Q1tQ28Q1BQ2AQ2Hf1Q2@Q2AQ11Q10O1Q2AQ2IQ2CQ2DQ2EQ2OQ21O2O1O1f1f0O3Q2Ln2001127000120128129n0100000020000S6UO1Q1~Q2>Q6UO1Q21O2O2n200112700012112:12;n0100000020101n0100000020101Q1tQ1MQ6SQ1vO2Q6TO2O3eQ1AQ10Q1If8Q12f7O3Q1Jf8f7O2O3ei3B5HmaskpB213Bi3C4HlenpB013CpB013;i3D2HbpB013Df1f0O2n2001000000121000000pB012Yi3E2bspB013EpB012^o").
Qed.

(** The [len = 1] path, where the guard on the init is real: the single
    conditional subtraction is [mod] only below [2 * BASE], and a canonical init
    caps the sum2 operand at 131040 — one short of the escape window. *)
Lemma adler32_z_closed_form_len1 : forall a b,
  AdWf a -> 0 <= b < 256 -> adler32_z a false [b] = ad_closed a [b].
Proof.
  intros a b [Hlo Hhi] Hb.
  unfold ad_closed, ad_state0. rewrite ad_run_singleton. cbn [a_adler a_sum2].
  rewrite adler32_z_len1_csub.
  assert (Hi : csub (Z.land a 65535 + b) = (Z.land a 65535 + b) mod ADLER_BASE)
    by (apply csub_is_mod; unfold ADLER_BASE in *; lia).
  assert (Hmod : 0 <= (Z.land a 65535 + b) mod ADLER_BASE < ADLER_BASE)
    by (apply Z.mod_pos_bound; unfold ADLER_BASE; lia).
  rewrite Hi. f_equal. f_equal.
  rewrite csub_is_mod by (unfold ADLER_BASE in *; lia).
  apply Zplus_mod_idemp_r.
Qed.

Theorem adler32_z_closed_form : forall a bs,
  AdWf a -> ad_wf false bs -> adler32_z a false bs = ad_closed a bs.
Proof.
  intros a bs Ha Hwf.
  destruct (Z.eq_dec (Z.of_nat (length bs)) 1) as [E|E].
  - destruct Hwf as [Hb Hnull].
    assert (Hl : length bs = 1%nat) by lia.
    destruct bs as [|x [|y r]]; try (cbn in Hl; discriminate).
    apply adler32_z_closed_form_len1; [exact Ha|apply Hb; left; reflexivity].
  - apply adler32_z_closed_form_nn; assumption.
Qed.

Print Assumptions ad_run_cons.
Print Assumptions ad_run_app.
Print Assumptions ad_don_preserves.
Print Assumptions ad_inner_preserves.
Print Assumptions ad_blk16_preserves.
Print Assumptions adsamemod_refl.
Print Assumptions adsamemod_trans.
Print Assumptions ad_run_ad_mod_samemod.
Print Assumptions ad_nmax_samemod.
Print Assumptions ad_closed_is_adwf.
Print Assumptions ad_run_singleton.
Print Assumptions adler32_z_closed_form_nn.
Print Assumptions adler32_z_closed_form_len1.
Print Assumptions adler32_z_closed_form.
(* ######################################################################### *)
(* 11.  THE CHUNK-COMPOSITION LAW                                             *)
(* ######################################################################### *)

(** THE HYPOTHESES ALL LIVE IN THE BRIDGE, NOT IN THE ALGEBRA.  Composition of the
    CLOSED form is unconditional — no [AdWf], no byte range, no length — because
    it is [ad_run_app] and [ad_run_cong] and nothing else.  Every hypothesis in
    the theorem below is there to relate [adler32_z] to the closed form, which is
    where the [len = 1] shortcut and the deferred NULL test live.

    That is the shape of the whole item, stated as a boundary: the ALGEBRA is
    free, the TRANSCRIPTION is what costs. *)
Lemma ad_state0_of_packed : forall lo hi,
  0 <= lo < ADLER_BASE -> 0 <= hi < ADLER_BASE ->
  ad_state0 (Z.lor lo (Z.shiftl hi 16)) = {| a_adler := lo ; a_sum2 := hi |}.
Proof.
  intros lo hi Hlo Hhi. unfold ad_state0, ADLER_BASE in *. f_equal.
  - apply lor_split_low; lia.
  - apply lor_split_high; lia.
Qed.

Lemma ad_closed_state0 : forall a bs,
  ad_state0 (ad_closed a bs)
  = {| a_adler := a_adler (ad_run (ad_state0 a) bs) mod ADLER_BASE ;
       a_sum2  := a_sum2  (ad_run (ad_state0 a) bs) mod ADLER_BASE |}.
Proof.
  intros a bs. unfold ad_closed.
  apply ad_state0_of_packed; apply Z.mod_pos_bound; unfold ADLER_BASE; lia.
Qed.

(** UNCONDITIONAL. *)
Lemma ad_closed_app : forall a xs ys,
  ad_closed (ad_closed a xs) ys = ad_closed a (xs ++ ys).
Proof.
  intros a xs ys.
  unfold ad_closed at 1. rewrite ad_closed_state0.
  unfold ad_closed. rewrite ad_run_app.
  destruct (ad_run_cong ys
              {| a_adler := a_adler (ad_run (ad_state0 a) xs) mod ADLER_BASE ;
                 a_sum2  := a_sum2  (ad_run (ad_state0 a) xs) mod ADLER_BASE |}
              (ad_run (ad_state0 a) xs)
              ltac:(cbn [a_adler]; apply Z.mod_mod; unfold ADLER_BASE; lia)
              ltac:(cbn [a_sum2]; apply Z.mod_mod; unfold ADLER_BASE; lia)) as [CA CS].
  rewrite CA, CS. reflexivity.
Qed.

Lemma ad_wf_app : forall xs ys,
  ad_wf false xs -> ad_wf false ys -> ad_wf false (xs ++ ys).
Proof.
  intros xs ys [Hx _] [Hy _]. split; [|discriminate].
  intros b Hin. apply in_app_or in Hin. destruct Hin; [apply Hx|apply Hy]; assumption.
Qed.

(** §4's law.  The encoder's incremental accumulation over read chunks equals the
    closed form over the whole payload — which is what [TrailerMatchesPayload]
    needs and what [DeclIface] §4 parks with a named residue.

    Note which hypothesis is NOT here: nothing about the chunk LENGTHS.  A chunk
    of one byte is fine, because [AdWf] is threaded through the composition by
    [ad_closed_is_adwf] rather than avoided. *)
Theorem adler32_z_chunk : forall a xs ys,
  AdWf a -> ad_wf false xs -> ad_wf false ys ->
  adler32_z (adler32_z a false xs) false ys = adler32_z a false (xs ++ ys).
Proof.
  intros a xs ys Ha Hx Hy.
  rewrite (adler32_z_closed_form a xs Ha Hx).
  rewrite (adler32_z_closed_form (ad_closed a xs) ys (ad_closed_is_adwf a xs) Hy).
  rewrite (adler32_z_closed_form a (xs ++ ys) Ha (ad_wf_app xs ys Hx Hy)).
  apply ad_closed_app.
Qed.

(** And the invariant is closed under the law, so a fold over any number of
    chunks stays inside the hypothesis the next chunk needs. *)
Corollary adler32_z_chunk_adwf : forall a xs,
  AdWf a -> ad_wf false xs -> AdWf (adler32_z a false xs).
Proof.
  intros a xs Ha Hx.
  rewrite (adler32_z_closed_form a xs Ha Hx). apply ad_closed_is_adwf.
Qed.

(* ######################################################################### *)
(* 12.  THE MULTI-CHUNK FORM — and [AdWf] alone is NOT the right invariant     *)
(* ######################################################################### *)

(** What [read_buf] actually produces is not two chunks but a LIST of them: the
    encoder applies [adler32_z] once per read, so the payload's checksum is a fold
    and the clause states one call over the concatenation.

    **[AdWf] alone is not an invariant of the fold.**  With [AdWf]
    as the only hypothesis the fold is FALSE at zero chunks, and the
    refutation says exactly why: [adwf_does_not_bound_the_value] — [AdWf] reads
    two 16-bit windows and is blind to every bit at or above 32.  So an [AdWf]
    init can carry high bits that [adler32_z] discards, and the empty fold
    returns the init while the empty call returns the truncation.

    Witness, Qed'd below: [a = 2 ^ 32 + 1] has halves [(1, 0)], so [AdWf a] holds,
    yet [adler32_z a false [] = 1].  The fold returns [4294967297].

    **"The halves are small" and "the value is these halves" are different
    facts.** *)
Fixpoint ad_chunks (a : Z) (cs : list (list Z)) : Z :=
  match cs with
  | [] => a
  | c :: r => ad_chunks (adler32_z a false c) r
  end.

Theorem adwf_is_not_enough_for_the_fold :
  ~ (forall cs a, AdWf a -> (forall c, In c cs -> ad_wf false c) ->
       ad_chunks a cs = adler32_z a false (concat cs)).
Proof.
  intro H.
  assert (Hwf : AdWf 4294967297).
  { unfold AdWf.
    assert (H1 : Z.land 4294967297 65535 = 1) by reflexivity.
    assert (H2 : Z.land (Z.shiftr 4294967297 16) 65535 = 0) by reflexivity.
    rewrite H1, H2. unfold ADLER_BASE. split; lia. }
  specialize (H [] 4294967297 Hwf ltac:(intros c Hc; cbn in Hc; destruct Hc)).
  cbn [ad_chunks concat] in H.
  assert (Hval : adler32_z 4294967297 false [] = 1) by (vm_compute; reflexivity).
  rewrite Hval in H. discriminate.
Qed.

(** THE CORRECTED INVARIANT: canonical AND a machine word.  Both conjuncts are
    needed and neither implies the other — [AdWf] misses the high bits (above),
    and [0 <= a < 2 ^ 32] misses canonicality ([noncanon_init] is a word). *)
Definition AdVal (a : Z) : Prop := AdWf a /\ 0 <= a < 4294967296.

(** And it is CLOSED under the function, which is what makes it usable as a fold
    invariant: canonicality from [adler32_z_preserves_adwf], the word bound from
    [adler32_z_fits_word]. *)
Lemma adval_step : forall a bs, AdVal a -> ad_wf false bs -> AdVal (adler32_z a false bs).
Proof.
  intros a bs [Ha _] Hbs. split.
  - apply adler32_z_preserves_adwf; assumption.
  - apply adler32_z_fits_word; assumption.
Qed.

Lemma ad_closed_nil : forall a, AdVal a -> ad_closed a [] = a.
Proof.
  intros a [[Hlo Hhi] Hw]. unfold ad_closed, ad_state0.
  cbn [ad_run fold_left a_adler a_sum2].
  rewrite (Z.mod_small (Z.land a 65535) ADLER_BASE) by exact Hlo.
  rewrite (Z.mod_small (Z.land (Z.shiftr a 16) 65535) ADLER_BASE) by exact Hhi.
  rewrite land16_mod, Z.shiftr_div_pow2 by lia.
  replace (2 ^ 16) with 65536 by reflexivity.
  rewrite land16_mod.
  rewrite (Z.mod_small (a / 65536) 65536)
    by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  (* [Z_div_mod_eq_full], NOT [Z.div_mod_eq_full]: the div/mod identity lives at
     the top level in [Zdiv], not in the [Z] module.  Handed to [lia] rather than
     rewritten, because the identity's addends come in the opposite order and
     matching them costs a [Z.mul_comm] plus a [symmetry] that [lia] does not
     need. *)
  rewrite lor_is_add16 by (first [apply Z.mod_pos_bound; lia | apply Z.div_pos; lia]).
  pose proof (Z_div_mod_eq_full a 65536) as Hdm. lia.
Qed.

Lemma ad_wf_concat : forall cs,
  (forall c, In c cs -> ad_wf false c) -> ad_wf false (concat cs).
Proof.
  induction cs as [|c r IH]; intros H; cbn [concat].
  - split; [intros b Hb; cbn in Hb; destruct Hb|discriminate].
  - apply ad_wf_app; [apply H; left; reflexivity|].
    apply IH. intros d Hd. apply H; right; exact Hd.
Qed.

Theorem adler32_z_chunks : forall cs a,
  AdVal a -> (forall c, In c cs -> ad_wf false c) ->
  ad_chunks a cs = adler32_z a false (concat cs).
Proof.
  induction cs as [|c r IH]; intros a Ha Hcs; cbn [ad_chunks concat].
  - assert (Hnil : ad_wf false (@nil Z))
      by (split; [intros b Hb; cbn in Hb; destruct Hb|discriminate]).
    rewrite (adler32_z_closed_form a [] (proj1 Ha) Hnil).
    symmetry. apply ad_closed_nil. exact Ha.
  - assert (Hc : ad_wf false c) by (apply Hcs; left; reflexivity).
    assert (Hr : forall d, In d r -> ad_wf false d)
      by (intros d Hd; apply Hcs; right; exact Hd).
    rewrite (IH (adler32_z a false c) (adval_step a c Ha Hc) Hr).
    apply adler32_z_chunk; [apply Ha|exact Hc|apply ad_wf_concat; exact Hr].
Qed.

(** The clause's own starting point satisfies the invariant, so the fold applies
    to the encoder's actual run rather than to a hypothetical canonical init. *)
Lemma adval_init : AdVal (adler32_z 0 true []).
Proof.
  split; [exact adwf_init|]. rewrite adler_init_is_1. lia.
Qed.

Corollary adler32_z_chunks_from_init : forall cs,
  (forall c, In c cs -> ad_wf false c) ->
  ad_chunks (adler32_z 0 true []) cs
  = adler32_z (adler32_z 0 true []) false (concat cs).
Proof.
  intros cs Hcs. apply adler32_z_chunks; [exact adval_init|exact Hcs].
Qed.

Print Assumptions ad_state0_of_packed.
Print Assumptions ad_closed_state0.
Print Assumptions ad_closed_app.
Print Assumptions ad_wf_app.
Print Assumptions adler32_z_chunk.
Print Assumptions adler32_z_chunk_adwf.
Print Assumptions adwf_is_not_enough_for_the_fold.
Print Assumptions adval_step.
Print Assumptions ad_closed_nil.
Print Assumptions ad_wf_concat.
Print Assumptions adler32_z_chunks.
Print Assumptions adval_init.
Print Assumptions adler32_z_chunks_from_init.
Print Assumptions in_map_u8_is_byte.
Print Assumptions read_buf_chunk_ad_wf.
Print Assumptions abase_agrees_with_adler_base.
Print Assumptions nmax_agrees.
Print Assumptions noncanon_init_is_not_adwf.
Print Assumptions len1_does_not_restore_canonicality.
Print Assumptions ad_mod_wf.
Print Assumptions ad_nmax_id_or_mod.
Print Assumptions csub_is_mod.
Print Assumptions csub_polarity.
Print Assumptions csub_range.
Print Assumptions csub_fits_half.
Print Assumptions csub_le_65520.
Print Assumptions csub_escapes_base_above_2base.
Print Assumptions adwf_one.
Print Assumptions adler32_z_len1_csub.
Print Assumptions adler32_z_packed_off_len1.
Print Assumptions adler32_z_restores_adwf.
Print Assumptions len1_adwf_guarded.
Print Assumptions adler32_z_preserves_adwf.
Print Assumptions adler32_z_fits_word.
Print Assumptions one_sub_bound_narrow.
Print Assumptions one_sub_bound_wide.
Print Assumptions len1_halves_in_range.
Print Assumptions len1_sum2_in_range.
Print Assumptions len1_output_in_range.
Print Assumptions output_range_is_not_unconditional.
Print Assumptions range_holds_on_bytes_and_on_the_mod_path.
Print Assumptions packed_lt_2_32.
Print Assumptions packed_adler_lt_2_32.
Print Assumptions adwf_does_not_bound_the_value.
Print Assumptions bad_init_low_is_legal.
Print Assumptions bad_init_high_is_out_of_range.
Print Assumptions adwf_excludes_bad_init.
Print Assumptions bad_init_fails_only_in_the_high_half.
Print Assumptions land16_mod.
Print Assumptions land_disjoint_shiftl16.
Print Assumptions lor_is_add16.
Print Assumptions lor_split_low.
Print Assumptions lor_split_high.
Print Assumptions adwf_of_halves.
Print Assumptions adler_init_is_1.
Print Assumptions adwf_init.
Print Assumptions ad_run_bound.
Print Assumptions short_path_one_subtraction.
