(* SPDX-License-Identifier: MIT *)
(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.ItGTblReplLoop — the replication invariant, round the loop

    [ItGTblReplInv] pinned both ENDS of the induction ([repl_at_zero],
    [repl_at_full]) and validated the mid-loop clause's shape against the
    consumer's statement.  This file rides it round [it_loop]'s fixpoint and
    lands on obligation (b): [RootReplicated] for the root table of
    any accepted [it_model] call.

    ONE DESIGN CHANGE, AND IT IS THE WHOLE REASON THIS CLOSES.  [ReplBelow] — the
    clause validated in [ItGTblReplInv] — is NOT inductive on its own.  Writing
    its preservation proof, the case "[i] was written by an earlier code, [j] by
    the code being placed now" needs to contradict [j] lying in BOTH classes, and
    to do that from [ReplBelow] you need the earlier code's POSITION, which
    [ReplBelow] does not carry.  The fix is to carry the class-completeness
    statement instead:

      every done index's whole write class is done, and the table is CONSTANT
      on it

    ([ClassDone] below).  That form is inductive, and it pays for itself twice:

      - the cross case becomes free — a member of an earlier code's class is
        DONE at the old position, while every member of the current code's class
        is NOT (the window lemma below), so the two classes cannot meet;
      - therefore the induction consumes NO prefix-freeness.  [ItGTblRepl]'s
        [classes_disjoint_of_positions] / [prefix_free_of_positions] are true and
        proved, but the loop does not need them: class disjointness arrives from
        the position geometry through the completeness clause.  Recorded because
        the "PRESERVED half", once taken to be the
        prefix-freeness argument, is not what the fixpoint asks for.

    ONE STRENGTHENING OF THE CARRIED STATE, and it is forced by the sub-table
    phase.  When the last code of a sub-table is placed, a ROOT unit completes
    without any root entry being written — the entry that becomes done is the
    sub-table POINTER, written on an earlier trip.  [ClassDone] then owes that
    index's class, which is a singleton exactly when the pointer's width is
    [root].  [CovInv]'s phase-2 clause gives only [1 <= c_bits <= root], so this
    file carries the exact form as a second conjunct ([ReplSt]).  It is cheap —
    the pointer is written by [mkCodeT _ (x_root c) _] — but it is not free, and
    a version of this file that assumed [CovInv] sufficed would fail in exactly
    the arm the incomplete-code fix-up lives in. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ItGTblRev ItGTblGeom ItGTblSortWin ItGTblCover ItGTblRepl
  ItGTblReplInv.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGTblReplLoop () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover8CovCtxOkC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover6CovInvC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>ItGTblReplLoop6ReplStI47Corelib4Init5Logic3and00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>ItGTblReplLoop9ClassDoneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_rootC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_tblC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover3PosC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit:ItGTblGeom7it_massK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_lenI47Corelib4Init5Logic2eq00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base6c_bitsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_lowI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6ItStep00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_stepK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6ItStep01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>ItGTblReplLoop?repl_after_fillC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_fillC56Stdlib6ZArith6BinInt1Z6to_natC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z6shiftlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_currC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_dropC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_nextC56Stdlib6ZArith6BinInt1Z6shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_huffC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_hereC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover=cov_step_contC56Stdlib6ZArith6BinInt1Z2leC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_maskC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5x_maxC47Corelib4Init5Logic3notK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7x_codesC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_lensC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin6sw_cntC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_workC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin7sw_workI47Corelib4Init5Logic2or00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin7sw_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7s_countI47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3ltbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3mulC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9ItGTblRev4zrevC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover8CovBelowC56Stdlib6ZArith6BinInt1Z6moduloC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>ItGTblReplLoopEstep_pos_advance_contC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>ItGTblReplLoop?step_shape_contK46Stdlib9micromega=RingMicromega3Op205C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblI47Corelib4Init5Logic2ex00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4Code00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4tsetK47Corelib4Init5Logic3and01C47Corelib4Init5Logic8eq_ind_rK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z=mod_pos_boundC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover:pow2_pos_zC56Stdlib6ZArith6BinInt1Z=pow_le_mono_rC47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3oppI47Corelib7Numbers7BinNums8positive00C57Corelib7BinNums6PosDef3Pos4succC56Stdlib6ZArith6BinInt1Z7pos_subK47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z7div_posK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover?fill_miss_belowK46Stdlib9micromega7EnvRing5PExpr04C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit;ItGTblCover7shiftl1K46Stdlib9micromega7EnvRing5PExpr03C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblReplInv8UnitDoneC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>ItGTblReplLoopBpos_in_root_unit_zK46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega5Tauto8GFormula07C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit>ItGTblReplLoopEclassdone_tset_undoneC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base9tset_same".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Open Scope Z_scope.

(* ######################################################################### *)
(* 1.  The inductive clause                                                   *)
(* ######################################################################### *)

(** "Every root index whose unit is done carries a COMPLETE, CONSTANT class."
    The class is taken at the entry's own width [c_bits (t i)], which is the
    width of the code that wrote it, so the clause says exactly what the fill
    loop does: one code writes one residue class, entirely, with one entry. *)
Definition ClassDone (root : Z) (t : ztbl) (P : Z) : Prop :=
  forall i, 0 <= i < 2 ^ root -> UnitDone root i P ->
    forall j, 0 <= j < 2 ^ root ->
      j mod 2 ^ (c_bits (t i)) = i mod 2 ^ (c_bits (t i)) ->
      UnitDone root j P /\ t j = t i.

(** THE BRIDGE TO THE PROVED ENDPOINT.  Everything downstream of here is already
    proved in [ItGTblReplInv]: [ReplBelow] at the full position IS
    [RootReplicated], and with positive widths it is [RootPrefixDet].  So this
    file's only obligation is [ClassDone] at the exit. *)
Lemma classdone_repl : forall root t P, ClassDone root t P -> ReplBelow root t P.
Proof.
  intros root t P H i j Hi Hj Hui Huj Hmod.
  destruct (H i Hi Hui j Hj (eq_sym Hmod)) as [_ Heq].
  rewrite Heq. reflexivity.
Qed.

Lemma unitdone_le : forall root i P Q,
  UnitDone root i P -> P <= Q -> UnitDone root i Q.
Proof. intros root i P Q H Hpq. unfold UnitDone in *. lia. Qed.

(** A unit is at least one root-scale block wide, so nothing is done at 0. *)
Lemma unit_pos_lower : forall root i, 0 <= root <= 15 ->
  2 ^ (15 - root) <= (zrev (Z.to_nat root) i + 1) * 2 ^ (15 - root).
Proof.
  intros root i Hr.
  pose proof (zrev_nonneg (Z.to_nat root) i) as H0.
  assert (Hp : 0 < 2 ^ (15 - root)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hm : 1 * 2 ^ (15 - root) <= (zrev (Z.to_nat root) i + 1) * 2 ^ (15 - root))
    by (apply Z.mul_le_mono_nonneg_r; lia).
  lia.
Qed.

Lemma unit_not_done_zero : forall root i, 0 <= root <= 15 -> ~ UnitDone root i 0.
Proof.
  intros root i Hr H. unfold UnitDone in H.
  pose proof (unit_pos_lower root i Hr).
  assert (0 < 2 ^ (15 - root)) by (apply Z.pow_pos_nonneg; lia).
  lia.
Qed.

(** THE BASE CASE: at position 0 the clause is vacuous. *)
Lemma classdone_zero : forall root t, 0 <= root <= 15 -> ClassDone root t 0.
Proof.
  intros root t Hr i Hi Hui.
  exfalso. exact (unit_not_done_zero root i Hr Hui).
Qed.

(** A write at an index that is NOT done is invisible to the clause: no done
    index can be it, and no done index's class can contain it (the class of a
    done index is all-done).  This is how the sub-table POINTER write passes. *)
Lemma classdone_tset_undone : forall root t P k e,
  ClassDone root t P -> ~ UnitDone root k P -> ClassDone root (tset t k e) P.
Proof.
  intros root t P k e H Hk i Hi Hui j Hj Hmod.
  assert (Hik : i <> k) by (intro Heq; subst i; exact (Hk Hui)).
  rewrite (tset_other t k e i Hik) in Hmod |- *.
  destruct (H i Hi Hui j Hj Hmod) as [Hdj Heq].
  assert (Hjk : j <> k) by (intro Hq; subst j; exact (Hk Hdj)).
  rewrite (tset_other t k e j Hjk).
  split; [exact Hdj | exact Heq].
Qed.

(* ######################################################################### *)
(* 2.  THE MISSING GEOMETRY: the converse of [unit_cross_short]               *)
(* ######################################################################### *)

(** [ItGTblGeom]'s [unit_cross_short] says a NEWLY COMPLETED unit lies in the
    current code's class.  The induction also needs the other direction — every
    class member's unit lies in the code's interval, hence is not done before the
    trip and is done after it.  Together they say the newly-done set IS the class,
    which is what makes the two halves of the invariant meet.

    (Register: a one-directional geometry lemma gives coverage without
    disjointness; the pair is what composes.  [ItGTblRepl]'s [fill_class_iff]
    made the same point about the write set — this is the same shape one level
    up, about the position interval.) *)
Lemma class_unit_window : forall (R L : nat) (huff j : Z),
  (L <= R)%nat -> (R <= 15)%nat ->
  0 <= huff < 2 ^ Z.of_nat L ->
  0 <= j < 2 ^ Z.of_nat R ->
  j mod 2 ^ Z.of_nat L = huff ->
  zrev L huff * 2 ^ (15 - Z.of_nat L) < (zrev R j + 1) * 2 ^ (15 - Z.of_nat R)
  /\ (zrev R j + 1) * 2 ^ (15 - Z.of_nat R)
     <= zrev L huff * 2 ^ (15 - Z.of_nat L) + 2 ^ (15 - Z.of_nat L).
Proof.
  intros R L huff j HLR HR15 Hhuff Hj Hmod.
  assert (HDex : (L + (R - L))%nat = R) by lia.
  set (D := (R - L)%nat) in *.
  pose proof (pow2_pos_nat L) as HpL.
  pose proof (pow2_pos_nat D) as HpD.
  assert (HSpos : 0 < 2 ^ (15 - Z.of_nat R)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hexp : 2 ^ (15 - Z.of_nat L) = 2 ^ (15 - Z.of_nat R) * 2 ^ Z.of_nat D).
  { rewrite <- Z.pow_add_r by lia. f_equal. unfold D. lia. }
  remember (j / 2 ^ Z.of_nat L) as b eqn:Hb.
  assert (Hjab : j = huff + b * 2 ^ Z.of_nat L).
  { subst b. pose proof (Z.div_mod j (2 ^ Z.of_nat L) ltac:(lia)) as Hdm.
    rewrite Hmod in Hdm. lia. }
  assert (Hsplit : zrev R j = zrev L huff * 2 ^ Z.of_nat D + zrev D b).
  { rewrite <- HDex, Hjab. exact (zrev_split L D huff b Hhuff). }
  pose proof (zrev_nonneg D b) as Hb0.
  pose proof (zrev_lt D b) as HbU.
  pose proof (zrev_nonneg L huff) as Hh0.
  rewrite Hexp, Hsplit. split; nia.
Qed.

(** And the long-code containment: a code narrower than [root] does not span a
    root unit, so its position sits INSIDE the unit of its own root prefix.  This
    is [unit_cross_long]'s two internal bounds, which that lemma did not export;
    the sub-table phase needs them to say the pointer index is not yet done. *)
Lemma pos_in_root_unit : forall (R L : nat) (huff : Z),
  (R <= L)%nat -> (L <= 15)%nat -> 0 <= huff < 2 ^ Z.of_nat L ->
  zrev R (huff mod 2 ^ Z.of_nat R) * 2 ^ (15 - Z.of_nat R)
    <= zrev L huff * 2 ^ (15 - Z.of_nat L)
  /\ zrev L huff * 2 ^ (15 - Z.of_nat L)
     < (zrev R (huff mod 2 ^ Z.of_nat R) + 1) * 2 ^ (15 - Z.of_nat R).
Proof.
  intros R L huff HRL HL15 Hhuff.
  assert (HDex : (R + (L - R))%nat = L) by lia.
  set (D := (L - R)%nat) in *.
  pose proof (pow2_pos_nat R) as HpR.
  pose proof (pow2_pos_nat D) as HpD.
  assert (HTpos : 0 < 2 ^ (15 - Z.of_nat L)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hexp : 2 ^ Z.of_nat D * 2 ^ (15 - Z.of_nat L) = 2 ^ (15 - Z.of_nat R)).
  { rewrite <- Z.pow_add_r by lia. f_equal. unfold D. lia. }
  remember (huff mod 2 ^ Z.of_nat R) as low eqn:Hlow.
  remember (huff / 2 ^ Z.of_nat R) as q eqn:Hq.
  assert (Hlowr : 0 <= low < 2 ^ Z.of_nat R)
    by (subst low; apply Z.mod_pos_bound; lia).
  assert (Hhsplit : huff = low + q * 2 ^ Z.of_nat R).
  { subst low q. pose proof (Z.div_mod huff (2 ^ Z.of_nat R) ltac:(lia)) as Hdm. lia. }
  assert (Hrev : zrev L huff = zrev R low * 2 ^ Z.of_nat D + zrev D q).
  { rewrite <- HDex, Hhsplit. exact (zrev_split R D low q Hlowr). }
  pose proof (zrev_nonneg D q) as Hq0.
  pose proof (zrev_lt D q) as HqU.
  pose proof (zrev_nonneg R low) as Hl0.
  rewrite Hrev, <- Hexp. split; nia.
Qed.

(** The three geometry facts at the [Z] widths the invariant is stated in.  Done
    as separate adapters rather than by restating the lemmas: [zrev]'s recursion
    is on [nat] and every proof above needs it there, while [UnitDone] is
    [Z]-indexed because [CovInv] is. *)
Lemma class_window_z : forall root L huff j,
  1 <= L <= root -> root <= 15 -> 0 <= huff < 2 ^ L ->
  0 <= j < 2 ^ root -> j mod 2 ^ L = huff ->
  ~ UnitDone root j (zrev (Z.to_nat L) huff * 2 ^ (15 - L))
  /\ UnitDone root j (zrev (Z.to_nat L) huff * 2 ^ (15 - L) + 2 ^ (15 - L)).
Proof.
  intros root L huff j HL Hroot Hhuff Hj Hmod.
  pose proof (class_unit_window (Z.to_nat root) (Z.to_nat L) huff j
                ltac:(lia) ltac:(lia)) as Hw.
  rewrite (Z2Nat.id L) in Hw by lia.
  rewrite (Z2Nat.id root) in Hw by lia.
  destruct (Hw Hhuff Hj Hmod) as [H1 H2].
  unfold UnitDone. split; [lia | lia].
Qed.

Lemma unit_cross_short_z : forall root L huff j,
  1 <= L <= root -> root <= 15 -> 0 <= huff < 2 ^ L -> 0 <= j < 2 ^ root ->
  zrev (Z.to_nat L) huff * 2 ^ (15 - L)
    < (zrev (Z.to_nat root) j + 1) * 2 ^ (15 - root) ->
  (zrev (Z.to_nat root) j + 1) * 2 ^ (15 - root)
    <= zrev (Z.to_nat L) huff * 2 ^ (15 - L) + 2 ^ (15 - L) ->
  j mod 2 ^ L = huff.
Proof.
  intros root L huff j HL Hroot Hhuff Hj H1 H2.
  pose proof (unit_cross_short (Z.to_nat root) (Z.to_nat L) huff j
                ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
  rewrite (Z2Nat.id L) in Hc by lia.
  rewrite (Z2Nat.id root) in Hc by lia.
  exact (Hc Hhuff Hj H1 H2).
Qed.

Lemma unit_cross_long_z : forall root L huff j,
  1 <= root -> root < L -> L <= 15 -> 0 <= huff < 2 ^ L -> 0 <= j < 2 ^ root ->
  zrev (Z.to_nat L) huff * 2 ^ (15 - L)
    < (zrev (Z.to_nat root) j + 1) * 2 ^ (15 - root) ->
  (zrev (Z.to_nat root) j + 1) * 2 ^ (15 - root)
    <= zrev (Z.to_nat L) huff * 2 ^ (15 - L) + 2 ^ (15 - L) ->
  j = huff mod 2 ^ root.
Proof.
  intros root L huff j Hr1 HrL HL15 Hhuff Hj H1 H2.
  pose proof (unit_cross_long (Z.to_nat root) (Z.to_nat L) huff j
                ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
  rewrite (Z2Nat.id L) in Hc by lia.
  rewrite (Z2Nat.id root) in Hc by lia.
  exact (Hc Hhuff Hj H1 H2).
Qed.

(** Only the strict half of [pos_in_root_unit] is consumed (a sub-table's
    position has NOT completed its own root unit), so only that half is
    adapted. *)
Lemma pos_in_root_unit_z : forall root L huff,
  0 <= root <= L -> L <= 15 -> 0 <= huff < 2 ^ L ->
  zrev (Z.to_nat L) huff * 2 ^ (15 - L)
    < (zrev (Z.to_nat root) (huff mod 2 ^ root) + 1) * 2 ^ (15 - root).
Proof.
  intros root L huff Hr HL Hhuff.
  pose proof (pos_in_root_unit (Z.to_nat root) (Z.to_nat L) huff
                ltac:(lia) ltac:(lia)) as Hw.
  rewrite (Z2Nat.id L) in Hw by lia.
  rewrite (Z2Nat.id root) in Hw by lia.
  exact (proj2 (Hw Hhuff)).
Qed.

(* ######################################################################### *)
(* 3.  The two fill facts, as [ClassDone] steps                              *)
(* ######################################################################### *)

(** The write set, pointwise, in the two directions the step needs.  Both are
    [fill_class_iff] composed with [it_fill_hit] / [it_fill_miss]; named here so
    the step proof never re-derives the [exists k] form. *)
Lemma fill_class_hit : forall root L huff t h j,
  0 <= L <= root -> 0 <= huff < 2 ^ L -> 0 <= j < 2 ^ root ->
  j mod 2 ^ L = huff ->
  it_fill (Z.to_nat (2 ^ (root - L))) t huff (2 ^ L) h j = h.
Proof.
  intros root L huff t h j HL Hh Hj Hmod.
  assert (HpL : 0 < 2 ^ L) by (apply Z.pow_pos_nonneg; lia).
  assert (Hcast : Z.of_nat (Z.to_nat (2 ^ (root - L))) = 2 ^ (root - L))
    by (apply Z2Nat.id, Z.pow_nonneg; lia).
  destruct (proj1 (fill_class_iff root L huff j HL Hh) (conj Hj Hmod))
    as (k & Hk & ->).
  apply it_fill_hit; [exact HpL | rewrite Hcast; exact Hk].
Qed.

Lemma fill_class_miss : forall root L huff t h j,
  0 <= L <= root -> 0 <= huff < 2 ^ L -> j mod 2 ^ L <> huff ->
  it_fill (Z.to_nat (2 ^ (root - L))) t huff (2 ^ L) h j = t j.
Proof.
  intros root L huff t h j HL Hh Hne.
  assert (Hcast : Z.of_nat (Z.to_nat (2 ^ (root - L))) = 2 ^ (root - L))
    by (apply Z2Nat.id, Z.pow_nonneg; lia).
  apply it_fill_miss. intros k Hk Heq.
  rewrite Hcast in Hk.
  destruct (proj2 (fill_class_iff root L huff j HL Hh)
              (ex_intro _ k (conj Hk Heq))) as [_ Hm].
  exact (Hne Hm).
Qed.

(** THE ACHIEVED STEP: a short code's fill.  Its class becomes uniform (value
    [here], width [L]) and — by the window lemma — the class is exactly the set
    of units the position newly completes, so the clause holds at the advanced
    position with no bookkeeping about which codes came before. *)
Lemma classdone_fill_short : forall root L huff t here P,
  1 <= L <= root -> root <= 15 -> 0 <= huff < 2 ^ L ->
  c_bits here = L ->
  P = zrev (Z.to_nat L) huff * 2 ^ (15 - L) ->
  ClassDone root t P ->
  ClassDone root (it_fill (Z.to_nat (2 ^ (root - L))) t huff (2 ^ L) here)
    (P + 2 ^ (15 - L)).
Proof.
  intros root L huff t here P HL Hroot Hhuff Hbits Hpos H.
  subst P.
  assert (HpL : 0 < 2 ^ (15 - L)) by (apply Z.pow_pos_nonneg; lia).
  intros i Hi Hui j Hj Hmod.
  destruct (Z.eq_dec (i mod 2 ^ L) huff) as [Hic | Hic].
  - (* [i] is in the class the trip just wrote *)
    rewrite (fill_class_hit root L huff t here i ltac:(lia) Hhuff Hi Hic) in Hmod |- *.
    rewrite Hbits in Hmod.
    assert (Hjc : j mod 2 ^ L = huff) by (rewrite Hmod; exact Hic).
    rewrite (fill_class_hit root L huff t here j ltac:(lia) Hhuff Hj Hjc).
    split; [| reflexivity].
    exact (proj2 (class_window_z root L huff j HL Hroot Hhuff Hj Hjc)).
  - (* [i] is outside it: untouched, and already done before the trip *)
    rewrite (fill_class_miss root L huff t here i ltac:(lia) Hhuff Hic) in Hmod |- *.
    assert (Hdi : UnitDone root i (zrev (Z.to_nat L) huff * 2 ^ (15 - L))).
    { destruct (Z_le_gt_dec ((zrev (Z.to_nat root) i + 1) * 2 ^ (15 - root))
                  (zrev (Z.to_nat L) huff * 2 ^ (15 - L))) as [Hle | Hgt];
        [exact Hle | exfalso].
      apply Hic.
      apply (unit_cross_short_z root L huff i HL Hroot Hhuff Hi);
        [lia | unfold UnitDone in Hui; lia]. }
    destruct (H i Hi Hdi j Hj Hmod) as [Hdj Heq].
    assert (Hjc : j mod 2 ^ L <> huff).
    { intro Hq.
      exact (proj1 (class_window_z root L huff j HL Hroot Hhuff Hj Hq) Hdj). }
    rewrite (fill_class_miss root L huff t here j ltac:(lia) Hhuff Hjc).
    (* NOT [unitdone_le _ _ _ _ Hdj ltac:(lia)]: the target position is only
       determined by the expected type, so at the moment the inner [lia] runs its
       goal still carries an open metavariable and it reports "Cannot find
       witness" — a missing-hypothesis message for a fully-hypothesised goal. *)
    split; [unfold UnitDone in Hdj |- *; lia | exact Heq].
Qed.

(** THE OTHER STEP: a fill that does not touch the root region at all (the
    sub-table phase).  The table is unchanged there, and the position may still
    complete a root unit — the one whose pointer the earlier trip wrote.  That
    index's class is a singleton PROVIDED its width is exactly [root], which is
    the hypothesis this file carries in [ReplSt]. *)
Lemma classdone_fill_miss_root : forall root t t' P Q,
  0 <= root -> P <= Q ->
  (forall i, 0 <= i < 2 ^ root -> t' i = t i) ->
  (forall i, 0 <= i < 2 ^ root -> UnitDone root i Q -> ~ UnitDone root i P ->
     c_bits (t i) = root) ->
  ClassDone root t P -> ClassDone root t' Q.
Proof.
  intros root t t' P Q Hr Hpq Hagree Hnew H i Hi Hui j Hj Hmod.
  rewrite (Hagree i Hi) in Hmod |- *.
  rewrite (Hagree j Hj).
  destruct (Z_le_gt_dec ((zrev (Z.to_nat root) i + 1) * 2 ^ (15 - root)) P)
    as [Hold | Hfresh].
  - destruct (H i Hi Hold j Hj Hmod) as [Hdj Heq].
    split; [exact (unitdone_le root j P Q Hdj Hpq) | exact Heq].
  - assert (Hb : c_bits (t i) = root).
    { apply (Hnew i Hi Hui). unfold UnitDone. lia. }
    rewrite Hb in Hmod.
    rewrite (Z.mod_small j (2 ^ root)) in Hmod by exact Hj.
    rewrite (Z.mod_small i (2 ^ root)) in Hmod by exact Hi.
    subst j. split; [exact Hui | reflexivity].
Qed.

(* ######################################################################### *)
(* 4.  Reading the step's result WITHOUT [injection]                          *)
(* ######################################################################### *)

(** [it_step]'s [ItCont] records carry [it_subsz 16 ...], whose [left] argument
    doubles per level, and [injection] on such an equality does not terminate in
    practice (Inftrees.v's own note).  So every field this file needs is
    read through a MATCH-VALUED predicate proved for [it_step c st] directly:
    the branch analysis happens where the scrutinee is still a term, the record
    literals are projected by [cbn], and nothing is ever inverted.

    [ItBreak] is the exception in the precedent ([cov_step_break] does
    [injection]) and it is sound there because that record has no [it_subsz] —
    but reading it the same way costs nothing and keeps one discipline. *)
Definition StepShape (c : ItCtx) (st : ItSt) (r : ItStep) : Prop :=
  match r with
  | ItCont s =>
      (s_tbl s = it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                   (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                   (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)
       /\ s_low s = s_low st)
      \/ (exists e,
            s_tbl s = tset (it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                              (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                              (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st))
                        (s_low s) e
            /\ c_bits e = x_root c
            /\ x_root c < s_len s)
  | ItBreak s =>
      s_tbl s = it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                  (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                  (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)
      /\ s_huff s = it_rev_incr (s_huff st) (s_len st)
      /\ s_len s = s_len st
      /\ s_drop s = s_drop st
      /\ s_next s = s_next st
  | ItOverflow _ => True
  end.

Lemma step_shape : forall c st, 0 <= x_root c < 256 -> StepShape c st (it_step c st).
Proof.
  intros c st Hr. unfold StepShape, it_step. cbv zeta.
  (* the [if]s are opened by a goal-shape match, so the branch conditions get
     NAMES without the enormous boolean expressions being written out here *)
  match goal with |- context [if ?b then _ else _] => destruct b eqn:Hbrk end.
  - cbn [s_tbl s_huff s_len s_drop s_next]. repeat split; reflexivity.
  - match goal with |- context [if ?b then _ else _] => destruct b eqn:Hsub end.
    + match goal with |- context [if ?b then _ else _] => destruct b eqn:Hen end.
      * exact I.
      * right. cbn [s_tbl s_low s_len].
        (* Take the witness FROM the goal, not by unification.  With [eexists]
           the [c_bits ?e = x_root c] goal is reachable while [?e] is still
           open, and [rewrite bits_mkCodeT] then has no [mkCodeT] to match. *)
        match goal with
        | |- exists e, tset _ _ ?E = _ /\ _ => exists E
        end.
        split; [reflexivity | split].
        -- rewrite bits_mkCodeT by lia. reflexivity.
        -- apply Z.ltb_lt. destruct (andb_prop _ _ Hsub) as [Hl _]. exact Hl.
    + left. cbn [s_tbl s_low]. split; reflexivity.
Qed.

Lemma step_shape_cont : forall c st st',
  0 <= x_root c < 256 -> it_step c st = ItCont st' ->
  (s_tbl st' = it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                 (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                 (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)
   /\ s_low st' = s_low st)
  \/ (exists e,
        s_tbl st' = tset (it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                            (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                            (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st))
                      (s_low st') e
        /\ c_bits e = x_root c
        /\ x_root c < s_len st').
Proof.
  intros c st st' Hr H.
  pose proof (step_shape c st Hr) as Hs. rewrite H in Hs. exact Hs.
Qed.

Lemma step_shape_break : forall c st st1,
  0 <= x_root c < 256 -> it_step c st = ItBreak st1 ->
  s_tbl st1 = it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)
  /\ s_huff st1 = it_rev_incr (s_huff st) (s_len st)
  /\ s_len st1 = s_len st
  /\ s_drop st1 = s_drop st
  /\ s_next st1 = s_next st.
Proof.
  intros c st st1 Hr H.
  pose proof (step_shape c st Hr) as Hs. rewrite H in Hs. exact Hs.
Qed.

(** The counts, which every exit carrying a state shares, and the position
    advance that follows from them. *)
Definition it_cnt_of (r : ItStep) (d : zarr) : zarr :=
  match r with
  | ItCont s => s_count s
  | ItBreak s => s_count s
  | ItOverflow _ => d
  end.

Lemma it_step_cnt_all : forall c st,
  it_cnt_of (it_step c st)
    (zset (s_count st) (s_len st) (s_count st (s_len st) - 1))
  = zset (s_count st) (s_len st) (s_count st (s_len st) - 1).
Proof.
  intros c st. unfold it_cnt_of, it_step. cbv zeta.
  repeat (match goal with
          | |- context [if ?b then _ else _] => destruct b eqn:?
          end); cbn [s_count]; reflexivity.
Qed.

Lemma step_pos_advance_cont : forall M0 c st st',
  1 <= s_len st <= 15 -> it_step c st = ItCont st' ->
  Pos M0 st' = Pos M0 st + 2 ^ (15 - s_len st).
Proof.
  intros M0 c st st' Hlen H.
  pose proof (it_step_cnt_all c st) as Hc. rewrite H in Hc. cbn [it_cnt_of] in Hc.
  unfold Pos. rewrite Hc. apply pos_advance. lia.
Qed.

Lemma step_pos_advance_break : forall M0 c st st1,
  1 <= s_len st <= 15 -> it_step c st = ItBreak st1 ->
  Pos M0 st1 = Pos M0 st + 2 ^ (15 - s_len st).
Proof.
  intros M0 c st st1 Hlen H.
  pose proof (it_step_cnt_all c st) as Hc. rewrite H in Hc. cbn [it_cnt_of] in Hc.
  unfold Pos. rewrite Hc. apply pos_advance. lia.
Qed.

(** The break's own condition, read the same way: [ItBreak] happens only with the
    current length exhausted AND equal to [max], which is what makes the position
    at the break the whole Kraft mass. *)
Lemma step_break_cond : forall c st st1,
  it_step c st = ItBreak st1 ->
  zset (s_count st) (s_len st) (s_count st (s_len st) - 1) (s_len st) = 0
  /\ s_len st = x_max c.
Proof.
  intros c st st1 H. unfold it_step in H. cbv zeta in H.
  destruct (Z.eqb (zset (s_count st) (s_len st) (s_count st (s_len st) - 1) (s_len st)) 0)
    eqn:H1;
    destruct (Z.eqb (s_len st) (x_max c)) eqn:H2; cbn [andb] in H;
    try (exfalso;
         repeat match type of H with
                | (if ?b then _ else _) = _ => destruct b
                end;
         discriminate H).
  split; [apply Z.eqb_eq; exact H1 | apply Z.eqb_eq; exact H2].
Qed.

(* ######################################################################### *)
(* 5.  The trip                                                               *)
(* ######################################################################### *)

(** The [ClassDone] analogue of [cov_after_fill]: whatever the trip's fill does,
    the clause survives it at the advanced position.  The phase decides WHICH
    argument applies — phase 1 writes a class inside the root region (achieved),
    phase 2 writes only inside a sub-table and can complete a root unit whose
    entry is the pointer (preserved). *)
Lemma repl_after_fill : forall c cnt0 st,
  CovCtxOk c cnt0 -> CovInv c cnt0 st ->
  ClassDone (x_root c) (s_tbl st) (Pos (it_mass 15%nat 1 cnt0) st) ->
  (x_root c < s_len st -> c_bits (s_tbl st (s_low st)) = x_root c) ->
  ClassDone (x_root c)
    (it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
             (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
             (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st))
    (Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st)).
Proof.
  intros c cnt0 st Hctx Hinv Hcd Hptr.
  destruct Hctx as (Hroot & Hmask & Hmx & Hmxnz & Hmxz & Hnn & Hcodes & Hlens
                    & Hcnt0 & Hwork & Hupper & Hcase & Hrootmx).
  destruct Hinv as (Hlen & Hhuff & HwinL & HwinU & Hcnt & Hpos & Hcov & Hphase).
  destruct Hphase as [(Hd & Hc & Hnx & Hlow & Hlr) | (Hd & Hrl & Hnx & Hlow & Hlb)].
  - (* PHASE 1: the fill IS the root region's class for this code *)
    rewrite Hd, Hc, Hnx, Z.shiftr_0_r, Z.sub_0_r, Z.add_0_l.
    rewrite (shiftl1 (s_len st) ltac:(lia)), (shiftl1 (x_root c) ltac:(lia)).
    replace (2 ^ x_root c / 2 ^ s_len st) with (2 ^ (x_root c - s_len st))
      by (apply Z.pow_sub_r; lia).
    (* premise order is this file's own lemma's, so the bracket list is
       deterministic, unlike the [repeat split] order *)
    apply (classdone_fill_short (x_root c) (s_len st) (s_huff st) (s_tbl st)
             (it_here c st) (Pos (it_mass 15%nat 1 cnt0) st));
      [ lia | lia | exact Hhuff
      | rewrite bits_here_val by (rewrite Hd; lia); rewrite Hd; lia
      | exact Hpos | exact Hcd ].
  - (* PHASE 2: the fill is entirely inside a sub-table *)
    assert (Hincr : Z.shiftl 1 (s_len st - s_drop st) = 2 ^ (s_len st - s_drop st))
      by (apply shiftl1; lia).
    assert (Hsr : 0 <= Z.shiftr (s_huff st) (s_drop st)).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.div_pos; [lia | apply pow2_pos_z; lia]. }
    assert (Hp15 : 0 < 2 ^ (15 - s_len st)) by (apply pow2_pos_z; lia).
    apply (classdone_fill_miss_root (x_root c) (s_tbl st)
             (it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st))
             (Pos (it_mass 15%nat 1 cnt0) st)
             (Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st))).
    + lia.
    + lia.
    + (* the root region is below the fill's base index *)
      intros i Hi. apply fill_miss_below;
        [ rewrite Hincr; apply pow2_pos_z; lia | lia ].
    + (* a newly completed root unit is this sub-table's own prefix, and that
         entry is the POINTER, whose width is exactly [root] *)
      intros i Hi Hdq Hdp.
      assert (H1 : zrev (Z.to_nat (s_len st)) (s_huff st) * 2 ^ (15 - s_len st)
                   < (zrev (Z.to_nat (x_root c)) i + 1) * 2 ^ (15 - x_root c)).
      { unfold UnitDone in Hdp. rewrite Hpos in Hdp. lia. }
      assert (H2 : (zrev (Z.to_nat (x_root c)) i + 1) * 2 ^ (15 - x_root c)
                   <= zrev (Z.to_nat (s_len st)) (s_huff st) * 2 ^ (15 - s_len st)
                      + 2 ^ (15 - s_len st)).
      { unfold UnitDone in Hdq. rewrite Hpos in Hdq. lia. }
      assert (Hi0 : i = s_huff st mod 2 ^ x_root c)
        by (apply (unit_cross_long_z (x_root c) (s_len st) (s_huff st) i);
            [lia | lia | lia | lia | lia | exact H1 | exact H2]).
      rewrite Hi0, <- Hlow. apply Hptr. lia.
    + exact Hcd.
Qed.

(** The state-level invariant this file carries: the clause, plus the exact width
    of the current sub-table's pointer (see the header — [CovInv] gives only the
    range, and the singleton-class argument needs the equality). *)
Definition ReplSt (c : ItCtx) (cnt0 : zarr) (st : ItSt) : Prop :=
  ClassDone (x_root c) (s_tbl st) (Pos (it_mass 15%nat 1 cnt0) st)
  /\ (x_root c < s_len st -> c_bits (s_tbl st (s_low st)) = x_root c).

(** THE PRESERVED STEP. *)
Lemma repl_step_cont : forall c cnt0 st st',
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> ReplSt c cnt0 st ->
  it_step c st = ItCont st' -> ReplSt c cnt0 st'.
Proof.
  ltac2:(KReplay.run1 (kr_t_ItGTblReplLoop ()) [] "p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001OS10g002gS11Q11g004ES12f3f2O2g005ZS13f4f3f2O3g006mS14f5f4f3O3g008CS15g008^S16g00:7S17f6O1g00;US18f4O1g00=2S19g00>BS1:g00?US1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g00@4S1<O1O1O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1O1O1O1O1O1S1Dg00@SS1Eg00A1S1FO1f5O3f4O2O3g00AVS1GQ17f6O1g00B2S1Hf4O1O2g00COS1Ig00CiS1Jg00DGS1KQ18f5g00EaS1Lf5O1O2O1Q17f7O1O3pB1000Q1Ig00G>S1Mg00H^S1Nf7f5O2g00J=S1Of4O1O3Q14f8f7f5O3pB1000f0Q16Q17f8O1Q18f6O1Q19Q1:Q1DQ1EQ1FO1f7O3f6O2O3Q1GQ17f9O1Q1Hf7O1O2Q1IQ1JQ1KQ18f8Q1Lf8O1O2O1Q17f:O1O3pB1000Q1IQ1MQ1Nf:f8O2Q1Of7O1O3g00K]f;f:f9f7f6f2f1O7Q16Q17f;O1g00M<S1Pg00N[S1Qg00O;S1Rg00OXS1SQ1EQ1FO1g00P8S1Tf9O1O2Q1SQ1EQ1FO1g00QVS1UQ1Hf9O1g00R3S1Vf9O1O2O2S1WO2O1Q18f9O1g00SQS1Xg00SnS1Yf9O1g00ULS1Zg00UlS1[f9O1Q1Vf9O1O2O2Q1Wg00WJS1\f;f9O2O5Q1XQ19Q1:Q1DQ1EQ1FO1f:O3f9O2g00XiS1]Q1Eg00YFS1^Q1FO1O1S1_Q1UQ1Eg00YkS1`Q1`Q1`Q1FO1O1S1aO1S1bO1S1cQ1Hf9O1O2O2O2O3g00ZPf<f;f:f9f8f7f1O7Q13f<f;f9O3f9Q12f=f<O2f9Q13f>f=f<O3Q15Q15g00[jS1dQ1EQ1FO1Q17f?O1O2Q1dQ17f?O1Q1cO2O2Q15Q1IQ1Jg00\FS1ef?O1Q1UQ1]Q1_Q17f?O1O2Q1EQ1FO1O2O3Q15Q15Q1dQ1EQ1FO1g00]dS1ff?O1O2Q1dQ1ff?O1Q1cO2O2Q15g00_AS1gQ1IQ1Jf>Q1ff?O1O1g00_ZS1hO3O1Q15Q1JQ15Q1GQ1ff@O1f0O2Q1df0Q1cO2S1iO2Q1IQ1Jf@f1O1Q1hO3pB1000i201lpB1120Q15Q1JQ15Q1dQ1EQ1FO1f0O2S1jQ1iO2S1kQ1dQ1hf@f1O1O2pB1000pB1120Q15Q1dQ1hg00`8S1lf?O1O2Q15Q1JQ15Q1dQ1hf0O2S1mQ1Gf0Q1lf@O1O2O2Q15Q1dQ1hg00aWS1nfAf1O2S1oO2Q1dQ1oQ1cO2O2pB1000i211ipB1121Q15Q1IQ10f>g00c5S1pQ1nf?O1Q1lf?O1O2O3Q15Q1IQ10g00dJS1qf?O1g00ehS1rQ1nf?O1Q1lf?O1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1f>O3S1sQ1]Q1_Q1cO2S1tO2Q15g00g>S1uQ1IQ1JQ1sQ1tO3Q15Q1IQ1JQ1ff?O1Q1EQ1FO1O3Q1IQ1JQ1sQ1]Q1_Q1EQ1^Q1aO1O1S1vO2S1wO3O2O2Q1dQ17f?O1Q1ff?O1O2O2O2O2O2O2O2O2O2O2O2O2Q14f@f?f=O3f;Q15Q1dQ1EQ1FO1Q17fAO1O2Q1dQ17fAO1Q1cO2O2Q15Q1IQ1JQ1efBO1Q1UQ1]Q1_Q17fBO1O2Q1EQ1FO1O2O3Q15Q15Q1dQ1EQ1FO1Q1ffBO1O2Q1dQ1ffBO1Q1cO2O2Q15Q1gQ1IQ1JfAQ1ffBO1O1Q1hO3O1Q15Q1JQ15Q1GQ1ffCO1f0O2Q1iO2Q1IQ1JfCf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfCf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfBO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfCO1O2O2Q15Q1dQ1hQ1nfDf1O2S1xO2Q1dQ1xQ1cO2O2pB1000pB1121Q15Q1IQ10fAQ1pQ1nfBO1Q1lfBO1O2O3Q15Q1IQ10Q1qfBO1Q1rQ1nfBO1Q1lfBO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fAO3S1yQ1tO2Q15Q1uQ1IQ1JQ1yQ1tO3Q15Q1IQ1JQ1ffBO1Q1EQ1FO1O3Q1IQ1JQ1yQ1wO3O2O2Q1dQ17fBO1Q1ffBO1O2O2O2O2O2O2O2O2O2O2O2O2Q15Q1IQ1JQ1efCO1Q1UQ1]Q1_Q17fCO1O2Q1EQ1FO1O2O3Q15Q15Q1dQ1EQ1FO1Q1ffCO1O2Q1dQ1ffCO1Q1cO2O2Q15Q1gQ1IQ1JfBQ1ffCO1O1Q1hO3O1Q15Q1JQ15Q1GQ1ffDO1f0O2Q1iO2Q1IQ1JfDf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfDf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfCO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfDO1O2O2Q15Q1dQ1hQ1nfEf1O2S1zO2Q1dQ1zQ1cO2O2pB1000pB1121Q15Q1IQ10fBQ1pQ1nfCO1Q1lfCO1O2O3Q15Q1IQ10Q1qfCO1Q1rQ1nfCO1Q1lfCO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fBO3S1{Q1tO2Q15Q1uQ1IQ1JQ1{Q1tO3Q15Q1IQ1JQ1ffCO1Q1EQ1FO1O3Q1IQ1JQ1{Q1wO3O2O2Q1dQ17fCO1Q1ffCO1O2O2O2O2O2O2O2O2O2O2O2Q14fDfCfAO3f0Q1IQ1JQ1efEO1Q1UQ1]Q1_Q17fEO1O2Q1EQ1FO1O2O3Q15Q15Q1dQ1EQ1FO1Q1ffFO1O2Q1dQ1ffFO1Q1cO2O2Q15Q1gQ1IQ1JfEQ1ffFO1O1Q1hO3O1Q15Q1JQ15Q1GQ1ffGO1f0O2Q1iO2Q1IQ1JfGf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfGf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfFO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfGO1O2O2Q15Q1dQ1hQ1nfHf1O2S1|O2Q1dQ1|Q1cO2O2pB1000pB1121Q15Q1IQ10fEQ1pQ1nfFO1Q1lfFO1O2O3Q15Q1IQ10Q1qfFO1Q1rQ1nfFO1Q1lfFO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fEO3S1}Q1tO2Q15Q1uQ1IQ1JQ1}Q1tO3Q15Q1IQ1JQ1ffFO1Q1EQ1FO1O3Q1IQ1JQ1}Q1wO3O2O2Q1dQ17fFO1Q1ffFO1O2O2O2O2O2O2O2O2O2O2O2Q15Q15Q1dQ1EQ1FO1Q1ffGO1O2Q1dQ1ffGO1Q1cO2O2Q15Q1gQ1IQ1JfFQ1ffGO1O1Q1hO3O1Q15Q1JQ15Q1GQ1ffHO1f0O2Q1iO2Q1IQ1JfHf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfHf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfGO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfHO1O2O2Q15Q1dQ1hQ1nfIf1O2S1~O2Q1dQ1~Q1cO2O2pB1000pB1121Q15Q1IQ10fFQ1pQ1nfGO1Q1lfGO1O2O3Q15Q1IQ10Q1qfGO1Q1rQ1nfGO1Q1lfGO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fFO3S20Q1tO2Q15Q1uQ1IQ1JQ20Q1tO3Q15Q1IQ1JQ1ffGO1Q1EQ1FO1O3Q1IQ1JQ20Q1wO3O2O2Q1dQ17fGO1Q1ffGO1O2O2O2O2O2O2O2O2O2O2Q14fHfGfEO3f0Q15Q1dQ1EQ1FO1Q1ffIO1O2Q1dQ1ffIO1Q1cO2O2Q15Q1gQ1IQ1JfIQ1ffJO1O1Q1hO3O1Q15Q1JQ15Q1GQ1ffKO1f0O2Q1iO2Q1IQ1JfKf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfKf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfJO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfKO1O2O2Q15Q1dQ1hQ1nfLf1O2S21O2Q1dQ21Q1cO2O2pB1000pB1121Q15Q1IQ10fIQ1pQ1nfJO1Q1lfJO1O2O3Q15Q1IQ10Q1qfJO1Q1rQ1nfJO1Q1lfJO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fIO3S22Q1tO2Q15Q1uQ1IQ1JQ22Q1tO3Q15Q1IQ1JQ1ffJO1Q1EQ1FO1O3Q1IQ1JQ22Q1wO3O2O2Q1dQ17fJO1Q1ffJO1O2O2O2O2O2O2O2O2O2O2Q15Q1gQ1IQ1JfJQ1ffKO1O1Q1hO3O1Q15Q1JQ15Q1GQ1ffLO1f0O2Q1iO2Q1IQ1JfLf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfLf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfKO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfLO1O2O2Q15Q1dQ1hQ1nfMf1O2S23O2Q1dQ23Q1cO2O2pB1000pB1121Q15Q1IQ10fJQ1pQ1nfKO1Q1lfKO1O2O3Q15Q1IQ10Q1qfKO1Q1rQ1nfKO1Q1lfKO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fJO3S24Q1tO2Q15Q1uQ1IQ1JQ24Q1tO3Q15Q1IQ1JQ1ffKO1Q1EQ1FO1O3Q1IQ1JQ24Q1wO3O2O2Q1dQ17fKO1Q1ffKO1O2O2O2O2O2O2O2O2O2Q14fLfKfIO3f0Q1gQ1IQ1JfLQ1ffMO1O1Q1hO3O1Q15Q1JQ15Q1GQ1ffOO1f0O2Q1iO2Q1IQ1JfOf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfOf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfNO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfOO1O2O2Q15Q1dQ1hQ1nfPf1O2S25O2Q1dQ25Q1cO2O2pB1000pB1121Q15Q1IQ10fMQ1pQ1nfNO1Q1lfNO1O2O3Q15Q1IQ10Q1qfNO1Q1rQ1nfNO1Q1lfNO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fMO3S26Q1tO2Q15Q1uQ1IQ1JQ26Q1tO3Q15Q1IQ1JQ1ffNO1Q1EQ1FO1O3Q1IQ1JQ26Q1wO3O2O2Q1dQ17fNO1Q1ffNO1O2O2O2O2O2O2O2O2O2Q15Q1JQ15Q1GQ1ffPO1f0O2Q1iO2Q1IQ1JfPf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfPf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfOO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfPO1O2O2Q15Q1dQ1hQ1nfQf1O2S27O2Q1dQ27Q1cO2O2pB1000pB1121Q15Q1IQ10fNQ1pQ1nfOO1Q1lfOO1O2O3Q15Q1IQ10Q1qfOO1Q1rQ1nfOO1Q1lfOO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fNO3S28Q1tO2Q15Q1uQ1IQ1JQ28Q1tO3Q15Q1IQ1JQ1ffOO1Q1EQ1FO1O3Q1IQ1JQ28Q1wO3O2O2Q1dQ17fOO1Q1ffOO1O2O2O2O2O2O2O2O2Q14fPfOfMO3f0Q1JQ15Q1GQ1ffRO1f0O2Q1iO2Q1IQ1JfRf1O1Q1hO3pB1000pB1120Q15Q1JQ1kQ1dQ1hfSf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfRO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfSO1O2O2Q15Q1dQ1hQ1nfTf1O2S29O2Q1dQ29Q1cO2O2pB1000pB1121Q15Q1IQ10fQQ1pQ1nfRO1Q1lfRO1O2O3Q15Q1IQ10Q1qfRO1Q1rQ1nfRO1Q1lfRO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fQO3S2:Q1tO2Q15Q1uQ1IQ1JQ2:Q1tO3Q15Q1IQ1JQ1ffRO1Q1EQ1FO1O3Q1IQ1JQ2:Q1wO3O2O2Q1dQ17fRO1Q1ffRO1O2O2O2O2O2O2O2O2Q15Q1JQ1kQ1dQ1hfTf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfSO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfTO1O2O2Q15Q1dQ1hQ1nfUf1O2S2;O2Q1dQ2;Q1cO2O2pB1000pB1121Q15Q1IQ10fRQ1pQ1nfSO1Q1lfSO1O2O3Q15Q1IQ10Q1qfSO1Q1rQ1nfSO1Q1lfSO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fRO3S2<Q1tO2Q15Q1uQ1IQ1JQ2<Q1tO3Q15Q1IQ1JQ1ffSO1Q1EQ1FO1O3Q1IQ1JQ2<Q1wO3O2O2Q1dQ17fSO1Q1ffSO1O2O2O2O2O2O2O2Q14fTfSfQO3f0Q1JQ1kQ1dQ1hfVf1O1O2pB1000pB1120Q15Q1dQ1hQ1lfVO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfWO1O2O2Q15Q1dQ1hQ1nfXf1O2S2=O2Q1dQ2=Q1cO2O2pB1000pB1121Q15Q1IQ10fUQ1pQ1nfVO1Q1lfVO1O2O3Q15Q1IQ10Q1qfVO1Q1rQ1nfVO1Q1lfVO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fUO3S2>Q1tO2Q15Q1uQ1IQ1JQ2>Q1tO3Q15Q1IQ1JQ1ffVO1Q1EQ1FO1O3Q1IQ1JQ2>Q1wO3O2O2Q1dQ17fVO1Q1ffVO1O2O2O2O2O2O2O2Q15Q1dQ1hQ1lfWO1O2Q15Q1JQ15Q1mQ1Gf0Q1lfXO1O2O2Q15Q1dQ1hQ1nfYf1O2S2?O2Q1dQ2?Q1cO2O2pB1000pB1121Q15Q1IQ10fVQ1pQ1nfWO1Q1lfWO1O2O3Q15Q1IQ10Q1qfWO1Q1rQ1nfWO1Q1lfWO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fVO3S2@Q1tO2Q15Q1uQ1IQ1JQ2@Q1tO3Q15Q1IQ1JQ1ffWO1Q1EQ1FO1O3Q1IQ1JQ2@Q1wO3O2O2Q1dQ17fWO1Q1ffWO1O2O2O2O2O2O2Q14fXfWfUO3f0Q1dQ1hQ1lfYO1O2Q15Q1JQ15Q1mQ1Gf0Q1lf[O1O2O2Q15Q1dQ1hQ1nf\f1O2S2AO2Q1dQ2AQ1cO2O2pB1000pB1121Q15Q1IQ10fYQ1pQ1nfZO1Q1lfZO1O2O3Q15Q1IQ10Q1qfZO1Q1rQ1nfZO1Q1lfZO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fYO3S2BQ1tO2Q15Q1uQ1IQ1JQ2BQ1tO3Q15Q1IQ1JQ1ffZO1Q1EQ1FO1O3Q1IQ1JQ2BQ1wO3O2O2Q1dQ17fZO1Q1ffZO1O2O2O2O2O2O2Q15Q1JQ15Q1mQ1Gf0Q1lf\O1O2O2Q15Q1dQ1hQ1nf]f1O2S2CO2Q1dQ2CQ1cO2O2pB1000pB1121Q15Q1IQ10fZQ1pQ1nf[O1Q1lf[O1O2O3Q15Q1IQ10Q1qf[O1Q1rQ1nf[O1Q1lf[O1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fZO3S2DQ1tO2Q15Q1uQ1IQ1JQ2DQ1tO3Q15Q1IQ1JQ1ff[O1Q1EQ1FO1O3Q1IQ1JQ2DQ1wO3O2O2Q1dQ17f[O1Q1ff[O1O2O2O2O2O2Q14f\f[fYO3f0Q1JQ15Q1mQ1Gf0Q1lf^O1O2O2Q15Q1dQ1hQ1nf_f1O2S2EO2Q1dQ2EQ1cO2O2pB1000pB1121Q15Q1IQ10f]Q1pQ1nf^O1Q1lf^O1O2O3Q15Q1IQ10Q1qf^O1Q1rQ1nf^O1Q1lf^O1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1f]O3S2FQ1tO2Q15Q1uQ1IQ1JQ2FQ1tO3Q15Q1IQ1JQ1ff^O1Q1EQ1FO1O3Q1IQ1JQ2FQ1wO3O2O2Q1dQ17f^O1Q1ff^O1O2O2O2O2O2Q15Q1IQ10f^Q1pQ1nf_O1Q1lf_O1O2O3Q15Q1IQ10Q1qf_O1Q1rQ1nf_O1Q1lf_O1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1f^O3S2GQ1tO2Q15Q1uQ1IQ1JQ2GQ1tO3Q15Q1IQ1JQ1ff_O1Q1EQ1FO1O3Q1IQ1JQ2GQ1wO3O2O2Q1dQ17f_O1Q1ff_O1O2O2O2O2Q14f`f_f]O3f0Q1IQ10f`Q1pQ1nfaO1Q1lfaO1O2O3Q15Q1IQ10Q1qfbO1Q1rQ1nfbO1Q1lfbO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1faO3S2HQ1tO2Q15Q1uQ1IQ1JQ2HQ1tO3Q15Q1IQ1JQ1ffbO1Q1EQ1FO1O3Q1IQ1JQ2HQ1wO3O2O2Q1dQ17fbO1Q1ffbO1O2O2O2O2Q15Q1IQ10Q1qfcO1Q1rQ1nfcO1Q1lfcO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1fbO3S2IQ1tO2Q15Q1uQ1IQ1JQ2IQ1tO3Q15Q1IQ1JQ1ffcO1Q1EQ1FO1O3Q1IQ1JQ2IQ1wO3O2O2Q1dQ17fcO1Q1ffcO1O2O2O2Q14fdfcfaO3f0Q1IQ10Q1qfeO1Q1rQ1nfeO1Q1lfeO1O2O3Q15Q1dQ1:Q1DQ1EQ1FO1feO3S2JQ1tO2Q15Q1uQ1IQ1JQ2JQ1tO3Q15Q1IQ1JQ1fffO1Q1EQ1FO1O3Q1IQ1JQ2JQ1wO3O2O2Q1dQ17ffO1Q1fffO1O2O2O2Q15Q1dQ1:Q1DQ1EQ1FO1ffO3S2KQ1tO2Q15Q1uQ1IQ1JQ2KQ1tO3Q15Q1IQ1JQ1ffgO1Q1EQ1FO1O3Q1IQ1JQ2KQ1wO3O2O2Q1dQ17fgO1Q1ffgO1O2O2Q14fhfgfeO3f0Q1dQ1:Q1DQ1EQ1FO1fhO3Q1tO2Q15Q1uQ1IQ1JQ1:Q1DQ1EQ1FO1fiO3S2LQ1tO3Q15Q1IQ1JQ1ffjO1Q1EQ1FO1O3Q1IQ1JQ2LQ1wO3O2O2Q1dQ17fjO1Q1ffjO1O2O2Q15Q1uQ1IQ1JQ1:Q1DQ1EQ1FO1fjO3S2MQ1tO3Q15Q1IQ1JQ1ffkO1Q1EQ1FO1O3Q1IQ1JQ2MQ1wO3O2O2Q1dQ17fkO1Q1ffkO1O2Q14flfkfiO3f0Q1uQ1IQ1JQ1:Q1DQ1EQ1FO1flO3S2NQ1tO3Q15Q1IQ1JQ1ffmO1Q1EQ1FO1O3Q1IQ1JQ2NQ1wO3O2O2Q1dQ17fnO1Q1ffnO1O2Q15Q15Q1dQ1EQ1FO1Q1HfmO1O2Q1dQ1HfmO1Q1cO2O2Q15Q15Q1dQ1hQ1[fmO1O2Q1GQ1[fmO1Q1]Q1_Q1HfmO1O2O2O2Q15Q1dg00gXS2OfnQ1HfmO1O2S2Pg00hnS2QfmO1O2Q15Q1GQ2QfmO1Q1XQ2PfnQ1HfmO1O1O2O2Q15Q1JQ1kQ1IQ1Jg00jKS2Rfof1O2g00kjS2SQ1Jg00lJS2Tf1Q1HfoO1O2Q1hQ2SQ1Jg00lgS2Uf1Q1HfoO1O2Q1UQ1XQ2OfpQ1HfoO1O2fpQ1HfoO1O1O2Q2QfoO1O2fpf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1fnO3fmO2S2Vg00mDS2Wg00maS2XQ1QQ1HfmO1O1Q1[fmO1O2Q1]Q1_Q1UQ1cQ1HfmO1O2O2O2O3Q15g00o0S2YQ17foO1Q18fmO1Q2VO3Q1uQ15Q1IQ1JQ1VfmO1Q1hO3Q15Q1IQ1JQ1TfmO1Q17foO1O3Q15Q1IQ1JQ1YfmO1Q1hO3Q15Q1IQ1JQ1LfmO1Q1EQ1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1`Q1bO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S2ZO3Q1dQ1HfmO1Q17foO1O2O2O2O2O2Q15Q1IQ1JQ1VfmO1Q17foO1O3Q15Q1GQ17foO1Q1HfmO1O2Q15Q1dQ1]Q1_Q17foO1O2S2[Q1YfmO1O2Q15Q1IQ1JQ1LfmO1g010ES2\Q1[fmO1Q2[O2O3Q15Q1dQ1EQ1FO1Q1KQ18fmQ1LfmO1O2O1S2]O2Q1dQ2]Q17foO1O2O2O2O2O2O2O2O2O2O2O2O2O2Q14fpfofmO3fjQ15Q1dQ1EQ1FO1Q1HfoO1O2Q1dQ1HfoO1Q1cO2O2Q15Q15Q1dQ1hQ1[fpO1O2Q1GQ1[fpO1Q1]Q1_Q1HfpO1O2O2O2Q15Q1dQ2OfqQ1HfpO1O2S2^Q2QfpO1O2Q15Q1GQ2QfpO1Q1XQ2^fqQ1HfpO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rfrf1O2Q2SQ1JQ2Tf1Q1HfrO1O2Q1hQ2SQ1JQ2Uf1Q1HfrO1O2Q1UQ1XQ2OfsQ1HfrO1O2fsQ1HfrO1O1O2Q2QfrO1O2fsf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1fqO3fpO2S2_Q2WQ2XQ1QQ1HfpO1O1Q1[fpO1O2Q1]Q1_Q1UQ1cQ1HfpO1O2O2O2O3Q15Q2YQ17frO1Q18fpO1Q2_O3Q1uQ15Q1IQ1JQ1VfpO1Q1hO3Q15Q1IQ1JQ1TfpO1Q17frO1O3Q15Q1IQ1JQ1YfpO1Q1hO3Q15Q1IQ1JQ1LfpO1Q2ZO3Q1dQ1HfpO1Q17frO1O2O2O2O2O2Q15Q1IQ1JQ1VfpO1Q17frO1O3Q15Q1GQ17frO1Q1HfpO1O2Q15Q1dQ1]Q1_Q17frO1O2S2`Q1YfpO1O2Q15Q1IQ1JQ1LfpO1Q2\Q1[fpO1Q2`O2O3Q15Q1dQ1EQ1FO1Q1KQ18fpQ1LfpO1O2O1S2aO2Q1dQ2aQ17frO1O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q15Q1dQ1hQ1[fqO1O2Q1GQ1[fqO1Q1]Q1_Q1HfqO1O2O2O2Q15Q1dQ2OfrQ1HfqO1O2S2bQ2QfqO1O2Q15Q1GQ2QfqO1Q1XQ2bfrQ1HfqO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rfsf1O2Q2SQ1JQ2Tf1Q1HfsO1O2Q1hQ2SQ1JQ2Uf1Q1HfsO1O2Q1UQ1XQ2OftQ1HfsO1O2ftQ1HfsO1O1O2Q2QfsO1O2ftf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1frO3fqO2S2cQ2WQ2XQ1QQ1HfqO1O1Q1[fqO1O2Q1]Q1_Q1UQ1cQ1HfqO1O2O2O2O3Q15Q2YQ17fsO1Q18fqO1Q2cO3Q1uQ15Q1IQ1JQ1VfqO1Q1hO3Q15Q1IQ1JQ1TfqO1Q17fsO1O3Q15Q1IQ1JQ1YfqO1Q1hO3Q15Q1IQ1JQ1LfqO1Q2ZO3Q1dQ1HfqO1Q17fsO1O2O2O2O2O2Q15Q1IQ1JQ1VfqO1Q17fsO1O3Q15Q1GQ17fsO1Q1HfqO1O2Q15Q1dQ1]Q1_Q17fsO1O2S2dQ1YfqO1O2Q15Q1IQ1JQ1LfqO1Q2\Q1[fqO1Q2dO2O3Q15Q1dQ1EQ1FO1Q1KQ18fqQ1LfqO1O2O1S2eO2Q1dQ2eQ17fsO1O2O2O2O2O2O2O2O2O2O2O2O2Q14ftfsfqO3f0Q15Q1dQ1hQ1[fsO1O2Q1GQ1[fsO1Q1]Q1_Q1HfsO1O2O2O2Q15Q1dQ2OfuQ1HftO1O2S2fQ2QftO1O2Q15Q1GQ2QftO1Q1XQ2ffuQ1HftO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rfvf1O2Q2SQ1JQ2Tf1Q1HfvO1O2Q1hQ2SQ1JQ2Uf1Q1HfvO1O2Q1UQ1XQ2OfwQ1HfvO1O2fwQ1HfvO1O1O2Q2QfvO1O2fwf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1fuO3ftO2S2gQ2WQ2XQ1QQ1HftO1O1Q1[ftO1O2Q1]Q1_Q1UQ1cQ1HftO1O2O2O2O3Q15Q2YQ17fvO1Q18ftO1Q2gO3Q1uQ15Q1IQ1JQ1VftO1Q1hO3Q15Q1IQ1JQ1TftO1Q17fvO1O3Q15Q1IQ1JQ1YftO1Q1hO3Q15Q1IQ1JQ1LftO1Q2ZO3Q1dQ1HftO1Q17fvO1O2O2O2O2O2Q15Q1IQ1JQ1VftO1Q17fvO1O3Q15Q1GQ17fvO1Q1HftO1O2Q15Q1dQ1]Q1_Q17fvO1O2S2hQ1YftO1O2Q15Q1IQ1JQ1LftO1Q2\Q1[ftO1Q2hO2O3Q15Q1dQ1EQ1FO1Q1KQ18ftQ1LftO1O2O1S2iO2Q1dQ2iQ17fvO1O2O2O2O2O2O2O2O2O2O2O2O2Q15Q1dQ2OfvQ1HfuO1O2S2jQ2QfuO1O2Q15Q1GQ2QfuO1Q1XQ2jfvQ1HfuO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rfwf1O2Q2SQ1JQ2Tf1Q1HfwO1O2Q1hQ2SQ1JQ2Uf1Q1HfwO1O2Q1UQ1XQ2OfxQ1HfwO1O2S2kfxQ1HfwO1O1O2Q2QfwO1O2fxf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1fvO3fuO2S2lQ2WQ2XQ1QQ1HfuO1O1Q1[fuO1O2Q1]Q1_Q1UQ1cQ1HfuO1O2O2O2O3Q15Q2YQ17fwO1Q18fuO1Q2lO3Q1uQ15Q1IQ1JQ1VfuO1Q1hO3Q15Q1IQ1JQ1TfuO1Q17fwO1O3Q15Q1IQ1JQ1YfuO1Q1hO3Q15Q1IQ1JQ1LfuO1Q2ZO3Q1dQ1HfuO1Q17fwO1O2O2O2O2O2Q15Q1IQ1JQ1VfuO1Q17fwO1O3Q15Q1GQ17fwO1Q1HfuO1O2Q15Q1dQ1]Q1_Q17fwO1O2S2mQ1YfuO1O2Q15Q1IQ1JQ1LfuO1Q2\Q1[fuO1Q2mO2O3Q15Q1dQ1EQ1FO1Q1KQ18fuQ1LfuO1O2O1S2nO2Q1dQ2nQ17fwO1O2O2O2O2O2O2O2O2O2O2O2Q14fxfwfuO3f0Q1dQ2kQ2QfwO1O2Q15Q1GQ2QfxO1Q1XQ2OfyQ1HfxO1O2fyQ1HfxO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rfzf1O2Q2SQ1JQ2Tf1Q1HfzO1O2Q1hQ2SQ1JQ2Uf1Q1HfzO1O2Q1UQ1XQ2Of{Q1HfzO1O2f{Q1HfzO1O1O2Q2QfzO1O2f{f1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1fyO3fxO2S2oQ2WQ2XQ1QQ1HfxO1O1Q1[fxO1O2Q1]Q1_Q1UQ1cQ1HfxO1O2O2O2O3Q15Q2YQ17fzO1Q18fxO1Q2oO3Q1uQ15Q1IQ1JQ1VfxO1Q1hO3Q15Q1IQ1JQ1TfxO1Q17fzO1O3Q15Q1IQ1JQ1YfxO1Q1hO3Q15Q1IQ1JQ1LfxO1Q2ZO3Q1dQ1HfxO1Q17fzO1O2O2O2O2O2Q15Q1IQ1JQ1VfxO1Q17fzO1O3Q15Q1GQ17fzO1Q1HfxO1O2Q15Q1dQ1]Q1_Q17fzO1O2S2pQ1YfxO1O2Q15Q1IQ1JQ1LfxO1Q2\Q1[fxO1Q2pO2O3Q15Q1dQ1EQ1FO1Q1KQ18fxQ1LfxO1O2O1S2qO2Q1dQ2qQ17fzO1O2O2O2O2O2O2O2O2O2O2O2Q15Q1GQ2QfyO1Q1XQ2OfzQ1HfyO1O2fzQ1HfyO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rf{f1O2Q2SQ1JQ2Tf1Q1Hf{O1O2Q1hQ2SQ1JQ2Uf1Q1Hf{O1O2Q1UQ1XQ2Of|Q1Hf{O1O2f|Q1Hf{O1O1O2S2rQ2Qf{O1O2f|f1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1fzO3fyO2S2sQ2WQ2XQ1QQ1HfyO1O1Q1[fyO1O2Q1]Q1_Q1UQ1cQ1HfyO1O2O2O2O3Q15Q2YQ17f{O1Q18fyO1Q2sO3Q1uQ15Q1IQ1JQ1VfyO1Q1hO3Q15Q1IQ1JQ1TfyO1Q17f{O1O3Q15Q1IQ1JQ1YfyO1Q1hO3Q15Q1IQ1JQ1LfyO1Q2ZO3Q1dQ1HfyO1Q17f{O1O2O2O2O2O2Q15Q1IQ1JQ1VfyO1Q17f{O1O3Q15Q1GQ17f{O1Q1HfyO1O2Q15Q1dQ1]Q1_Q17f{O1O2S2tQ1YfyO1O2Q15Q1IQ1JQ1LfyO1Q2\Q1[fyO1Q2tO2O3Q15Q1dQ1EQ1FO1Q1KQ18fyQ1LfyO1O2O1S2uO2Q1dQ2uQ17f{O1O2O2O2O2O2O2O2O2O2O2Q14f|f{fyO3f0Q1GQ2Qf{O1Q2rO2Q15Q1JQ1kQ1IQ1JQ2Rf~f1O2Q2SQ1JQ2Tf1Q1Hf~O1O2Q1hQ2SQ1JQ2Uf1Q1Hf~O1O2Q1UQ1XQ2Op+01@Q1Hf~O1O2p+01@Q1Hf~O1O1O2Q2Qf~O1O2p+01@f1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1f}O3f|O2S2vQ2WQ2XQ1QQ1Hf|O1O1Q1[f|O1O2Q1]Q1_Q1UQ1cQ1Hf|O1O2O2O2O3Q15Q2YQ17f~O1Q18f|O1Q2vO3Q1uQ15Q1IQ1JQ1Vf|O1Q1hO3Q15Q1IQ1JQ1Tf|O1Q17f~O1O3Q15Q1IQ1JQ1Yf|O1Q1hO3Q15Q1IQ1JQ1Lf|O1Q2ZO3Q1dQ1Hf|O1Q17f~O1O2O2O2O2O2Q15Q1IQ1JQ1Vf|O1Q17f~O1O3Q15Q1GQ17f~O1Q1Hf|O1O2Q15Q1dQ1]Q1_Q17f~O1O2S2wQ1Yf|O1O2Q15Q1IQ1JQ1Lf|O1Q2\Q1[f|O1Q2wO2O3Q15Q1dQ1EQ1FO1Q1KQ18f|Q1Lf|O1O2O1S2xO2Q1dQ2xQ17f~O1O2O2O2O2O2O2O2O2O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01@f1O2Q2SQ1JQ2Tf1Q1Hp+01@O1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01@O1O2Q1UQ1XQ2Op+01AQ1Hp+01@O1O2p+01AQ1Hp+01@O1O1O2Q2Qp+01@O1O2p+01Af1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1f~O3f}O2S2yQ2WQ2XQ1QQ1Hf}O1O1Q1[f}O1O2Q1]Q1_Q1UQ1cQ1Hf}O1O2O2O2O3Q15Q2YQ17p+01@O1Q18f}O1Q2yO3Q1uQ15Q1IQ1JQ1Vf}O1Q1hO3Q15Q1IQ1JQ1Tf}O1Q17p+01@O1O3Q15Q1IQ1JQ1Yf}O1Q1hO3Q15Q1IQ1JQ1Lf}O1Q2ZO3Q1dQ1Hf}O1Q17p+01@O1O2O2O2O2O2Q15Q1IQ1JQ1Vf}O1Q17p+01@O1O3Q15Q1GQ17p+01@O1Q1Hf}O1O2Q15Q1dQ1]Q1_Q17p+01@O1O2S2zQ1Yf}O1O2Q15Q1IQ1JQ1Lf}O1Q2\Q1[f}O1Q2zO2O3Q15Q1dQ1EQ1FO1Q1KQ18f}Q1Lf}O1O2O1S2{O2Q1dQ2{Q17p+01@O1O2O2O2O2O2O2O2O2O2Q14p+01Ap+01@f}O3f0Q1JQ1kQ1IQ1JQ2Rp+01Bf1O2Q2SQ1JQ2Tf1Q1Hp+01BO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01BO1O2Q1UQ1XQ2Op+01CQ1Hp+01BO1O2p+01CQ1Hp+01BO1O1O2Q2Qp+01BO1O2p+01Cf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01BO3p+01AO2S2|Q2WQ2XQ1QQ1Hp+01AO1O1Q1[p+01AO1O2Q1]Q1_Q1UQ1cQ1Hp+01AO1O2O2O2O3Q15Q2YQ17p+01CO1Q18p+01AO1Q2|O3Q1uQ15Q1IQ1JQ1Vp+01AO1Q1hO3Q15Q1IQ1JQ1Tp+01AO1Q17p+01CO1O3Q15Q1IQ1JQ1Yp+01AO1Q1hO3Q15Q1IQ1JQ1Lp+01AO1Q2ZO3Q1dQ1Hp+01AO1Q17p+01CO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01AO1Q17p+01CO1O3Q15Q1GQ17p+01CO1Q1Hp+01AO1O2Q15Q1dQ1]Q1_Q17p+01CO1O2S2}Q1Yp+01AO1O2Q15Q1IQ1JQ1Lp+01AO1Q2\Q1[p+01AO1Q2}O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01AQ1Lp+01AO1O2O1S2~O2Q1dQ2~Q17p+01CO1O2O2O2O2O2O2O2O2O2Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01CO3p+01BO2S30Q2WQ2XQ1QQ1Hp+01BO1O1Q1[p+01BO1O2Q1]Q1_Q1UQ1cQ1Hp+01BO1O2O2O2O3Q15Q2YQ17p+01DO1Q18p+01BO1Q30O3Q1uQ15Q1IQ1JQ1Vp+01BO1Q1hO3Q15Q1IQ1JQ1Tp+01BO1Q17p+01DO1O3Q15Q1IQ1JQ1Yp+01BO1Q1hO3Q15Q1IQ1JQ1Lp+01BO1Q2ZO3Q1dQ1Hp+01BO1Q17p+01DO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01BO1Q17p+01DO1O3Q15Q1GQ17p+01DO1Q1Hp+01BO1O2Q15Q1dQ1]Q1_Q17p+01DO1O2S31Q1Yp+01BO1O2Q15Q1IQ1JQ1Lp+01BO1Q2\Q1[p+01BO1Q31O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01BQ1Lp+01BO1O2O1S32O2Q1dQ32Q17p+01DO1O2O2O2O2O2O2O2O2Q14p+01Ep+01Dp+01BO3f0Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01EO3p+01DO2Q2WQ2XQ1QQ1Hp+01DO1O1Q1[p+01DO1O2Q1]Q1_Q1UQ1cQ1Hp+01DO1O2O2O2O3Q15Q2YQ17p+01GO1Q18p+01EO1Q19Q1:Q1DQ1EQ1FO1p+01FO3p+01EO2O3Q1uQ15Q1IQ1JQ1Vp+01EO1Q1hO3Q15Q1IQ1JQ1Tp+01EO1Q17p+01GO1O3Q15Q1IQ1JQ1Yp+01EO1Q1hO3Q15Q1IQ1JQ1Lp+01EO1Q2ZO3Q1dQ1Hp+01EO1Q17p+01GO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01EO1Q17p+01GO1O3Q15Q1GQ17p+01GO1Q1Hp+01EO1O2Q15Q1dQ1]Q1_Q17p+01GO1O2S33Q1Yp+01EO1O2Q15Q1IQ1JQ1Lp+01EO1Q2\Q1[p+01EO1Q33O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01EQ1Lp+01EO1O2O1S34O2Q1dQ34Q17p+01GO1O2O2O2O2O2O2O2O2Q15Q2YQ17p+01HO1Q18p+01FO1Q19Q1:Q1DQ1EQ1FO1p+01GO3p+01FO2O3Q1uQ15Q1IQ1JQ1Vp+01FO1Q1hO3Q15Q1IQ1JQ1Tp+01FO1Q17p+01HO1O3Q15Q1IQ1JQ1Yp+01FO1Q1hO3Q15Q1IQ1JQ1Lp+01FO1Q2ZO3Q1dQ1Hp+01FO1Q17p+01HO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01FO1Q17p+01HO1O3Q15Q1GQ17p+01HO1Q1Hp+01FO1O2Q15Q1dQ1]Q1_Q17p+01HO1O2S35Q1Yp+01FO1O2Q15Q1IQ1JQ1Lp+01FO1Q2\Q1[p+01FO1Q35O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01FQ1Lp+01FO1O2O1S36O2Q1dQ36Q17p+01HO1O2O2O2O2O2O2O2Q14p+01Ip+01Hp+01FO3f0Q2YQ17p+01JO1Q18p+01HO1Q19Q1:Q1DQ1EQ1FO1p+01IO3p+01HO2O3Q1uQ15Q1IQ1JQ1Vp+01IO1Q1hO3Q15Q1IQ1JQ1Tp+01IO1Q17p+01KO1O3Q15Q1IQ1JQ1Yp+01IO1Q1hO3Q15Q1IQ1JQ1Lp+01IO1Q2ZO3Q1dQ1Hp+01IO1Q17p+01KO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01IO1Q17p+01KO1O3Q15Q1GQ17p+01KO1Q1Hp+01IO1O2Q15Q1dQ1]Q1_Q17p+01KO1O2S37Q1Yp+01IO1O2Q15Q1IQ1JQ1Lp+01IO1Q2\Q1[p+01IO1Q37O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01IQ1Lp+01IO1O2O1S38O2Q1dQ38Q17p+01KO1O2O2O2O2O2O2O2g010eQ1:Q1DQ1EQ1FO1p+01KO3S39p+01Lp+01Jp+01Ig012JS3:Q1_Q1Hp+01JO1O2Q1GQ1hQ1_O2S3;Q1dQ1hQ1Hp+01KO1O2Q1GQ1hQ1]Q1_Q1Hp+01LO1O2O2pB1000pB1000Q1dQ1hQ1_O2S3<g0132S3=g013NS3>Q1_Q1Hp+01MO1f1O3pB0000i222HapB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+01MO1O2O2pB1000pB1122Q3:Q1_Q1cO2S3?Q3;Q1dQ1hQ1cO2Q1GQ1hQ1tO2pB1000pB1000S3@Q3<Q3=Q3>Q1_Q1cf1O3pB0000pB0122S3AQ3<Q3=Q1dQ1hQ1tO2pB1000pB1122S3BQ3:Q1_Q1vO2S3CQ3;Q1dQ1hQ1vO2Q1GQ1hQ1wO2pB1000pB1000S3DQ3<Q3=Q3>Q1_Q1vf1O3pB0000pB0122S3EQ3<Q3=Q1dQ1hQ1wO2pB1000pB1122S3FQ3:Q1_Q1UQ1cQ1Hp+01PO1O2O2Q3;Q1dQ1hQ1UQ1cQ1Hp+01QO1O2O2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+01RO1O2O2S3GO2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+01SO1O2S3Hf1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q3HO2S3IO2pB1000pB1122Q3:Q1_Q17p+01TO1O2Q3;Q1dQ1hQ17p+01UO1O2Q1GQ1hQ1]Q1_Q17p+01VO1O2S3JO2pB1000pB1000Q3<Q3=Q3>Q1_Q17p+01WO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q17p+01WO1O2O2pB1000pB1122Q1Jg0142S3Kg014RS3LO1g015>S3MQ3LO1g015^S3NQ1Jf1O2S3Og016<S3PQ1JO1g016ZS3Qg017>S3RQ1JO1g017iS3Sg018HS3TQ3Tg018hS3Ug019HS3VQ3RQ1JO1Q3SQ3TQ3TQ3Ug019lS3WQ3RQ1JO1Q3SQ3TQ3TQ3Ug01:PS3XQ1Jg01;;S3YQ1JQ1EQ1FO1O2S3Zg01;^S3[g01<ES3\Q1JQ1FO2S3]O4g01<hS3^O7S3_Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]Q3[Q3YQ1JQ1cO2S3`O4Q3^O7S3aO7S3bg01=HS3cQ3TO1Q3bO8g01=jQ3RQ1JO1Q3UO2S3dg01>LS3ef0f2g01?>Q2Sg01?XS3fO2S3gQ1IQ2Sg01@8f0f2O2Q3fO3dg01@dQ1JQ1hf1O3S3hO4S3ii234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126Q1JQ1kQ15Q1dQ1EQ1FO1f1O2S3jQ1df1Q1cO2S3kO2pB1000pB1126f0Q1Hp+01UO1fTO2i277__arithpB2127i286__sat3pB2128i296__sat4pB2129i2:6__sat5pB212:i2;6__sat6pB212;i2<6__sat7pB212<i2=6__sat8pB212=i2>6__sat9pB212>i2?7__sat10pB212?i2@7__sat11pB212@i2A7__sat12pB212Ap+01AO6Q1IQ1JQ19Q39p+01IO2Q1XQ19Q39p+01JO2Q1]Q1_Q1UQ1cQ1Hp+01JO1O2O2S3lO2O3p+01@Q15Q15Q1dQ1EQ1FO1Q1Hp+01JO1O2Q1dQ1Hp+01JO1Q1cO2O2Q15Q15Q1dQ1hQ1[p+01JO1O2Q1GQ1[p+01JO1Q1]Q1_Q1Hp+01JO1O2O2O2Q15Q1dQ2Op+01LQ1Hp+01JO1O2S3mQ2Qp+01JO1O2Q15Q1GQ2Qp+01JO1Q1XQ3mp+01LQ1Hp+01JO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Lf1O2Q2SQ1JQ2Tf1Q1Hp+01LO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01LO1O2Q1UQ1XQ2Op+01NQ1Hp+01LO1O2p+01NQ1Hp+01LO1O1O2Q2Qp+01LO1O2p+01Nf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01LO3p+01JO2S3nQ2WQ2XQ1QQ1Hp+01JO1O1Q1[p+01JO1O2Q3lO2O3Q15Q2YQ17p+01MO1Q18p+01JO1Q3nO3Q1uQ15Q1IQ1JQ1Vp+01JO1Q1hO3Q15Q1IQ1JQ1Tp+01JO1Q17p+01MO1O3Q15Q1IQ1JQ1Yp+01JO1Q1hO3Q15Q1IQ1JQ1Lp+01JO1Q2ZO3Q1dQ1Hp+01JO1Q17p+01MO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01JO1Q17p+01MO1O3Q15Q1GQ17p+01MO1Q1Hp+01JO1O2Q15Q1dQ1]Q1_Q17p+01MO1O2S3oQ1Yp+01JO1O2Q15Q1IQ1JQ1Lp+01JO1Q2\Q1[p+01JO1Q3oO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01JQ1Lp+01JO1O2O1S3pO2Q1dQ3pQ17p+01MO1O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q15Q1dQ1EQ1FO1Q1Hp+01KO1O2Q1dQ1Hp+01KO1Q1cO2O2Q15Q15Q1dQ1hQ1[p+01KO1O2Q1GQ1[p+01KO1Q1]Q1_Q1Hp+01KO1O2O2O2Q15Q1dQ2Op+01MQ1Hp+01KO1O2S3qQ2Qp+01KO1O2Q15Q1GQ2Qp+01KO1Q1XQ3qp+01MQ1Hp+01KO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Mf1O2Q2SQ1JQ2Tf1Q1Hp+01MO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01MO1O2Q1UQ1XQ2Op+01OQ1Hp+01MO1O2p+01OQ1Hp+01MO1O1O2Q2Qp+01MO1O2p+01Of1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01MO3p+01KO2S3rQ2WQ2XQ1QQ1Hp+01KO1O1Q1[p+01KO1O2Q1]Q1_Q1UQ1cQ1Hp+01KO1O2O2O2O3Q15Q2YQ17p+01NO1Q18p+01KO1Q3rO3Q1uQ15Q1IQ1JQ1Vp+01KO1Q1hO3Q15Q1IQ1JQ1Tp+01KO1Q17p+01NO1O3Q15Q1IQ1JQ1Yp+01KO1Q1hO3Q15Q1IQ1JQ1Lp+01KO1Q2ZO3Q1dQ1Hp+01KO1Q17p+01NO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01KO1Q17p+01NO1O3Q15Q1GQ17p+01NO1Q1Hp+01KO1O2Q15Q1dQ1]Q1_Q17p+01NO1O2S3sQ1Yp+01KO1O2Q15Q1IQ1JQ1Lp+01KO1Q2\Q1[p+01KO1Q3sO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01KQ1Lp+01KO1O2O1S3tO2Q1dQ3tQ17p+01NO1O2O2O2O2O2O2O2O2O2O2O2O2O2Q14p+01Op+01Np+01LO3f0Q15Q1dQ1EQ1FO1Q1Hp+01MO1O2Q1dQ1Hp+01MO1Q1cO2O2Q15Q15Q1dQ1hQ1[p+01NO1O2Q1GQ1[p+01NO1Q1]Q1_Q1Hp+01NO1O2O2O2Q15Q1dQ2Op+01PQ1Hp+01NO1O2S3uQ2Qp+01NO1O2Q15Q1GQ2Qp+01NO1Q1XQ3up+01PQ1Hp+01NO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Pf1O2Q2SQ1JQ2Tf1Q1Hp+01PO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01PO1O2Q1UQ1XQ2Op+01RQ1Hp+01PO1O2p+01RQ1Hp+01PO1O1O2Q2Qp+01PO1O2p+01Rf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01PO3p+01NO2S3vQ2WQ2XQ1QQ1Hp+01NO1O1Q1[p+01NO1O2Q1]Q1_Q1UQ1cQ1Hp+01NO1O2O2O2O3Q15Q2YQ17p+01QO1Q18p+01NO1Q3vO3Q1uQ15Q1IQ1JQ1Vp+01NO1Q1hO3Q15Q1IQ1JQ1Tp+01NO1Q17p+01QO1O3Q15Q1IQ1JQ1Yp+01NO1Q1hO3Q15Q1IQ1JQ1Lp+01NO1Q2ZO3Q1dQ1Hp+01NO1Q17p+01QO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01NO1Q17p+01QO1O3Q15Q1GQ17p+01QO1Q1Hp+01NO1O2Q15Q1dQ1]Q1_Q17p+01QO1O2S3wQ1Yp+01NO1O2Q15Q1IQ1JQ1Lp+01NO1Q2\Q1[p+01NO1Q3wO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01NQ1Lp+01NO1O2O1S3xO2Q1dQ3xQ17p+01QO1O2O2O2O2O2O2O2O2O2O2O2O2O2Q15Q15Q1dQ1hQ1[p+01OO1O2Q1GQ1[p+01OO1Q1]Q1_Q1Hp+01OO1O2O2O2Q15Q1dQ2Op+01QQ1Hp+01OO1O2S3yQ2Qp+01OO1O2Q15Q1GQ2Qp+01OO1Q1XQ3yp+01QQ1Hp+01OO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Qf1O2Q2SQ1JQ2Tf1Q1Hp+01QO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01QO1O2Q1UQ1XQ2Op+01SQ1Hp+01QO1O2p+01SQ1Hp+01QO1O1O2Q2Qp+01QO1O2p+01Sf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01QO3p+01OO2S3zQ2WQ2XQ1QQ1Hp+01OO1O1Q1[p+01OO1O2Q1]Q1_Q1UQ1cQ1Hp+01OO1O2O2O2O3Q15Q2YQ17p+01RO1Q18p+01OO1Q3zO3Q1uQ15Q1IQ1JQ1Vp+01OO1Q1hO3Q15Q1IQ1JQ1Tp+01OO1Q17p+01RO1O3Q15Q1IQ1JQ1Yp+01OO1Q1hO3Q15Q1IQ1JQ1Lp+01OO1Q2ZO3Q1dQ1Hp+01OO1Q17p+01RO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01OO1Q17p+01RO1O3Q15Q1GQ17p+01RO1Q1Hp+01OO1O2Q15Q1dQ1]Q1_Q17p+01RO1O2S3{Q1Yp+01OO1O2Q15Q1IQ1JQ1Lp+01OO1Q2\Q1[p+01OO1Q3{O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01OQ1Lp+01OO1O2O1S3|O2Q1dQ3|Q17p+01RO1O2O2O2O2O2O2O2O2O2O2O2O2Q14p+01Sp+01Rp+01PO3f0Q15Q1dQ1hQ1[p+01QO1O2Q1GQ1[p+01QO1Q1]Q1_Q1Hp+01QO1O2O2O2Q15Q1dQ2Op+01TQ1Hp+01RO1O2S3}Q2Qp+01RO1O2Q15Q1GQ2Qp+01RO1Q1XQ3}p+01TQ1Hp+01RO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Tf1O2Q2SQ1JQ2Tf1Q1Hp+01TO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01TO1O2Q1UQ1XQ2Op+01VQ1Hp+01TO1O2p+01VQ1Hp+01TO1O1O2Q2Qp+01TO1O2p+01Vf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01TO3p+01RO2S3~Q2WQ2XQ1QQ1Hp+01RO1O1Q1[p+01RO1O2Q3GO2O3Q15Q2YQ17p+01UO1Q18p+01RO1Q3~O3Q1uQ15Q1IQ1JQ1Vp+01RO1Q1hO3Q15Q1IQ1JQ1Tp+01RO1Q17p+01UO1O3Q15Q1IQ1JQ1Yp+01RO1Q1hO3Q15Q1IQ1JQ1Lp+01RO1Q2ZO3Q1dQ1Hp+01RO1Q17p+01UO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01RO1Q17p+01UO1O3Q15Q1GQ17p+01UO1Q1Hp+01RO1O2Q15Q1dQ1]Q1_Q17p+01UO1O2S40Q1Yp+01RO1O2Q15Q1IQ1JQ1Lp+01RO1Q2\Q1[p+01RO1Q40O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01RQ1Lp+01RO1O2O1S41O2Q1dQ41Q17p+01UO1O2O2O2O2O2O2O2O2O2O2O2O2Q15Q1dQ2Op+01UQ1Hp+01SO1O2S42Q2Qp+01SO1O2Q15Q1GQ2Qp+01SO1Q1XQ42p+01UQ1Hp+01SO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Uf1O2Q2SQ1JQ2Tf1Q1Hp+01UO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01UO1O2Q1UQ1XQ2Op+01WQ1Hp+01UO1O2S43p+01WQ1Hp+01UO1O1O2Q2Qp+01UO1O2p+01Wf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01UO3p+01SO2S44Q2WQ2XQ1QQ1Hp+01SO1O1Q1[p+01SO1O2Q3IO2O3Q15Q2YQ17p+01VO1Q18p+01SO1Q44O3Q1uQ15Q1IQ1JQ1Vp+01SO1Q1hO3Q15Q1IQ1JQ1Tp+01SO1Q17p+01VO1O3Q15Q1IQ1JQ1Yp+01SO1Q1hO3Q15Q1IQ1JQ1Lp+01SO1Q2ZO3Q1dQ1Hp+01SO1Q17p+01VO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01SO1Q17p+01VO1O3Q15Q1GQ17p+01VO1Q1Hp+01SO1O2Q15Q1dQ3JQ1Yp+01SO1O2Q15Q1IQ1JQ1Lp+01SO1Q2\Q1[p+01SO1Q3JO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01SQ1Lp+01SO1O2O1S45O2Q1dQ45Q17p+01VO1O2O2O2O2O2O2O2O2O2O2O2Q14p+01Wp+01Vp+01TO3f0Q1dQ43Q2Qp+01UO1O2Q15Q1GQ2Qp+01VO1Q1XQ2Op+01XQ1Hp+01VO1O2p+01XQ1Hp+01VO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Xf1O2Q2SQ1JQ2Tf1Q1Hp+01XO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01XO1O2Q1UQ1XQ2Op+01ZQ1Hp+01XO1O2p+01ZQ1Hp+01XO1O1O2Q2Qp+01XO1O2p+01Zf1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01XO3p+01VO2S46Q2WQ2XQ1QQ1Hp+01VO1O1Q1[p+01VO1O2Q1]Q1_Q1UQ1cQ1Hp+01VO1O2O2O2O3Q15Q2YQ17p+01YO1Q18p+01VO1Q46O3Q1uQ15Q1IQ1JQ1Vp+01VO1Q1hO3Q15Q1IQ1JQ1Tp+01VO1Q17p+01YO1O3Q15Q1IQ1JQ1Yp+01VO1Q1hO3Q15Q1IQ1JQ1Lp+01VO1Q2ZO3Q1dQ1Hp+01VO1Q17p+01YO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01VO1Q17p+01YO1O3Q15Q1GQ17p+01YO1Q1Hp+01VO1O2Q15Q1dQ1]Q1_Q17p+01YO1O2S47Q1Yp+01VO1O2Q15Q1IQ1JQ1Lp+01VO1Q2\Q1[p+01VO1Q47O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01VQ1Lp+01VO1O2O1S48O2Q1dQ48Q17p+01YO1O2O2O2O2O2O2O2O2O2O2O2Q15Q1GQ2Qp+01WO1Q1XQ2Op+01YQ1Hp+01WO1O2p+01YQ1Hp+01WO1O1O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01Yf1O2Q2SQ1JQ2Tf1Q1Hp+01YO1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01YO1O2Q1UQ1XQ2Op+01[Q1Hp+01YO1O2p+01[Q1Hp+01YO1O1O2S49Q2Qp+01YO1O2p+01[f1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01YO3p+01WO2S4:Q2WQ2XQ1QQ1Hp+01WO1O1Q1[p+01WO1O2Q1]Q1_Q1UQ1cQ1Hp+01WO1O2O2O2O3Q15Q2YQ17p+01ZO1Q18p+01WO1Q4:O3Q1uQ15Q1IQ1JQ1Vp+01WO1Q1hO3Q15Q1IQ1JQ1Tp+01WO1Q17p+01ZO1O3Q15Q1IQ1JQ1Yp+01WO1Q1hO3Q15Q1IQ1JQ1Lp+01WO1Q2ZO3Q1dQ1Hp+01WO1Q17p+01ZO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01WO1Q17p+01ZO1O3Q15Q1GQ17p+01ZO1Q1Hp+01WO1O2Q15Q1dQ1]Q1_Q17p+01ZO1O2S4;Q1Yp+01WO1O2Q15Q1IQ1JQ1Lp+01WO1Q2\Q1[p+01WO1Q4;O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01WQ1Lp+01WO1O2O1S4<O2Q1dQ4<Q17p+01ZO1O2O2O2O2O2O2O2O2O2O2Q14p+01[p+01Zp+01XO3f0Q1GQ2Qp+01YO1Q49O2Q15Q1JQ1kQ1IQ1JQ2Rp+01\f1O2Q2SQ1JQ2Tf1Q1Hp+01\O1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01\O1O2Q1UQ1XQ2Op+01^Q1Hp+01\O1O2p+01^Q1Hp+01\O1O1O2Q2Qp+01\O1O2p+01^f1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01\O3p+01ZO2S4=Q2WQ2XQ1QQ1Hp+01ZO1O1Q1[p+01ZO1O2Q1]Q1_Q1UQ1cQ1Hp+01ZO1O2O2O2O3Q15Q2YQ17p+01]O1Q18p+01ZO1Q4=O3Q1uQ15Q1IQ1JQ1Vp+01ZO1Q1hO3Q15Q1IQ1JQ1Tp+01ZO1Q17p+01]O1O3Q15Q1IQ1JQ1Yp+01ZO1Q1hO3Q15Q1IQ1JQ1Lp+01ZO1Q2ZO3Q1dQ1Hp+01ZO1Q17p+01]O1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01ZO1Q17p+01]O1O3Q15Q1GQ17p+01]O1Q1Hp+01ZO1O2Q15Q1dQ1]Q1_Q17p+01]O1O2S4>Q1Yp+01ZO1O2Q15Q1IQ1JQ1Lp+01ZO1Q2\Q1[p+01ZO1Q4>O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01ZQ1Lp+01ZO1O2O1S4?O2Q1dQ4?Q17p+01]O1O2O2O2O2O2O2O2O2O2O2Q15Q1JQ1kQ1IQ1JQ2Rp+01]f1O2Q2SQ1JQ2Tf1Q1Hp+01]O1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01]O1O2Q1UQ1XQ2Op+01_Q1Hp+01]O1O2p+01_Q1Hp+01]O1O1O2Q2Qp+01]O1O2p+01_f1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01]O3p+01[O2S4@Q2WQ2XQ1QQ1Hp+01[O1O1Q1[p+01[O1O2Q1]Q1_Q1UQ1cQ1Hp+01[O1O2O2O2O3Q15Q2YQ17p+01^O1Q18p+01[O1Q4@O3Q1uQ15Q1IQ1JQ1Vp+01[O1Q1hO3Q15Q1IQ1JQ1Tp+01[O1Q17p+01^O1O3Q15Q1IQ1JQ1Yp+01[O1Q1hO3Q15Q1IQ1JQ1Lp+01[O1Q2ZO3Q1dQ1Hp+01[O1Q17p+01^O1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01[O1Q17p+01^O1O3Q15Q1GQ17p+01^O1Q1Hp+01[O1O2Q15Q1dQ1]Q1_Q17p+01^O1O2S4AQ1Yp+01[O1O2Q15Q1IQ1JQ1Lp+01[O1Q2\Q1[p+01[O1Q4AO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01[Q1Lp+01[O1O2O1S4BO2Q1dQ4BQ17p+01^O1O2O2O2O2O2O2O2O2O2Q14p+01_p+01^p+01\O3f0Q1JQ1kQ1IQ1JQ2Rp+01_f1O2Q2SQ1JQ2Tf1Q1Hp+01_O1O2Q1hQ2SQ1JQ2Uf1Q1Hp+01_O1O2Q1UQ1XQ2Op+01aQ1Hp+01_O1O2p+01aQ1Hp+01_O1O1O2Q2Qp+01_O1O2p+01af1O1n0100000020000n0100000020000O3pB1000pB1120Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01`O3p+01^O2S4CQ2WQ2XQ1QQ1Hp+01^O1O1Q1[p+01^O1O2Q1]Q1_Q1UQ1cQ1Hp+01^O1O2O2O2O3Q15Q2YQ17p+01aO1Q18p+01^O1Q4CO3Q1uQ15Q1IQ1JQ1Vp+01^O1Q1hO3Q15Q1IQ1JQ1Tp+01^O1Q17p+01aO1O3Q15Q1IQ1JQ1Yp+01^O1Q1hO3Q15Q1IQ1JQ1Lp+01^O1Q2ZO3Q1dQ1Hp+01^O1Q17p+01aO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01^O1Q17p+01aO1O3Q15Q1GQ17p+01aO1Q1Hp+01^O1O2Q15Q1dQ1]Q1_Q17p+01aO1O2S4DQ1Yp+01^O1O2Q15Q1IQ1JQ1Lp+01^O1Q2\Q1[p+01^O1Q4DO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01^Q1Lp+01^O1O2O1S4EO2Q1dQ4EQ17p+01aO1O2O2O2O2O2O2O2O2O2Q15Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01aO3p+01_O2S4FQ2WQ2XQ1QQ1Hp+01_O1O1Q1[p+01_O1O2Q1]Q1_Q1UQ1cQ1Hp+01_O1O2O2O2O3Q15Q2YQ17p+01bO1Q18p+01_O1Q4FO3Q1uQ15Q1IQ1JQ1Vp+01_O1Q1hO3Q15Q1IQ1JQ1Tp+01_O1Q17p+01bO1O3Q15Q1IQ1JQ1Yp+01_O1Q1hO3Q15Q1IQ1JQ1Lp+01_O1Q2ZO3Q1dQ1Hp+01_O1Q17p+01bO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01_O1Q17p+01bO1O3Q15Q1GQ17p+01bO1Q1Hp+01_O1O2Q15Q1dQ1]Q1_Q17p+01bO1O2S4GQ1Yp+01_O1O2Q15Q1IQ1JQ1Lp+01_O1Q2\Q1[p+01_O1Q4GO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01_Q1Lp+01_O1O2O1S4HO2Q1dQ4HQ17p+01bO1O2O2O2O2O2O2O2O2Q14p+01cp+01bp+01`O3f0Q1IQ1JQ19Q1:Q1DQ1EQ1FO1p+01cO3p+01aO2Q2WQ2XQ1QQ1Hp+01aO1O1Q1[p+01aO1O2Q1]Q1_Q1UQ1cQ1Hp+01aO1O2O2O2O3Q15Q2YQ17p+01eO1Q18p+01bO1Q19Q1:Q1DQ1EQ1FO1p+01dO3p+01bO2O3Q1uQ15Q1IQ1JQ1Vp+01bO1Q1hO3Q15Q1IQ1JQ1Tp+01bO1Q17p+01eO1O3Q15Q1IQ1JQ1Yp+01bO1Q1hO3Q15Q1IQ1JQ1Lp+01bO1Q2ZO3Q1dQ1Hp+01bO1Q17p+01eO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01bO1Q17p+01eO1O3Q15Q1GQ17p+01eO1Q1Hp+01bO1O2Q15Q1dQ1]Q1_Q17p+01eO1O2S4IQ1Yp+01bO1O2Q15Q1IQ1JQ1Lp+01bO1Q2\Q1[p+01bO1Q4IO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01bQ1Lp+01bO1O2O1S4JO2Q1dQ4JQ17p+01eO1O2O2O2O2O2O2O2O2Q15Q2YQ17p+01fO1Q18p+01cO1Q19Q1:Q1DQ1EQ1FO1p+01eO3p+01cO2O3Q1uQ15Q1IQ1JQ1Vp+01cO1Q1hO3Q15Q1IQ1JQ1Tp+01cO1Q17p+01fO1O3Q15Q1IQ1JQ1Yp+01cO1Q1hO3Q15Q1IQ1JQ1Lp+01cO1Q2ZO3Q1dQ1Hp+01cO1Q17p+01fO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01cO1Q17p+01fO1O3Q15Q1GQ17p+01fO1Q1Hp+01cO1O2Q15Q1dQ1]Q1_Q17p+01fO1O2S4KQ1Yp+01cO1O2Q15Q1IQ1JQ1Lp+01cO1Q2\Q1[p+01cO1Q4KO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01cQ1Lp+01cO1O2O1S4LO2Q1dQ4LQ17p+01fO1O2O2O2O2O2O2O2Q14p+01gp+01fp+01dO3f0Q2YQ17p+01hO1Q18p+01eO1Q19Q1:Q1DQ1EQ1FO1p+01gO3p+01eO2O3Q1uQ15Q1IQ1JQ1Vp+01fO1Q1hO3Q15Q1IQ1JQ1Tp+01fO1Q17p+01iO1O3Q15Q1IQ1JQ1Yp+01fO1Q1hO3Q15Q1IQ1JQ1Lp+01fO1Q2ZO3Q1dQ1Hp+01fO1Q17p+01iO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01fO1Q17p+01iO1O3Q15Q1GQ17p+01iO1Q1Hp+01fO1O2Q15Q1dQ1]Q1_Q17p+01iO1O2S4MQ1Yp+01fO1O2Q15Q1IQ1JQ1Lp+01fO1Q2\Q1[p+01fO1Q4MO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+01fQ1Lp+01fO1O2O1S4NO2Q1dQ4NQ17p+01iO1O2O2O2O2O2O2O2g01ACp+01jp+01hp+01gQ3:Q1_Q1Hp+01hO1O2Q3;Q1dQ1hQ1Hp+01iO1O2Q1GQ1hQ1]Q1_Q1Hp+01jO1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1Hp+01kO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+01kO1O2O2pB1000pB1122Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q1UQ1cQ1Hp+01nO1O2O2Q3;Q1dQ1hQ1UQ1cQ1Hp+01oO1O2S4OO2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+020O1O2O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+021O1O2S4Pf1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q4PO2O2pB1000pB1122Q3:Q1_Q1Hp+01oO1O2Q3;Q1dQ1hQ1Hp+020O1O2Q1GQ1hQ1]Q1_Q1Hp+021O1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1Hp+022O1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+022O1O2O2pB1000pB1122Q3:Q1_Q17p+024O1O2Q3;Q1dQ1hQ17p+025O1O2Q1GQ1hQ1]Q1_Q17p+026O1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q17p+027O1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q17p+027O1O2S4QO2pB1000pB1122Q3:Q1_Q1UQ1cQ1Hp+023O1O2O2Q3;Q1dQ1hQ1UQ1cQ1Hp+024O1O2O2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+025O1O2O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+026O1O2S4Rf1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q4RO2O2pB1000pB1122Q1JQ3KQ3LO1Q3MQ3LO1Q3OQ3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3bQ3cQ3TO1Q3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3YQ1JQ1hO2S4SQ3[Q3]O4Q3^O7S4TQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]g01BbS4UQ3YQ1JQ1EQ1^Q1^Q1^Q1^Q1^Q1^Q1^Q1^Q1FO1O1S4VO1S4WO1S4XO1O1O1O1S4YO1S4ZO2O4Q3^O7O7O8Q3dQ3ipB2123pB2124pB2125pB0126Q1JQ1kQ15Q1dQ1hf1O2S4[Q1Gf1Q4ZO2O2pB1000pB1126f0Q17p+029O1p+01gO2pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212Ai2B7__sat13pB212Bi2C7__sat14pB212Ci2D7__sat15pB212Di2E7__sat16pB212Ep+01_O5Q1uQ15Q1Ig01CIS4\Q18p+01gO1Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01hO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01hO1Q1Vp+01hO1O2O2S4]O2O1Q18p+01hO1Q1XQ1Yp+01hO1Q1ZQ1[p+01hO1Q1Vp+01hO1O2O2Q4]Q1\p+01jp+01hO2O5O3Q1IQ1JQ1Lp+01gO1Q1Lp+01hO1O3O2g01DaS4^g01E;S4_Q4_Q15Q1IQ4\Q18p+01hO1g01FUS4`Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01iO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01iO1Q1Vp+01iO1O2O2S4aO2O1Q18p+01iO1Q1XQ1Yp+01iO1Q1ZQ1[p+01iO1Q1Vp+01iO1O2O2Q4aQ1\p+01kp+01iO2O5S4bQ1Lp+01hO1f0O3O3Q15Q1IQ1JQ1Kf0O1Q17p+01kO1O3Q1GQ17p+01kO1Q1Hp+01hO1O2O2O2i2F1epB012FO2O2Q1uQ15Q1IQ4\Q18p+01hO1Q4bO3Q1IQ1JQ1Lp+01hO1Q1Lp+01iO1O3O2Q4^Q4_Q4_Q15Q1IQ4\Q18p+01iO1Q4`Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01jO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01jO1Q1Vp+01jO1O2O2S4cO2O1Q18p+01jO1Q1XQ1Yp+01jO1Q1ZQ1[p+01jO1Q1Vp+01jO1O2O2Q4cQ1\p+01lp+01jO2O5S4dQ1Lp+01iO1f0O3O3Q15Q1IQ1JQ1Kf0O1Q17p+01lO1O3Q1GQ17p+01lO1Q1Hp+01iO1O2O2O2pB012FO2Q14p+01lp+01kp+01iO3f0Q15Q1IQ4\Q18p+01iO1Q4dO3Q1IQ1JQ1Lp+01iO1Q1Lp+01jO1O3O2Q15Q1IQ4\Q18p+01jO1Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01kO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01kO1Q1Vp+01kO1O2O2S4eO2O1Q18p+01kO1Q1XQ1Yp+01kO1Q1ZQ1[p+01kO1Q1Vp+01kO1O2O2Q4eQ1\p+01mp+01kO2O5S4fO3Q1IQ1JQ1Lp+01jO1Q1Lp+01kO1O3Q14p+01np+01mp+01kO3S4gf0Q1IQ4\Q18p+01lO1Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01mO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01mO1Q1Vp+01mO1O2O2S4hO2O1Q18p+01mO1Q1XQ1Yp+01mO1Q1ZQ1[p+01mO1Q1Vp+01mO1O2O2Q4hQ1\p+01op+01mO2O5O3Q1IQ1JQ1Lp+01mO1Q1Lp+01nO1O3g01GmS4iQ16Q17p+021O1Q18p+01nO1Q19Q1:Q1DQ1EQ1FO1p+020O3S4jp+01nO2S4kO3Q1GQ17p+021O1Q1Hp+01nO1O2S4lQ1IQ1JQ1KQ18p+01oQ1Lp+01oO1O2O1S4mQ17p+022O1O3pB1000g01HHS4nQ4\Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01oO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01oO1Q1Vp+01oO1O2O2S4oO2O1Q18p+01oO1Q1XQ1Yp+01oO1Q1ZQ1[p+01oO1Q1Vp+01oO1O2O2Q4oQ1\p+021p+01oO2O5S4pQ4\Q16Q17p+022O1f0Q19Q1:Q1DQ1EQ1FO1p+021O3p+01oO2O3i2G1zpB012GQ4nQ1JQ1XQ19Q4jp+01oO2Q1]Q1_Q4OO2O2Q1JQ16Q17p+022O1Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+020O1O2Q1SQ1EQ1FO1Q1UQ1Hp+020O1Q1Vp+020O1O2O2S4qO2O1Q18p+020O1Q1XQ1Yp+020O1Q1ZQ1[p+020O1Q1Vp+020O1O2O2Q4qQ1\p+022p+020O2O5f0O3pB012Gp+01eQ4kfTO6Q18p+01nO1f1O6Q4lQ1uQ15Q1IQ1JQ1Vp+01oO1Q1hO3Q15Q1IQ1JQ1Tp+01oO1Q17p+022O1O3Q15Q1IQ1JQ1Yp+01oO1Q1hO3Q15Q1IQ1JQ1Lp+01oO1Q2ZO3Q1dQ1Hp+01oO1Q17p+022O1O2O2O2O2O2Q15Q1IQ1JQ1Vp+01oO1Q17p+022O1O3Q15Q1GQ17p+022O1Q1Hp+01oO1O2Q15Q1dQ1]Q1_Q17p+022O1O2S4rQ1Yp+01oO1O2Q15Q1IQ1JQ1Lp+01oO1Q2\Q1[p+01oO1Q4rO2O3Q15Q1dQ1EQ1FO1Q4mO2Q1dQ4mQ17p+022O1O2O2O2O2O2O2Q1IQ1JQ1KQ18p+020Q1Lp+020O1O2O1S4sQ17p+023O1O3f8Q15Q1IQ1JQ1Vp+020O1Q1hO3Q15Q1IQ1JQ1Tp+020O1Q17p+023O1O3Q15Q1IQ1JQ1Yp+020O1Q1hO3Q15Q1IQ1JQ1Lp+020O1Q2ZO3Q1dQ1Hp+020O1Q17p+023O1O2O2O2O2O2Q15Q1IQ1JQ1Vp+021O1Q1hO3Q15Q1IQ1JQ1Tp+021O1Q17p+024O1O3Q15Q1IQ1JQ1Yp+021O1Q1hO3Q15Q1IQ1JQ1Lp+021O1Q2ZO3Q1dQ1Hp+021O1Q17p+024O1O2O2O2O2Q1IQ1JQ1KQ18p+022Q1Lp+022O1O2O1Q17p+025O1O3S4tf0Q1IQ1JQ1Vp+023O1Q1hO3Q15Q1IQ1JQ1Tp+024O1Q17p+027O1O3Q15Q1IQ1JQ1Yp+024O1Q1hO3Q15Q1IQ1JQ1Lp+024O1Q2ZO3Q1dQ1Hp+024O1Q17p+027O1O2O2O2O2Q15Q1IQ1JQ1Tp+025O1Q17p+028O1O3Q15Q1IQ1JQ1Yp+025O1Q1hO3Q15Q1IQ1JQ1Lp+025O1Q2ZO3Q1dQ1Hp+025O1Q17p+028O1O2O2O2Q1IQ1JQ1KQ18p+026Q1Lp+026O1O2O1S4uQ17p+029O1O3S4vf0Q1IQ1JQ1Tp+027O1Q17p+02:O1O3S4wQ15Q1IQ1JQ1Yp+028O1Q1hO3Q15Q1IQ1JQ1Lp+028O1Q2ZO3Q1dQ1Hp+028O1Q17p+02;O1O2O2O2S4xQ15Q1IQ1JQ1Yp+029O1Q1hO3Q15Q1IQ1JQ1Lp+029O1Q2ZO3Q1dQ1Hp+029O1Q17p+02<O1O2O2Q1IQ1JQ1KQ18p+02:Q1Lp+02:O1O2O1Q17p+02=O1O3S4yf0Q1IQ1JQ1Yp+02;O1Q1hO3S4zQ15Q1IQ1JQ1Lp+02<O1Q2ZO3Q1dQ1Hp+02<O1Q17p+02?O1O2O2S4{Q15Q1IQ1JQ1Lp+02=O1Q2ZO3Q1dQ1Hp+02=O1Q17p+02@O1O2Q1IQ1JQ1KQ18p+02>Q1Lp+02>O1O2O1Q17p+02AO1O3S4|f0Q1IQ1JQ1Lp+02?O1Q2ZO3S4}Q1dQ1Hp+02@O1Q17p+02CO1O2S4~Q3:Q1_Q1Hp+02BO1O2S50Q3;Q1dQ1hQ1Hp+02CO1O2Q1GQ1hQ1]Q1_Q1Hp+02DO1O2O2pB1000pB1000S51Q3<Q3=Q3>Q1_Q1Hp+02EO1f1O3pB0000pB0122S52Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02EO1O2S53O2pB1000pB1122S54Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q1UQ1cQ1Hp+02HO1O2S55O2S56Q3;Q1dQ1hQ1UQ1cQ1Hp+02IO1O2S57O2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+02JO1O2S58O2O2pB1000pB1000S59Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02KO1O2S5:f1O3pB0000pB0122S5;Q3<Q3=Q1dQ1hQ1]Q1_Q5:O2S5<O2pB1000pB1122S5=Q3:Q1_Q1Hp+02IO1O2S5>Q3;Q1dQ1hQ1Hp+02JO1O2Q1GQ1hQ1]Q1_Q1Hp+02KO1O2O2pB1000pB1000S5?Q3<Q3=Q3>Q1_Q1Hp+02LO1f1O3pB0000pB0122S5@Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02LO1O2S5AO2pB1000pB1122S5BQ3:Q1_Q17p+02NO1O2S5CQ3;Q1dQ1hQ17p+02OO1O2Q1GQ1hQ1]Q1_Q17p+02PO1O2S5DO2pB1000pB1000S5EQ3<Q3=Q3>Q1_Q17p+02QO1f1O3pB0000pB0122S5FQ3<Q3=Q1dQ1hQ1]Q1_Q17p+02QO1O2S5GO2pB1000pB1122S5HQ3:Q1_Q1UQ1cQ1Hp+02MO1O2O2S5IQ3;Q1dQ1hQ1UQ1cQ1Hp+02NO1O2S5JO2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+02OO1O2S5KO2O2pB1000pB1000S5LQ3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02PO1O2S5Mf1O3pB0000pB0122S5NQ3<Q3=Q1dQ1hQ1]Q1_Q5MO2S5OO2pB1000pB1122S5Pp-0Q1JQ1JQ3KQ3LO1Q3MQ3LO1g01HfS5QQ1JQ3Of2Q5QQ1JQ5QQ1JQ5QQ1Jg01IDS5RQ1JO1f2Q3NQ1Jf2O2S5SO4f2Q5RQ1JO1O4f2Q5RQ1JO1O4S5TO4Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3\Q1JQ1^Q1FO1O2S5UQ4UQ3\Q1JQ1`Q1^Q1^Q1`Q1FO1O1S5VO1S5WO1O2S5XO4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ5XQ3[Q5UO4Q3^O7Q3cQ3TO1g01IbS5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf4O6S5ZO8O8Q3dQ3ipB2123pB2124pB2125pB0126i2H4__x2pB012Hi2I4__p1pB012Ip-0Q1JQ1JQ1Gf0f1O2S5[Q1df2f1O2f4pB1000pB1000pB1126pB112HpB112IS5\f0Q1IQ1JQ1KQ18p+02PQ1Lp+02PO1O2O1Q17p+02SO1O3Q1Hp+02PO1Q17p+02SO1fQf?O5pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212Ei2J4Hlr'pB012Ji2K3_H2pB012Kf1f0O2n2101000000121000000i2L1HpB012Li2M3_H1pB012Mf1f0O2n2011000000121000000pB012Li2N3_H0pB012Nf1f0O2n2011000000121000000pB012Li2O2_HpB012Of1f0O2n2011000000121000000pB012Lf0O1Q15Q1IQ1JQ1Vp+020O1Q17p+023O1O3Q15Q1GQ17p+023O1Q1Hp+020O1O2Q15Q1dQ1]Q1_Q17p+023O1O2S5]Q1Yp+020O1O2Q15Q1IQ1JQ1Lp+020O1Q2\Q1[p+020O1Q5]O2O3Q15Q1dQ1EQ1FO1Q4sO2Q1dQ4sQ17p+023O1O2O2O2O2O2O2Q15Q1IQ1JQ1Vp+021O1Q17p+024O1O3Q15Q1GQ17p+024O1Q1Hp+021O1O2S5^Q15Q1dQ1]Q1_Q17p+024O1O2S5_Q1Yp+021O1O2Q15Q1IQ1JQ1Lp+021O1Q2\Q1[p+021O1Q5_O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+021Q1Lp+021O1O2O1S5`O2Q1dQ5`Q17p+024O1O2O2O2O2O2Q4tf0Q1IQ1JQ1Vp+023O1Q17p+026O1O3Q15Q1GQ17p+027O1Q1Hp+024O1O2Q15Q1dQ4QQ1Yp+024O1O2Q15Q1IQ1JQ1Lp+024O1Q2\Q1[p+024O1Q4QO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+024Q1Lp+024O1O2O1S5aO2Q1dQ5aQ17p+027O1O2O2O2O2O2Q15Q1GQ17p+028O1Q1Hp+025O1O2S5bQ15Q1dQ1]Q1_Q17p+028O1O2S5cQ1Yp+025O1O2Q15Q1IQ1JQ1Lp+025O1Q2\Q1[p+025O1Q5cO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+025Q1Lp+025O1O2O1S5dO2Q1dQ5dQ17p+028O1O2O2O2O2Q4vf0Q1GQ17p+02:O1Q1Hp+027O1O2S5eQ15Q1dQ1]Q1_Q17p+02;O1O2S5fQ1Yp+028O1O2Q15Q1IQ1JQ1Lp+028O1Q2\Q1[p+028O1Q5fO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+028Q1Lp+028O1O2O1S5gO2Q1dQ5gQ17p+02;O1O2O2O2O2S5hQ15Q1dQ1]Q1_Q17p+02<O1O2S5iQ1Yp+029O1O2Q15Q1IQ1JQ1Lp+029O1Q2\Q1[p+029O1Q5iO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+029Q1Lp+029O1O2O1S5jO2Q1dQ5jQ17p+02<O1O2O2O2Q4yf0Q1dQ1]Q1_Q17p+02>O1O2S5kQ1Yp+02;O1O2S5lQ15Q1IQ1JQ1Lp+02<O1Q2\Q1[p+02<O1Q1]Q1_Q17p+02?O1O2S5mO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02<Q1Lp+02<O1O2O1S5nO2Q1dQ5nQ17p+02?O1O2O2O2S5oQ15Q1IQ1JQ1Lp+02=O1Q2\Q1[p+02=O1Q1]Q1_Q17p+02@O1O2O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02=Q1Lp+02=O1O2O1S5pO2Q1dQ5pQ17p+02@O1O2O2Q4|f0Q1IQ1JQ1Lp+02?O1Q2\Q1[p+02?O1Q1]Q1_Q17p+02BO1O2S5qO2O3S5rQ15Q1dQ1EQ1FO1Q1KQ18p+02@Q1Lp+02@O1O2O1S5sO2Q1dQ5sQ17p+02CO1O2O2S5tg01JFS5uQ1[p+02AO1Q1]Q1_Q17p+02DO1O2S5vg01JmS5wQ17p+02DO1Q50Q51Q52Q54Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ56Q59Q5;Q5=Q5>Q5?Q5@Q5BQ5CQ5EQ5FQ5HQ5IQ5LQ5NQ5Pp-0Q1JQ3KQ3LO1Q3MQ3LO1Q3OQ3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3_Q5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf3O6S5xO7Q3cQ3TO1Q4TO8Q3dQ3ipB2123pB2124pB2125pB0126pB012IS5yp-0Q1JQ15Q1jf1O2Q4[pB1000pB1126pB112IS5zf0Q1dQ17p+02SO1Q1cO2Q17p+02SO1p+02AO3pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EO2O3Q15Q1dQ1hQ2\Q1[p+02AO1Q5vO2S5{O2Q1GQ5{Q5vO2O2g01LDQ1_Q17p+02EO1Q1cQ3:Q1_Q1Hp+02CO1O2S5|Q3;Q1dQ1hQ1Hp+02DO1O2Q1GQ1hQ53O2pB1000pB1000S5}Q3<Q3=Q3>Q1_Q1Hp+02FO1f1O3pB0000pB0122S5~Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02FO1O2O2pB1000pB1122S60Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q57O2S61Q3;Q1dQ1hQ58O2Q1GQ1hQ5<O2pB1000pB1000S62Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02LO1O2S63f1O3pB0000pB0122S64Q3<Q3=Q1dQ1hQ1]Q1_Q63O2O2pB1000pB1122S65Q3:Q1_Q1Hp+02JO1O2S66Q3;Q1dQ1hQ1Hp+02KO1O2Q1GQ1hQ5AO2pB1000pB1000S67Q3<Q3=Q3>Q1_Q1Hp+02MO1f1O3pB0000pB0122S68Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02MO1O2O2pB1000pB1122S69Q3:Q1_Q17p+02OO1O2S6:Q3;Q1dQ1hQ17p+02PO1O2Q1GQ1hQ5GO2pB1000pB1000S6;Q3<Q3=Q3>Q1_Q17p+02RO1f1O3pB0000pB0122S6<Q3<Q3=Q1dQ1hQ1]Q1_Q17p+02RO1O2S6=O2pB1000pB1122S6>Q3:Q1_Q5JO2S6?Q3;Q1dQ1hQ5KO2Q1GQ1hQ5OO2pB1000pB1000S6@Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02QO1O2S6Af1O3pB0000pB0122S6BQ3<Q3=Q1dQ1hQ1]Q1_Q6AO2S6CO2pB1000pB1122S6DQ3KQ3LO1Q3MQ3LO1Q5RQ1JO1Q3PQ1JO1Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ4SQ4UQ3YQ1JQ1_O2O4Q3^O7Q3dQ3ipB2123pB2124pB2125Q3;f0pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EQ5|Q5}Q5~Q60Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ61Q62Q64Q65Q66Q67Q68Q69Q6:Q6;Q6<Q6>Q6?Q6@Q6BQ6Dp-0Q1JQ3KQ3LO1Q3MQ3LO1Q3OQ3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ5xQ3aO7Q3cQ3TO1Q3aO8Q3dQ3ipB2123pB2124pB2125pB0126pB012IS6Ep-0Q1JQ15f1Q1iO2Q3kpB1000pB1126pB112IS6Ff0Q1dQ1EQ1FO1Q17p+02TO1O2Q17p+02TO1p+02BO3pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EO5Q1dQ1]Q1_Q17p+02EO1O2S6GQ1tO2Q1uQ15Q1IQ1JQ1Vp+02DO1Q1hO3Q15Q1IQ1JQ1Tp+02DO1Q17p+02FO1O3Q15Q1IQ1JQ1Yp+02DO1Q1hO3Q15Q1IQ1JQ1Lp+02DO1Q2ZO3S6HQ1dQ1Hp+02DO1Q17p+02FO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+02DO1Q17p+02FO1O3Q15Q1GQ17p+02FO1Q1Hp+02DO1O2Q15Q1dQ1]Q1_Q17p+02FO1O2S6IQ1Yp+02DO1O2Q15Q1IQ1JQ1Lp+02DO1Q2\Q1[p+02DO1Q6IO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02DQ1Lp+02DO1O2O1S6JO2S6KQ1dQ6JQ17p+02FO1O2O2O2O2O2O2Q1IQ1JQ6JQ17p+02GO1O3fjQ15Q1IQ1JQ1Vp+02EO1Q1hO3Q15Q1IQ1JQ1Tp+02EO1Q17p+02GO1O3Q15Q1IQ1JQ1Yp+02EO1Q1hO3Q15Q1IQ1JQ1Lp+02EO1Q2ZO3Q1dQ1Hp+02EO1Q17p+02GO1O2O2O2O2O2Q15Q1IQ1JQ1Vp+02FO1Q1hO3Q15Q1IQ1JQ1Tp+02FO1Q17p+02HO1O3Q15Q1IQ1JQ1Yp+02FO1Q1hO3Q15Q1IQ1JQ1Lp+02FO1Q2ZO3S6LQ1dQ1Hp+02FO1Q17p+02HO1O2O2O2O2Q1IQ1JQ1KQ18p+02FQ1Lp+02FO1O2O1S6MQ17p+02IO1O3S6Nf0Q1IQ1JQ1Vp+02HO1Q1hO3Q15Q1IQ1JQ1Tp+02IO1Q17p+02KO1O3Q15Q1IQ1JQ1Yp+02IO1Q1hO3Q15Q1IQ1JQ1Lp+02IO1Q2ZO3Q1dQ1Hp+02IO1Q17p+02KO1O2O2O2O2Q15Q1IQ1JQ1Tp+02JO1Q17p+02LO1O3Q15Q1IQ1JQ1Yp+02JO1Q1hO3Q15Q1IQ1JQ1Lp+02JO1Q2ZO3Q1dQ1Hp+02JO1Q17p+02LO1O2O2O2Q1IQ1JQ1KQ18p+02JQ1Lp+02JO1O2O1S6OQ17p+02MO1O3S6Pf0Q1IQ1JQ1Tp+02LO1Q17p+02NO1O3Q15Q1IQ1JQ1Yp+02MO1Q1hO3Q15Q1IQ1JQ1Lp+02MO1Q2ZO3Q1dQ1Hp+02MO1Q17p+02OO1O2O2O2Q15Q1IQ1JQ1Yp+02NO1Q1hO3Q15Q1IQ1JQ1Lp+02NO1Q2ZO3Q1dQ1Hp+02NO1Q17p+02PO1O2O2Q1IQ1JQ1KQ18p+02NQ1Lp+02NO1O2O1S6QQ17p+02QO1O3S6Rf0Q1IQ1JQ1Yp+02PO1Q1hO3Q15Q1IQ1JQ1Lp+02QO1Q2ZO3Q1dQ1Hp+02QO1Q17p+02SO1O2O2Q15Q1IQ1JQ1Lp+02RO1Q2ZO3Q1dQ1Hp+02RO1Q17p+02TO1O2Q1IQ1JQ1KQ18p+02RQ1Lp+02RO1O2O1S6SQ17p+02UO1O3S6Tf0Q1IQ1JQ1Lp+02TO1Q2ZO3Q1dQ1Hp+02UO1Q17p+02WO1O2g01LkQ1IQ1JQ1KQ18p+02UQ1Lp+02UO1O2O1S6UQ17p+02XO1O3g01MJS6VQ1JQ1Lp+02UO1Q1JQ15Q1dQ1EQ1FO1Q1KQ18p+02Vf0O2O1S6WO2Q1dQ6WQ17p+02YO1O2O2pB012GfDQ1Lp+02VO1fWO6Q15Q1dQ1EQ1FO1Q1KQ18p+02UQ1Lp+02VO1O2O1S6XO2Q1dQ6XQ17p+02XO1O2O2Q6VQ1JQ1Lp+02VO1Q1JQ1IQ1Jf0Q2\Q1[p+02WO1Q1]Q1_Q17p+02ZO1O2S6YO2O3pB012GfFQ1Lp+02WO1fXO6Q1IQ1JQ1Lp+02WO1Q2\Q1[p+02VO1Q1]Q1_Q17p+02YO1O2S6ZO2O3Q6VQ1JQ1Lp+02XO1Q1JQ1IQ1JQ1Lp+02XO1f0O3pB012GfYQ2Zf3O6Q1IQ1JQ1Lp+02WO1Q2ZO3Q6VQ1JQ1Lp+02YO1Q1JQ15Q1dQ1EQ1FO1Q1KQ18p+02Yf0O2O1S6[O2Q1dQ6[Q17p+02\O1O2O2pB012Gf2Q2Zf4O6Q15Q1dQ1EQ1FO1Q1KQ18p+02XQ2ZO2O1S6\O2Q1dQ6\Q17p+02[O1O2O2Q6VQ1JQ1Lp+02ZO1Q1JQ1IQ1Jf0Q2\Q1[p+02ZO1Q1]Q1_Q17p+02]O1O2O2S6]O3pB012Gf2Q2Zf5O6Q1IQ1JQ2ZQ2\Q1[p+02YO1Q1]Q1_Q17p+02\O1O2O2O3Q6VQ1JQ1Lp+02[O1Q1JQ1GQ17p+02^O1Q1Hp+02\O1O2Q1IQ1JQ1KQ18p+02]f1O2O1Q17p+02_O1O3pB1000pB012Gp+02SQ2Zf6O6Q1GQ17p+02]O1Q1Hp+02[O1O2Q1IQ1JQ1KQ18p+02\Q2ZO2O1Q17p+02^O1O3pB1000Q6VQ1JQ2ZQ1JQ1IQ1JQ1Lp+02\O1f0O3pB012Gf3Q2\Q1[p+02[O1Q1]Q1_Q17p+02^O1O2O2S6^f1O6Q1IQ1JQ1Lp+02[O1Q6^O3Q6VQ1JQ2ZQ1JQ15Q1dQ1EQ1FO1Q1KQ18p+02]f0O2O1S6_O2Q1dQ6_Q17p+02`O1O2O2pB012Gf3Q2\Q1[p+02\O1Q1]Q1_Q17p+02_O1O2O2S6`f2O6Q15Q1dQ1EQ1FO1Q1KQ18p+02\Q6`O2O1S6aO2Q1dQ6aQ17p+02_O1O2O2Q6VQ1JQ2ZQ1JQ1GQ17p+02aO1Q1Hp+02_O1O2Q1IQ1JQ1KQ18p+02`f1O2O1Q17p+02bO1O3pB1000pB012Gf2Q2\Q1[p+02]O1Q1]Q1_Q17p+02`O1O2O2f3O6Q1GQ17p+02`O1Q1Hp+02^O1O2Q1IQ1JQ1KQ18p+02_Q2\Q1[p+02^O1Q1]Q1_Q17p+02aO1O2O2S6bO2O1Q17p+02aO1O3pB1000Q6VQ1JQ2ZQ1JQ1IQ1JQ1Lp+02`O1f0O3pB012Gf:Q6bf4O6Q1IQ1JQ1Lp+02_O1Q6bO3Q3:Q1_Q1JQ1Jg01MfS6cQ1Hp+02_O1O1Q1cQ1Eg01NCS6dQ6df0Q1^Q6dQ6df0Q1`Q6dQ6df0Q1`Q6dQ6df0Q1`g01NhS6ef0O1O1Q1^Q6ef0O1O1S6fQ1`Q1FO1i2P1yi2Q1qn0112P00031012Q1012Q00S6gO1Q1^Q6gO1S6hQ1`Q1^Q1FO1O1S6in0112P00031012Q1012Q00S6jO1Q1^Q6jO1S6kQ1`Q4VO1S6ln0112P00031012Q1012Q00O1Q1`Q6dQ6df0Q6kQ1`Q6dQ6df0Q6hQ1`Q6dQ6df0Q6fQ1`f0O1Q1^Q1FO1n0112P00031012Q1012Q00O1Q4Vn0112P00031012Q1012Q00O1Q4Wn0112P00031012Q1012Q00O1Q4Xn0112P00031112Q1112Q00O1S6mg01OJQ1bf0O2S6ni2R2y'n0112P0003001112R1012RO2Q3;Q1dQ1hQ1JQ1JQ6cQ1Hp+02`O1O1Q1cQ6mQ6nn0112P0003001112R1012RO2Q1GQ1hQ1]Q1_Q1JQ1JQ6cQ1Hp+02aO1O1Q1cQ6mQ6nn0112P0003001112R1012RO2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1JQ1JQ6cQ1Hp+02bO1O1Q1cQ6mQ6nn0112P0003001112R1012RS6of1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q6oO2O2pB1000pB1122Q3:Q1_Q1Hp+02bO1O2Q3;Q1dQ1hQ1Hp+02cO1O2Q1GQ1hQ1]Q1_Q1Hp+02dO1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1Hp+02eO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02eO1O2O2pB1000pB1122Q3:Q1_Q1JQ1JQ6cQ1Hp+02dO1O1Q1cQ6mQ6nn0112P0003001112R1012RO2Q3;Q1dQ1hQ1JQ1JQ6cQ1Hp+02eO1O1Q1cQ6mQ6nn0112P0003001112R1012RO2Q1GQ1hQ1]Q1_Q1JQ1JQ6cQ1Hp+02fO1O1Q1cQ6mQ6nn0112P0003001112R1012RO2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1JQ1JQ6cQ1Hp+02gO1O1Q1cQ6mQ6nn0112P0003001112R1012RS6pf1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q6pO2O2pB1000pB1122Q3:Q1_Q1Hp+02eO1O2Q3;Q1dQ1hQ1Hp+02fO1O2Q1GQ1hQ1]Q1_Q1Hp+02gO1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1Hp+02hO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02hO1O2O2pB1000pB1122Q3:Q1_Q17p+02jO1O2Q3;Q1dQ1hQ17p+02kO1O2Q1GQ1hQ1]Q1_Q17p+02lO1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q17p+02mO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q17p+02mO1O2S6qO2pB1000pB1122p-0p-0p-0p-0p-0Q1JQ1JQ1JQ1JQ1Jg01OkS6rQ3Lg01PKS6sg01Q7S6tQ1Jg01Q`S6uQ1JQ1?O2S6vQ6tQ1JQ6uQ1JQ1>O2S6wQ6uQ1JQ1=O2O3O3g01RIS6xO2Q3KQ3LO1O3Q3MQ3LO1Q5QQ1JQ5QQ1JQ5RQ1JO1f5Q5QQ1JQ5RQ1JO1f5Q5QQ1JQ5QQ1JQ3NQ1Jf5O2S6yf3Q5RQ1JO1O4f5Q5RQ1JO1O4O4O4f1Q5QQ1JQ5RQ1JO1f2Q5QQ1JQ5QQ1JQ5QQ1JQ3NQ1Jf4O2S6zf5Q5RQ1JO1O4S6{f5Q5RQ1JO1O4f5Q5RQ1JO1O4O4O4Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3\Q1JQ1`Q1FO1O2S6|Q3[Q3YQ1JQ1EQ1^Q1^Q1^Q1^Q1^Q1^Q1^Q4YO1O1O1O1O1O1O1O1S6}O2O4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf7O6S6~Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3\Q1JQ1`Q1`Q4WO1O1O2S70Q4UQ6|O4Q3^O7O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3YQ1JQ2ZO2g01S5S71Q70O4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q3\Q1JQ1^Q1`Q6lO1O1O2O4Q3^O7Q5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf8O6S72O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q3\Q1JQ1^Q1`Q6iO1S73O1O2O4Q3^O7Q5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf9O6S74O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3_Q5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf:O6S75O7Q3cQ3TO1Q5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf;O6O8O8O8O8O8O8Q3dQ3ipB2123pB2124pB2125pB0126pB012Hi2S4__x3pB012Si2T4__x4pB012Ti2U4__x5pB012UpB012Ii2V4__p2pB012Vi2W4__p3pB012Wi2X4__p4pB012Xi2Y4__p5pB012Yp-0p-0p-0p-0p-0Q1JQ1JQ1JQ1JQ1JQ1df1Q6}O2Q15f6Q1Gf4f2O2O2Q1IQ1JQ2Zf5O3Q15Q1dQ1EQ1FO1f7O2S76f9O2Q15Q1dQ1EQ1FO1f6O2S77f;O2Q15Q1dQ1EQ1FO1f5O2S78f=O2f?pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB112HpB112SpB112TpB112UpB112IpB112VpB112WpB112XpB112Yf0g01S\S79Q1dQ17p+02mO1Q1cO2Q1dQ1Hp+02kO1Q1cO2Q1dQ1Hp+02jO1Q1cO2Q1dQ1hQ2\Q1[p+02jO1Q6qO2S7:O2Q1Hp+02jO1Q7:Q1Hp+02kO1Q6qQ17p+02mO1fWfXf@p+01Mp+01kp+02[O@pB2127pB212Ei2Z7__sat17pB212Zi2[7__sat18pB212[i2\7__sat19pB212\i2]7__sat20pB212]i2^7__sat21pB212^i2_7__sat22pB212_i2`7__sat23pB212`i2a7__sat24pB212ai2b7__sat25pB212bQ79ei2c4HlowpB212ci2d4HptrpB212di2e4Hlb'pB212ei2f5Hlow'pB212fpB212di2g6Hlow2'pB212gpB212epB212fpB212gpB212eO2i2h3HlrpB012hpB012cf1f0O2n2101000000121000000pB012Li2i3HnxpB012if1f0O2n2011000000121000000pB012Li2j2HcpB012jf1f0O2n2011000000121000000pB012Li2k2HdpB012kf1f0O2n2011000000121000000pB012Lf0O1Q15Q1IQ1JQ1Vp+02EO1Q17p+02GO1O3Q15Q1GQ17p+02GO1Q1Hp+02EO1O2Q15Q1dQ1]Q1_Q17p+02GO1O2S7;Q1Yp+02EO1O2Q15Q1IQ1JQ1Lp+02EO1Q2\Q1[p+02EO1Q7;O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02EQ1Lp+02EO1O2O1S7<O2Q1dQ7<Q17p+02GO1O2O2O2O2O2O2Q15Q1IQ1JQ1Vp+02FO1Q17p+02HO1O3Q15Q1GQ17p+02HO1Q1Hp+02FO1O2Q15Q1dQ1]Q1_Q17p+02HO1O2S7=Q1Yp+02FO1O2Q15Q1IQ1JQ1Lp+02FO1Q2\Q1[p+02FO1Q7=O2O3Q15Q1dQ1EQ1FO1Q6MO2Q1dQ6MQ17p+02HO1O2O2O2O2O2Q6Nf0Q1IQ1JQ1Vp+02HO1Q17p+02JO1O3Q15Q1GQ17p+02KO1Q1Hp+02IO1O2Q15Q1dQ1]Q1_Q17p+02KO1O2S7>Q1Yp+02IO1O2Q15Q1IQ1JQ1Lp+02IO1Q2\Q1[p+02IO1Q7>O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02IQ1Lp+02IO1O2O1S7?O2Q1dQ7?Q17p+02KO1O2O2O2O2O2Q15Q1GQ17p+02LO1Q1Hp+02JO1O2Q15Q1dQ1]Q1_Q17p+02LO1O2S7@Q1Yp+02JO1O2Q15Q1IQ1JQ1Lp+02JO1Q2\Q1[p+02JO1Q7@O2O3Q15Q1dQ1EQ1FO1Q6OO2Q1dQ6OQ17p+02LO1O2O2O2O2Q6Pf0Q1GQ17p+02NO1Q1Hp+02LO1O2Q15Q1dQ1]Q1_Q17p+02OO1O2S7AQ1Yp+02MO1O2Q15Q1IQ1JQ1Lp+02MO1Q2\Q1[p+02MO1Q7AO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02MQ1Lp+02MO1O2O1S7BO2Q1dQ7BQ17p+02OO1O2O2O2O2Q15Q1dQ5DQ1Yp+02NO1O2Q15Q1IQ1JQ1Lp+02NO1Q2\Q1[p+02NO1Q5DO2O3Q15Q1dQ1EQ1FO1Q6QO2Q1dQ6QQ17p+02PO1O2O2O2Q6Rf0Q1dQ6=Q1Yp+02PO1O2Q15Q1IQ1JQ1Lp+02QO1Q2\Q1[p+02QO1Q1]Q1_Q17p+02SO1O2O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02QQ1Lp+02QO1O2O1S7CO2Q1dQ7CQ17p+02SO1O2O2O2Q15Q1IQ1JQ1Lp+02RO1Q2\Q1[p+02RO1Q1]Q1_Q17p+02TO1O2O2O3Q15Q1dQ1EQ1FO1Q6SO2Q1dQ6SQ17p+02TO1O2O2Q6Tf0Q1IQ1JQ1Lp+02TO1Q2\Q1[p+02TO1Q1]Q1_Q17p+02VO1O2O2O3Q15Q1dQ1EQ1FO1Q6UO2Q1dQ6UQ17p+02WO1O2O2Q4nQ4\Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+02VO1O2Q1SQ1EQ1FO1Q1UQ1Hp+02VO1Q1Vp+02VO1O2O2S7DO2O1Q18p+02VO1Q1XQ1Yp+02VO1Q1ZQ1[p+02VO1Q1Vp+02VO1O2O2Q7DQ1\p+02Xp+02VO2O5Q4\Q1IQ1JQ1Kf0Q1Lp+02VO1O1O1Q17p+02YO1O3pB012GQ4nQ1JQ1Lp+02VO1Q1JQ1IQ1JQ1KQ1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+02WO1O2Q1SQ1EQ1FO1Q1UQ1Hp+02WO1Q1Vp+02WO1O2O2S7EO2O1Q18p+02WO1Q1XQ1Yp+02WO1Q1ZQ1[p+02WO1Q1Vp+02WO1O2S7FO2Q7EQ1\p+02Yp+02WO2f0O6O1Q17p+02YO1O3pB012GQ4nQ1JQ2\Q1[p+02VO1Q1]Q1_Q17p+02XO1O2S7GO2Q1JQ15Q1mQ1Gf0Q6ZO2O2pB012GQ5uQ1[p+02VO1Q7GQ5wQ17p+02XO1Q3:Q1_Q1Hp+02VO1O2Q3;Q1dQ1hQ1Hp+02WO1O2Q1GQ1hQ1]Q1_Q1Hp+02XO1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1Hp+02YO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02YO1O2S7HO2pB1000pB1122Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q1UQ1cQ1Hp+02\O1O2O2Q3;Q1dQ1hQ1UQ1cQ1Hp+02]O1O2S7IO2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+02^O1O2S7JO2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02_O1O2S7Kf1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q7KO2S7LO2pB1000pB1122Q3:Q1_Q1Hp+02]O1O2Q3;Q1dQ1hQ1Hp+02^O1O2Q1GQ1hQ1]Q1_Q1Hp+02_O1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1Hp+02`O1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02`O1O2S7MO2pB1000pB1122Q3:Q1_Q17p+02bO1O2Q3;Q1dQ1hQ17p+02cO1O2Q1GQ1hQ1]Q1_Q17p+02dO1O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q17p+02eO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q17p+02eO1O2S7NO2pB1000pB1122Q3:Q1_Q1UQ1cQ1Hp+02aO1O2S7OO2Q3;Q1dQ1hQ1UQ1cQ1Hp+02bO1O2S7PO2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+02cO1O2S7QO2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02dO1O2S7Rf1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q7RO2S7SO2pB1000pB1122Q5yQ5zf0Q1dQ17p+02gO1Q1cO2Q17p+02gO1p+02UO3pB2127pB212EpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bi2l7__sat26pB212li2m7__sat27pB212mi2n7__sat28pB212ni2o7__sat29pB212oO2O3Q1Lp+02VO1f1O6Q15Q1dQ1hQ1Lp+02VO1O2Q1GQ1Lp+02VO1Q7GO2O2Q4nQ1JQ1RQ1[p+02WO1Q1]Q1_Q1Vp+02WO1O2S7TO2Q1JQ1mpB012Gg01T9Q1[p+02WO1Q7TQ3:Q1_Q1Hp+02WO1O2S7UQ3;Q1dQ1hQ1Hp+02XO1O2Q1GQ1hQ7HO2pB1000pB1000S7VQ3<Q3=Q3>Q1_Q1Hp+02ZO1f1O3pB0000pB0122S7WQ3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02ZO1O2S7XO2pB1000pB1122S7YQ3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q7IO2S7ZQ3;Q1dQ1hQ7JO2Q1GQ1hQ7LO2pB1000pB1000S7[Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02`O1O2S7\f1O3pB0000pB0122S7]Q3<Q3=Q1dQ1hQ1]Q1_Q7\O2S7^O2pB1000pB1122S7_Q3:Q1_Q1Hp+02^O1O2S7`Q3;Q1dQ1hQ1Hp+02_O1O2Q1GQ1hQ7MO2pB1000pB1000S7aQ3<Q3=Q3>Q1_Q1Hp+02aO1f1O3pB0000pB0122S7bQ3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02aO1O2S7cO2pB1000pB1122S7dQ3:Q1_Q17p+02cO1O2S7eQ3;Q1dQ1hQ17p+02dO1O2Q1GQ1hQ7NO2pB1000pB1000S7fQ3<Q3=Q3>Q1_Q17p+02fO1f1O3pB0000pB0122S7gQ3<Q3=Q1dQ1hQ1]Q1_Q17p+02fO1O2S7hO2pB1000pB1122S7iQ3:Q1_Q7PO2S7jQ3;Q1dQ1hQ7QO2Q1GQ1hQ7SO2pB1000pB1000S7kQ3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02eO1O2S7lf1O3pB0000pB0122S7mQ3<Q3=Q1dQ1hQ1]Q1_Q7lO2S7nO2pB1000pB1122S7op-0Q1JQ3KQ3LO1Q3MQ3LO1Q3OQ3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ4TQ5xO7Q3cQ3TO1Q4TO8Q3dQ3ipB2123pB2124pB2125pB0126pB012Ip-0Q1JQ15Q1mf1O2Q4[pB1000pB1126pB112If0Q1GQ1[p+02fO1Q1]Q1_Q1Hp+02fO1O2O2Q1[p+02fO1p+01bO3pB2127pB212EpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212lpB212mpB212npB212oQ5wQ1Vp+02WO1Q7UQ7VQ7WQ7YQ3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ7ZQ7[Q7]Q7_Q7`Q7aQ7bQ7dQ7eQ7fQ7gQ7iQ7jQ7kQ7mQ7op-0p-0Q1JQ1JQ1JQ1JQ1JQ6rQ3LQ6sQ6tQ1JQ6uQ1JQ1AO2Q6tQ1JQ6uQ1JQ1@O2Q6tQ1Jg01TZQ1Jg01UCQ1Jg01UdQ1FO1O2Q6wO3Q6uQ1JQ1<O2S7pO3O3O3Q6xO2Q3KQ3LO1O3Q3MQ3LO1Q5QQ1JQ5Sf1Q5QQ1JQ5QQ1JQ3NQ1Jf3O2S7qf5Q6{O4f5Q5QQ1JQ5RQ1JO1f5Q5QQ1JQ6yf5Q5RQ1JO1O4O4O4O4Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q3\Q1JQ1`Q73O1O2S7rO4Q3^O7Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ7rQ3[Q3`O4Q3^O7O7S7sQ3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ5UQ4UQ3\Q1JQ6lO2S7tO4Q3^O7S7uQ3cQ3TO1Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3\Q1JQ1`Q1^Q6iO1O1O2S7vQ71Q5UO4Q3^O7O8Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q7vO4Q3^O7Q6~O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ7uQ3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]Q71Q5UO4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q7tO4Q3^O7Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ7tQ3[Q3`O4Q3^O7O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q5UO4Q3^O7Q72O7Q3cQ3TO1Q4TO8O8O8O8O8O8O8Q3dQ3ipB2123pB2124pB2125pB0126pB012HpB012SpB012TpB012UpB012IpB012Vp-0p-0Q1JQ1JQ1JQ1JQ1JQ15Q1dQ1EQ1FO1f4O2Q1df4Q1cO2O2Q1Gf2f3O2Q1IQ1Jf5f3O3pB1000Q15Q78f7O2Q1Gf4f5O2Q1IQ1Jf4f5O3Q15Q76Q1df7Q1cO2O2Q15Q76f<O2Q1dQ1hf7O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB112HpB112SpB112TpB112UpB112IpB112Vf0Q1dQ17p+02hO1Q1cO2Q1dQ1KQ18p+02fQ1Lp+02fO1O2O1S7wQ17p+02hO1O2Q1Hp+02eO1Q7wQ1Hp+02fO1Q17p+02hO1Q1Vp+02fO1p+01Hp+02^f@fIfMp+01fp+02VO>pB2127pB212EpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212lpB212mpB212npB212oS7xO2O4Q7Fg01VBQ1[p+02WO1Q1Vp+02WO1Q7xO3O6Q1dQ1hQ7FO2Q4nQ4_Q18p+02XQ1Lp+02XO1O2Q4_Q1IQ1JQ1Kf0O1Q17p+02[O1O3i2p1cpB012pp+02PQ3:Q1_Q1Hp+02XO1O2S7yQ3;Q1dQ1hQ1Hp+02YO1O2Q1GQ1hQ7XO2pB1000pB1000S7zQ3<Q3=Q3>Q1_Q1Hp+02[O1f1O3pB0000pB0122S7{Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02[O1O2O2pB1000pB1122S7|Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q7JO2S7}Q3;Q1dQ1hQ7KO2Q1GQ1hQ7^O2pB1000pB1000S7~Q3<Q3=Q3>Q1_Q7Of1O3pB0000pB0122S80Q3<Q3=Q1dQ1hQ1]Q1_Q7OO2O2pB1000pB1122S81Q3:Q1_Q1Hp+02_O1O2S82Q3;Q1dQ1hQ1Hp+02`O1O2Q1GQ1hQ7cO2pB1000pB1000S83Q3<Q3=Q3>Q1_Q1Hp+02bO1f1O3pB0000pB0122S84Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02bO1O2O2pB1000pB1122S85Q3:Q1_Q17p+02dO1O2S86Q3;Q1dQ1hQ17p+02eO1O2Q1GQ1hQ7hO2pB1000pB1000S87Q3<Q3=Q3>Q1_Q17p+02gO1f1O3pB0000pB0122S88Q3<Q3=Q1dQ1hQ1]Q1_Q17p+02gO1O2O2pB1000pB1122S89Q3:Q1_Q7QO2S8:Q3;Q1dQ1hQ7RO2Q1GQ1hQ7nO2pB1000pB1000S8;Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02fO1O2S8<f1O3pB0000pB0122S8=Q3<Q3=Q1dQ1hQ1]Q1_Q8<O2O2pB1000pB1122S8>Q1JQ1JQ3KQ3LO1Q3MQ3LO1Q5QQ1JQ5Sf1Q5RQ1JO1O4S8?Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]Q4UQ5UO4Q3^O7S8@Q3cQ3TO1Q8@O8Q3dQ3ipB2123pB2124pB2125pB0126pB012HQ1JQ1JQ5[Q1Gf1f2O2pB1000pB1126pB112Hf0Q1Hp+02gO1Q17p+02iO1fJO3pB2127pB212EpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212lpB212mpB212npB212oO1Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+02XO1O2Q1SQ1EQ1FO1Q1UQ1Hp+02XO1Q1Vp+02XO1O2S8AO2S8BO2O1S8CQ18p+02XO1Q1XQ1Yp+02XO1Q1ZQ1[p+02XO1Q1Vp+02XO1O2O2S8DQ8BQ1\p+02Zp+02XO2S8EQ1Lp+02XO1O6g01VkQ8CQ18p+02XO1Q8DQ8BQ8EQ1Lp+02XO1Q4nQ1JQ1]Q1_Q8AO2Q1JQ1GQ1hf0O2pB012GQ5wQ8AQ7yQ7zQ7{Q7|Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ7}Q7~Q80Q81Q82Q83Q84Q85Q86Q87Q88Q89Q8:Q8;Q8=Q8>p-0Q1JQ1JQ1JQ1JQ6rQ3LQ6sQ6tQ1JQ6vQ6tQ1JQ6wQ7pO3O3Q6xO2Q3KQ3LO1O3S8FQ3MQ3LO1Q5QQ1JQ5Sf1Q5QQ1JQ5RQ1JO1f3Q5QQ1JQ5RQ1JO1f4Q5QQ1JQ6zf4Q5RQ1JO1O4O4O4O4S8GQ3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ7sQ3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ6|Q4UQ3]O4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ5UQ71Q6|O4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3bQ3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q6|O4Q3^O7Q5YQ3RQ1JO1Q3SQ3TQ3TQ3Uf6O6O7Q3cQ3TO1Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ4SQ3[g01XGQ1JQ3]Q5UO3O4Q3^O7O8O8O8O8O8S8HQ3dQ3ipB2123pB2124pB2125pB0126pB012HpB012SpB012TpB012Ip-0Q1JQ1JQ1JQ1JQ15Q1dQ1EQ1FO1f3O2Q1df3Q1cO2O2S8IQ1Gf3f1O2Q1IQ1Jf3f4O3Q8IQ15Q77f8O2Q1dQ1hQ1Uf5f6O2O2pB1000pB1000pB1000pB1000pB1000pB1126pB112HpB112SpB112TpB112IS8Jf0Q1dQ17p+02iO1Q1cO2S8KQ1Hp+02fO1Q17p+02iO1Q1Vp+02gO1Q1Hp+02gO1p+01IfJfNp+01gp+02WO:S8LpB2127pB212EpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212lpB212mpB212npB212oO2Q8Bg01XjQ8AQ7yQ7zQ7{Q7|Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ7}Q7~Q80Q81Q82Q83Q84Q85Q86Q87Q88Q89Q8:Q8;Q8=Q8>p-0Q1JQ1JQ1JQ1JQ8FQ3MQ3LO1Q8GQ3PQ1JO1Q8HQ3dQ3ef0f2Q3gQ3hO4pB2123pB2124pB2125pB0126pB012HpB012SpB012TpB012IQ8JQ8LpB2127pB212EpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212lpB212mpB212npB212oO2O6Q7yQ7zQ7{Q7|Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ7}Q7~Q80Q81Q82Q83Q84Q85Q86Q87Q88Q89Q8:Q8;Q8=Q8>p-0p-0Q1JQ1JQ1JQ1JQ1JQ1JQ1JQ6rQ3LQ6sQ6tQ1JQ6uQ1JQ1CO2Q6tQ1JQ6uQ1JQ1BO2Q6tQ1JQ6vQ7pO3O3O3Q6xO2Q3KQ3LO1O3Q3MQ3LO1Q5QQ1JQ5QQ1JQ5QQ1JQ5QQ1JQ5RQ1JO1f7Q3NQ1Jf7O2O4f4Q5RQ1JO1O4f2Q6yO4f1Q5QQ1JQ5RQ1JO1f3Q5QQ1JQ3NQ1Jf6O2f7Q5RQ1JO1O4O4O4Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ4SQ3[Q6|O4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ74Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]Q4UQ3\Q1JQ5VO2S8MO4Q3^O7O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q3\Q1JQ1^Q5WO1O2S8NO4Q3^O7Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ8NQ3[Q3`O4Q3^O7O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ8MQ3[Q5UO4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3\Q1JQ4VO2S8OQ4UQ3\Q1JQ73O2S8PO4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q8PO4Q3^O7Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ8PQ3[Q3`O4Q3^O7O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3ZQ3[Q8OO4Q3^O7Q75O7Q3cQ3TO1Q3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]Q4Ug01Z>S8QQ1JQ5UQ6|O3O4Q3^O7O8O8O8O8O8O8O8Q3dQ3ipB2123pB2124pB2125pB0126pB012HpB012SpB012TpB012Ui2q4__x6pB012qi2r4__x7pB012rpB012IpB012Vp-0p-0Q1JQ1JQ1JQ1JQ1JQ1JQ1JQ1dQ1hf2O2S8RQ15f8Q1Gf1f5O2O2Q15Q1dQ1EQ1FO1f8O2Q1df8Q1cO2O2Q1df7f4O2Q1Gf7f9O2Q15Q1dQ1EQ1FO1f:O2Q1df:Q1cO2O2Q15Q1dQ1EQ1FO1f9O2f>O2Q1Gf7Q1Xf8f9O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB112HpB112SpB112TpB112UpB112qpB112rpB112IpB112Vf0Q8KQ1dQ1hQ1Lp+02gO1O2Q1Hp+02fO1Q1Hp+02gO1Q1]Q1_Q17p+02iO1O2Q17p+02iO1Q1ZQ1[p+02gO1Q1Vp+02gO1O2Q1Yp+02gO1Q1Lp+02gO1f?f@p+01IfFfJp+01gp+02WO@pB2127pB212EpB212ZpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212lpB212mpB212npB212oO8O6i2s3HsrpB212si2t6HlowltpB212tQ1Lp+02UO1fWO6Q18p+02UO1fXO6i2u3HlbpB012upB012cf1f0O2n2001000000121000000pB012LpB012if1f0O2n2001000000121000000pB012Li2v3HrlpB012vf1f0O2n2011000000121000000pB012LpB012kf1f0O2n2011000000121000000pB012Lf0O1n211100000021100011000i2w5Hle15pB212wi2x6HmodltpB212xpB012epB012gf1f0O2n2001000000121000000pB012Li2y4Hnx'pB012yf1f0O2n2001000000121000000pB012Li2z4Hrl'pB012zf1f0O2n2011000000121000000pB012Li2{3Hd'pB012{f1f0O2n2011000000121000000pB012Lf0O1n211100000021100011000i2|3HltpB012|O4pB012fi2}4HtblpB012}f1f0O2n2101000000121000000pB012Lf0O1Q4^Q4_Q4_Q15Q1IQ4\Q18p+01jO1Q4`Q4fQ1Lp+01jO1f0O3O3Q15Q1IQ1JQ1Kf0O1Q17p+01mO1O3Q1GQ17p+01mO1Q1Hp+01jO1O2O2O2pB012FO2Q4^Q4_Q4_Q15Q1IQ4\Q18p+01kO1Q4`Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01lO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01lO1Q1Vp+01lO1O2O2S8SO2O1Q18p+01lO1Q1XQ1Yp+01lO1Q1ZQ1[p+01lO1Q1Vp+01lO1O2O2Q8SQ1\p+01np+01lO2O5Q1Lp+01kO1f0O3O3Q15Q1IQ1JQ1Kf0O1Q17p+01nO1O3Q1GQ17p+01nO1Q1Hp+01kO1O2O2O2pB012FQ4gf0Q4_Q15Q1IQ4\Q18p+01mO1Q4`Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+01nO1O2Q1SQ1EQ1FO1Q1UQ1Hp+01nO1Q1Vp+01nO1O2O2S8TO2O1Q18p+01nO1Q1XQ1Yp+01nO1Q1ZQ1[p+01nO1Q1Vp+01nO1O2O2Q8TQ1\p+020p+01nO2O5Q1Lp+01mO1f0O3O3Q15Q1IQ1JQ1Kf0O1Q17p+020O1O3Q1GQ17p+020O1Q1Hp+01mO1O2O2O2Q15Q1IQ4\Q18p+01nO1Q4`Q4pQ1Lp+01nO1f1O3O3Q15Q1IQ1JQ1Kf1O1Q17p+021O1O3Q4lO2Q14p+022p+021p+01oO3f0Q1IQ4\Q18p+020O1Q4`Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+021O1O2Q1SQ1EQ1FO1Q1UQ1Hp+021O1Q1Vp+021O1O2O2S8UO2O1Q18p+021O1Q1XQ1Yp+021O1Q1ZQ1[p+021O1Q1Vp+021O1O2O2Q8UQ1\p+023p+021O2O5Q1Lp+020O1f3O3O3Q15Q1IQ1JQ1Kf4O1Q17p+024O1O3Q5^O2Q15Q1IQ1JQ1Kf5O1Q17p+025O1O3Q1GQ17p+025O1Q1Hp+022O1O2Q14p+026p+025p+023O3f0Q1IQ1JQ1Kf7O1Q17p+027O1O3Q5bQ1uQ15Q1IQ1JQ1Vp+026O1Q1hO3Q15Q1IQ1JQ1Tp+026O1Q17p+029O1O3Q15Q1IQ1JQ1Yp+026O1Q1hO3Q15Q1IQ1JQ1Lp+026O1Q2ZO3Q1dQ1Hp+026O1Q17p+029O1O2O2O2O2O2Q15Q1IQ1JQ1Vp+026O1Q17p+029O1O3Q15Q1GQ17p+029O1Q1Hp+026O1O2Q15Q1dQ1]Q1_Q17p+029O1O2S8VQ1Yp+026O1O2Q15Q1IQ1JQ1Lp+026O1Q2\Q1[p+026O1Q8VO2O3Q15Q1dQ1EQ1FO1Q4uO2Q1dQ4uQ17p+029O1O2O2O2O2O2O2Q1gg01ZaS8WQ17p+02:O1Q1Lp+027O1Q19Q1:Q1DQ1EQ1FO1p+029O3S8Xp+027O2S8YO3O1f?Q15Q1IQ1JQ1Vp+027O1Q1hO3Q15Q4wQ15Q1IQ1JQ1Yp+027O1Q1hO3Q15Q1IQ1JQ1Lp+027O1Q2ZO3Q1dQ1Hp+027O1Q17p+02:O1O2O2O2O2O2Q15Q1IQ1JQ1Vp+028O1Q1hO3Q15Q1IQ1JQ1Tp+028O1Q17p+02;O1O3Q4xO2Q1gQ8WQ17p+02<O1Q1Lp+029O1Q19Q1:Q1DQ1EQ1FO1p+02;O3p+029O2O3O1S8Zf0Q1IQ1JQ1Vp+02:O1Q1hO3Q15Q1IQ1JQ1Tp+02;O1Q17p+02>O1O3Q15Q4zQ15Q1IQ1JQ1Lp+02;O1Q2ZO3Q1dQ1Hp+02;O1Q17p+02>O1O2O2O2O2Q15Q1IQ1JQ1Tp+02<O1Q17p+02?O1O3Q15Q1IQ1JQ1Yp+02<O1Q1hO3Q4{O2Q1gQ8WQ17p+02@O1Q1Lp+02=O1Q19Q1:Q1DQ1EQ1FO1p+02?O3p+02=O2O3O1S8[f0Q1IQ1JQ1Tp+02>O1Q17p+02AO1O3Q15Q1IQ1JQ1Yp+02?O1Q1hO3Q15Q4}Q1dQ1Hp+02?O1Q17p+02BO1O2O2O2Q15Q1IQ1JQ1Yp+02@O1Q1hO3Q15Q1IQ1JQ1Lp+02@O1Q2ZO3Q4~O2Q1gQ8WQ17p+02DO1Q1Lp+02AO1Q19Q1:Q1DQ1EQ1FO1p+02CO3p+02AO2O3O1S8\f0Q1IQ1JQ1Yp+02BO1Q1hO3Q15Q1IQ1JQ1Lp+02CO1Q2ZO3Q1dQ1Hp+02CO1Q17p+02FO1O2O2Q15Q6HQ1dQ1Hp+02DO1Q17p+02GO1O2Q1gQ8WQ17p+02HO1Q1Lp+02EO1Q19Q1:Q1DQ1EQ1FO1p+02GO3p+02EO2O3O1S8]f0Q6LQ1dQ1Hp+02GO1Q17p+02JO1O2Q5>Q5?Q5@Q5BQ3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q5KO2S8^Q3;Q1dQ1hQ5MO2Q1GQ1hQ6CO2pB1000pB1000S8_Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02RO1O2S8`f1O3pB0000pB0122S8aQ3<Q3=Q1dQ1hQ1]Q1_Q8`O2S8bO2pB1000pB1122S8cQ3:Q1_Q1Hp+02PO1O2S8dQ3;Q1dQ1hQ1Hp+02QO1O2Q1GQ1hQ1]Q1_Q1Hp+02RO1O2O2pB1000pB1000S8eQ3<Q3=Q3>Q1_Q1Hp+02SO1f1O3pB0000pB0122S8fQ3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02SO1O2S8gO2pB1000pB1122S8hQ3:Q1_Q17p+02UO1O2S8iQ3;Q1dQ1hQ17p+02VO1O2Q1GQ1hQ1]Q1_Q17p+02WO1O2O2pB1000pB1000S8jQ3<Q3=Q3>Q1_Q17p+02XO1f1O3pB0000pB0122S8kQ3<Q3=Q1dQ1hQ7GO2pB1000pB1122S8lQ3:Q1_Q1UQ1cQ1Hp+02TO1O2O2S8mQ3;Q1dQ1hQ1UQ1cQ1Hp+02UO1O2O2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+02VO1O2O2O2pB1000pB1000S8nQ3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02WO1O2S8of1O3pB0000pB0122S8pQ3<Q3=Q1dQ1hQ1]Q1_Q8oO2O2pB1000pB1122S8qp-0Q1JQ1JQ3KQ3LO1Q3MQ3LO1Q5QQ1JQ5Tf1Q5RQ1JO1O4Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]Q4UQ8NO4Q3^O7Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ8NQ3[Q3]O4Q3^O7Q3cQ3TO1Q5ZO8O8Q3dQ3ipB2123pB2124pB2125pB0126pB012HpB012IQ5\f0Q1gQ8WQ17p+02ZO1Q1Lp+02WO1Q19Q1:Q1DQ1EQ1FO1p+02YO3p+02WO2O3O1Q1Hp+02WO1Q17p+02ZO1fQf?O5pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB012JpB012Kf1f0O2n2101000000121000000pB012LpB012Mf1f0O2n2011000000121000000pB012LpB012Nf1f0O2n2011000000121000000pB012LpB012Of1f0O2n2011000000121000000pB012Lf0O1Q15Q1IQ1JQ1Vp+027O1Q17p+02:O1O3Q15Q5eQ15Q1dQ1]Q1_Q17p+02:O1O2S8rQ1Yp+027O1O2Q15Q1IQ1JQ1Lp+027O1Q2\Q1[p+027O1Q8rO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+027Q1Lp+027O1O2O1S8sO2Q1dQ8sQ17p+02:O1O2O2O2O2O2O2Q15Q1IQ1JQ1Vp+028O1Q17p+02;O1O3Q15Q1GQ17p+02;O1Q1Hp+028O1O2Q5hO2Q8Zf0Q1IQ1JQ1Vp+02:O1Q17p+02=O1O3Q15Q1GQ17p+02>O1Q1Hp+02;O1O2Q15Q5lQ15Q1IQ1JQ1Lp+02;O1Q2\Q1[p+02;O1Q5kO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02;Q1Lp+02;O1O2O1S8tO2Q1dQ8tQ17p+02>O1O2O2O2O2O2Q15Q1GQ17p+02?O1Q1Hp+02<O1O2Q15Q1dQ5mQ1Yp+02<O1O2Q5oO2Q8[f0Q1GQ17p+02AO1Q1Hp+02>O1O2Q15Q1dQ5qQ1Yp+02?O1O2Q15Q5rQ15Q1dQ1EQ1FO1Q1KQ18p+02?Q1Lp+02?O1O2O1S8uO2Q1dQ8uQ17p+02BO1O2O2O2O2Q15Q1dQ1]Q1_Q17p+02CO1O2S8vQ1Yp+02@O1O2Q15Q1IQ1JQ1Lp+02@O1Q2\Q1[p+02@O1Q8vO2O3Q5tO2Q8\f0Q1dQ6GQ1Yp+02BO1O2Q15Q1IQ1JQ1Lp+02CO1Q2\Q1[p+02CO1Q6IO2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02CQ1Lp+02CO1O2O1S8wO2Q1dQ8wQ17p+02FO1O2O2O2Q15Q1IQ1JQ1Lp+02DO1Q2\Q1[p+02DO1Q7;O2O3Q15Q6KQ1dQ6JQ17p+02GO1O2O2Q8]f0Q1IQ1JQ1Lp+02FO1Q2\Q1[p+02FO1Q1]Q1_Q17p+02IO1O2O2O3Q15Q1dQ1EQ1FO1Q1KQ18p+02GQ1Lp+02GO1O2O1S8xO2Q1dQ8xQ17p+02JO1O2O2Q4nQ1JQ2WQ2XQ1QQ1Hp+02HO1O1Q1[p+02HO1O2Q1]Q1_Q55O2O2S8yQ1JQ1gQ1dQ2WQ1XQ2XQ1QQ17p+02LO1O1S8zQ1Lp+02IO1O2Q1EQ1FO1O2Q1]Q1_Q1UQ1cQ17p+02LO1O2O2S8{O2f0O2O1pB012GQ4nQ1JQ2\Q1[p+02HO1Q7>O2S8|Q1JQ1gQ1dQ2WQ1XQ2XQ8zf0O2Q1EQ1FO1O2Q8{O2Q2WQ2XQ1QQ1Hp+02IO1O1Q1[p+02IO1O2Q1]Q1_Q57O2O2O2O1pB012Gg01\8Q17p+02KO1Q1Hp+02HO1Q1[p+02HO1Q5>Q5?Q5@Q5BQ3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ8^Q8_Q8aQ8cQ8dQ8eQ8fQ8hQ8iQ8jQ8kQ8lQ8mQ8nQ8pQ8qp-0Q1JQ1JQ3KQ3LO1Q3MQ3LO1Q8?Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ8@Q3cQ3TO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ3_Q5ZO7Q3cQ3TO1Q3VQ3RQ1JO1Q3SQ3TQ3TQ3UQ4TQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ3]Q3[Q5UO4Q3^O7O7O8O8Q3dQ3ipB2123pB2124pB2125pB0126pB012HpB012Ip-0Q1JQ1JQ5[Q15Q3jf3O2Q15Q8RQ1df2f3O2O2pB1000pB1000pB1126pB112HpB112If0Q1dQ17p+02ZO1Q1cO2Q1Hp+02WO1Q17p+02ZO1fHp+02HO5pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EQ5>Q5?Q5@Q5BQ3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ8^Q8_Q8aQ8cQ8dQ8eQ8fQ8hQ8iQ8jQ8kQ8lQ8mQ8nQ8pQ8qQ6EQ6Ff0Q1dQ1EQ1FO1Q1Hp+02WO1O2Q1Hp+02WO1fyO3pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EffO6Q1GQ8yQ2WQ1XQ2XQ1QQ17p+02KO1O1Q8|O2Q1EQ1FO1O2Q1]Q1_Q1UQ1cQ17p+02KO1O2O2O2O2Q66Q67Q68Q69Q3?Q3@Q3AQ3BQ3CQ3DQ3EQ3FQ3:Q1_Q5MO2Q3;Q1dQ1hQ6AO2Q1GQ1hQ8bO2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02SO1O2S8}f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q8}O2O2pB1000pB1122Q3:Q1_Q1Hp+02QO1O2Q3;Q1dQ1hQ1Hp+02RO1O2Q1GQ1hQ8gO2pB1000pB1000Q3<Q3=Q3>Q1_Q1Hp+02TO1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q1Hp+02TO1O2O2pB1000pB1122Q3:Q1_Q1UQ1cQ17p+02VO1O2O2Q3;Q1dQ1hQ1UQ1cQ17p+02WO1O2O2Q1GQ1hQ1]Q1_Q1UQ1cQ17p+02XO1O2O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ17p+02YO1O2S8~f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q8~O2O2pB1000pB1122Q3:Q1_Q17p+02XO1O2Q3;Q1dQ1hQ17p+02YO1O2Q1GQ1hQ6YO2pB1000pB1000Q3<Q3=Q3>Q1_Q17p+02[O1f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q17p+02[O1O2O2pB1000pB1122Q3:Q1_Q8oO2Q3;Q1dQ1hQ1UQ1cQ1Hp+02XO1O2O2Q1GQ1hQ1]Q1_Q1UQ1cQ1Hp+02YO1O2O2O2pB1000pB1000Q3<Q3=Q3>Q1_Q1UQ1cQ1Hp+02ZO1O2S90f1O3pB0000pB0122Q3<Q3=Q1dQ1hQ1]Q1_Q90O2S91O2pB1000pB1122Q1JQ1JQ1JQ1JQ3KQ3LO1Q3MQ3LO1Q5QQ1JQ5QQ1JQ6zf2Q5RQ1JO1O4f1Q7qO4Q3PQ1JO1Q3QQ3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1Jg01]ZS92Q1JQ6|Q8OO3S93Q4UQ92Q1JQ8QQ1JQ3]Q3ZO3Q5UO3S94O4Q3^O7Q3cQ3TO1g01^=Q3RQ1JO1Q3SQ3TQ3TQ3UQ3WQ3RQ1JO1Q3SQ3TQ3TQ3UQ3XQ1JQ94Q3[Q93O4Q3^O7O6O8Q3dQ3ipB2123pB2124pB2125pB0126pB012HpB012SpB012TQ1JQ1JQ1JQ1JQ1GQ2Wf2f3O2Q2WQ1Xf0Q1EQ1FO1O2f1O2O2Q1dQ2WQ1Xf1Q1EQ1FO1O2f2O2Q2Wf3f4O2O2Q79pB1000pB1000pB1126pB112HpB112SpB112Tf0Q91Q2XQ1QQ1Hp+02ZO1O1Q1[p+02ZO1O2Q1]Q1_Q1UQ1cQ17p+02]O1O2O2Q2XQ1QQ17p+02]O1O1Q6]O2fAO5pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212ZpB212[i2~4Hlt2pB212~Q1Lp+02HO1f1O6Q19Q1:Q1DQ1EQ1FO1p+02JO3p+02HO2S95fVO6Q1gQ8WQ17p+02KO1Q1Lp+02HO1Q95O3O1epB012epB012gf1f0O2n2001000000121000000pB012LpB012yf1f0O2n2001000000121000000pB012LpB012zf1f0O2n2011000000121000000pB012LpB012{f1f0O2n2011000000121000000pB012Lf0O1n211100000021100011000Q1gQ8WQ17p+029O1Q1Lp+026O1Q19Q1:Q1DQ1EQ1FO1p+028O3p+026O2O3O1Q4iQ16Q17p+02:O1Q18p+027O1Q8YO3Q5eQ1IQ1JQ5gQ17p+02;O1O3pB1000Q4nQ4\Q4`Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+028O1O2Q1SQ1EQ1FO1Q1UQ1Hp+028O1Q1Vp+028O1O2O2S96O2O1Q18p+028O1Q1XQ1Yp+028O1Q1ZQ1[p+028O1Q1Vp+028O1O2O2Q96Q1\p+02:p+028O2O5S97Q1Lp+027O1f:O3Q4\Q16Q17p+02;O1f0Q19Q1:Q1DQ1EQ1FO1p+02:O3p+028O2O3pB012Gg01^aQ17p+02:O1Q97Q8YQ1Lp+027O1f:Q4nQ1JQ1XQ19Q8Xp+028O2Q1]Q1_Q1UQ1cQ1Hp+028O1O2O2O2Q1JQ16Q17p+02;O1Q1PQ1QQ1RQ1SQ1EQ1FO1Q1Tp+029O1O2Q1SQ1EQ1FO1Q1UQ1Hp+029O1Q1Vp+029O1O2O2S98O2O1Q18p+029O1Q1XQ1Yp+029O1Q1ZQ1[p+029O1Q1Vp+029O1O2O2Q98Q1\p+02;p+029O2O5S99f0O3pB012Gp+01nQ8Yf]O6f0O7Q18p+027O1f6O6Q5eQ4nQ4\Q4`Q99Q1Lp+028O1f;O3Q4\Q1IQ1JQ1Kf0Q1Lp+029O1O1O1Q17p+02<O1O3pB012GQ4nQ4_f;Q4_Q1IQ1JQ1Kf0O1Q17p+02<O1O3pB012pf3Q4`Q99Q1Lp+028O1f;Q1Lp+028O1O4g01`FQ99Q1Lp+028O1f;O3O6Q18p+028O1f7O6pB012OO4i308HnotdonepB2130i314Hlt'pB0131i323HbepB0132f1f0O2n2001000000121000000pB012LpB012}f1f0O2n2101000000121000000pB012LpB012Ff1f0O2i331xn2011000000121133000pB012Lf0O1n211100000021100011000i341opB2134i357Hphase'pB0135i365Hcov'pB0136f1f0O2n2011000000121000000pB012Li376Hpos''pB0137f1f0O2n2111000000121000000pB012LpB012Mf1f0O2n2111000000121000000pB012LpB012Nf1f0O2n2011000000121000000pB012LpB012Of1f0O2n2011000000121000000pB012Li386Hhuff'pB0138f1f0O2n2011000000121000000pB012Li395Hlen'pB0139f1f0O2n2011000000121000000i3:2c0pB213:i3;5Hpos'pB213;i3<6HphasepB013<i3=4HcovpB013=f1f0O2n2011000000121000000pB012Li3>4HpospB013>f1f0O2n2111000000121000000pB012Li3?4HcntpB013?f1f0O2n2111000000121000000pB012Li3@5HwinUpB013@f1f0O2n2011000000121000000pB012Li3A5HwinLpB013Af1f0O2n2011000000121000000pB012Li3B5HhuffpB013Bf1f0O2n2011000000121000000pB012Li3C4HlenpB013Cf1f0O2n2011000000121000000i3D7HrootmxpB013Di3E5HcasepB013Ef1f0O2n2101000000121000000pB012Li3F6HupperpB013Ff1f0O2n2011000000121000000pB012Li3G5HworkpB013Gf1f0O2n2011000000121000000pB012Li3H5Hcnt0pB013Hf1f0O2n2011000000121000000pB012Li3I5HlenspB013If1f0O2n2011000000121000000pB012Li3J6HcodespB013Jf1f0O2n2011000000121000000pB012Li3K3HnnpB013Kf1f0O2n2011000000121000000pB012Li3L4HmxzpB013Lf1f0O2n2011000000121000000pB012Li3M5HmxnzpB013Mf1f0O2n2011000000121000000pB012Li3N3HmxpB013Nf1f0O2n2011000000121000000pB012Li3O5HmaskpB013Of1f0O2n2011000000121000000pB012Li3P5HrootpB013Pf1f0O2n2011000000121000000i3Q5Hinv2pB213Qi3R5Hctx2pB213Ri3S5Hinv'pB213Si3T5HfillpB213Ti3U5HsteppB013UpB012di3V3HcdpB013Vf1f0O2n2001000000121000000pB012Li3W4HinvpB013Wi3X4HctxpB013Xi3Y3st'pB013Yi3Z2stpB013Zi3[4cnt0pB013[pB012po").
Qed.

(** THE EXIT.  Two arms, and they close differently: for a COMPLETE code the
    position reaches [2 ^ 15], the reversed counter must have wrapped, so
    [it_finish] is the identity and the clause at the full position IS the
    consumer's statement.  For the one incomplete code zlib accepts the root is
    1 and the coverage bound already forces both widths to 1, so replication is
    immediate and no clause is needed there at all. *)
Lemma repl_step_break : forall c cnt0 st st1,
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> ReplSt c cnt0 st ->
  it_step c st = ItBreak st1 ->
  RootReplicated (it_finish st1) (x_root c).
Proof.
  intros c cnt0 st st1 Hctx Hinv [Hcd Hptr] Hstep.
  pose proof (repl_after_fill c cnt0 st Hctx Hinv Hcd Hptr) as Hfill.
  pose proof (cov_step_break c cnt0 st st1 Hctx Hinv Hstep) as Hbits.
  pose proof Hctx as Hctx2. pose proof Hinv as Hinv2.
  destruct Hctx as (Hroot & Hmask & Hmx & Hmxnz & Hmxz & Hnn & Hcodes & Hlens
                    & Hcnt0 & Hwork & Hupper & Hcase & Hrootmx).
  destruct Hinv as (Hlen & Hhuff & HwinL & HwinU & Hcnt & Hpos & Hcov & Hphase).
  destruct Hcase as [Hfull | [Hmx1 Hhalf]].
  - (* COMPLETE *)
    destruct (step_break_cond c st st1 Hstep) as [Hhit Hmxeq].
    destruct (step_shape_break c st st1 ltac:(lia) Hstep)
      as (Htbl & Hh1 & Hlen1 & Hdrop1 & Hnext1).
    (* every count is exhausted at the break, so the position is the whole mass *)
    assert (Hcnt1 : forall l, 1 <= l <= 15 ->
              zset (s_count st) (s_len st) (s_count st (s_len st) - 1) l = 0).
    { intros l Hl. unfold zset.
      destruct (Z.eqb_spec l (s_len st)) as [->|Hne].
      - unfold zset in Hhit. rewrite Z.eqb_refl in Hhit. exact Hhit.
      - rewrite (Hcnt l Hl).
        destruct (Z.ltb_spec l (s_len st)) as [H1|H1]; [reflexivity|].
        destruct (Z.eqb_spec l (s_len st)) as [H2|H2]; [contradiction|].
        apply Hmxz. lia. }
    assert (Hmass0 : it_mass 15%nat 1
              (zset (s_count st) (s_len st) (s_count st (s_len st) - 1)) = 0)
      by (apply it_mass_zero_on; intros i Hi; apply Hcnt1; cbn in Hi; lia).
    assert (Hposbrk : Pos (it_mass 15%nat 1 cnt0) st + 2 ^ (15 - s_len st) = 2 ^ 15).
    { rewrite <- Hfull. unfold Pos.
      rewrite <- (pos_advance (it_mass 15%nat 1 cnt0) (s_count st) (s_len st) ltac:(lia)).
      rewrite Hmass0. ring. }
    (* the reversed counter wrapped: the position could not have advanced past
       the whole table *)
    assert (Hzfull : zrev (Z.to_nat (s_len st)) (s_huff st) = 2 ^ s_len st - 1).
    { assert (Hsplit : 2 ^ 15 = 2 ^ s_len st * 2 ^ (15 - s_len st))
        by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
      assert (Hp : 0 < 2 ^ (15 - s_len st)) by (apply pow2_pos_z; lia).
      rewrite Hpos in Hposbrk. nia. }
    assert (Hhuff'' : 0 <= s_huff st < 2 ^ Z.of_nat (Z.to_nat (s_len st)))
      by (rewrite (to_nat_pow (s_len st) ltac:(lia)); exact Hhuff).
    pose proof (zrev_it_rev_incr (Z.to_nat (s_len st)) (s_huff st)
                  ltac:(lia) Hhuff'') as Hinc.
    rewrite (Z2Nat.id (s_len st)) in Hinc by lia.
    assert (Hh0 : it_rev_incr (s_huff st) (s_len st) = 0).
    { destruct Hinc as [[Hw _] | [_ Hgood]]; [exact Hw | exfalso].
      pose proof (zrev_lt (Z.to_nat (s_len st))
                    (it_rev_incr (s_huff st) (s_len st))) as Hlt.
      rewrite (to_nat_pow (s_len st) ltac:(lia)) in Hlt.
      rewrite Hzfull in Hgood. lia. }
    (* so the fix-up writes nothing *)
    assert (Hfin : it_finish st1 = s_tbl st1).
    { unfold it_finish. rewrite Hh1, Hh0, Z.eqb_refl. reflexivity. }
    rewrite Hfin, Htbl.
    apply (repl_at_full (x_root c) _ ltac:(lia)).
    apply classdone_repl.
    rewrite <- Hposbrk. exact Hfill.
  - (* INCOMPLETE-BUT-ACCEPTED: [max = 1], hence [root = 1], hence every root
       width is 1 by the coverage bound and replication needs no geometry *)
    intros i j Hi Hj Hmod.
    pose proof (Hbits i Hi) as Hbi.
    pose proof (Hbits j Hj) as Hbj.
    lia.
Qed.

(** THE LOOP.  Bookkeeping: both per-step lemmas above are stated
    against the same carried state, so this is [cov_loop] with one more
    invariant threaded. *)
Lemma repl_loop : forall n c cnt0 st st1,
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> ReplSt c cnt0 st ->
  it_loop n c st = Some (ItBreak st1) ->
  RootReplicated (it_finish st1) (x_root c).
Proof.
  induction n as [|k IH]; intros c cnt0 st st1 Hctx Hinv Hrepl Hloop;
    cbn [it_loop] in Hloop; [discriminate Hloop|].
  destruct (it_step c st) as [st'|st'|t] eqn:Hs.
  - apply (IH c cnt0 st' st1 Hctx
            (cov_step_cont c cnt0 st st' Hctx Hinv Hs)
            (repl_step_cont c cnt0 st st' Hctx Hinv Hrepl Hs) Hloop).
  - injection Hloop as <-.
    apply (repl_step_break c cnt0 st _ Hctx Hinv Hrepl Hs).
  - discriminate Hloop.
Qed.

(* ######################################################################### *)
(* 6.  The prologue, and the theorem the consumer instantiates                *)
(* ######################################################################### *)

(** [it_pre]'s [PreGo] state, in the two fields the entry conditions need.  Same
    dance as [ItGTblRepl]'s [it_pre_go_tbl]: destruct the branch booleans without
    reducing them, invert the constructor with a lemma proved ON VARIABLES, take
    the field with [cbn] on a record literal. *)
Lemma it_pre_go_start : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st ->
  s_huff st = 0 /\ s_next st = 0.
Proof.
  intros ty lens codes root0 t0 c st H.
  unfold it_pre in H. cbv zeta in H.
  destruct (Z.eqb (it_findmax 15%nat MAXBITS (it_count (Z.to_nat codes) 0 lens zzero)) 0);
    [discriminate H|].
  destruct (it_kraft 15%nat 1 1 (it_count (Z.to_nat codes) 0 lens zzero)) as [lft|];
    [|discriminate H].
  destruct (it_incomplete ty lft _); [discriminate H|].
  destruct (it_enough ty _); [discriminate H|].
  apply prego_inj_st in H. rewrite <- H. cbn [s_huff s_next].
  split; reflexivity.
Qed.

(** The entry condition, and it is the cheap end: the initial position is 0, so
    the clause is vacuous, and the initial state cannot be in the sub-table phase
    because that phase needs [2 ^ root <= next] and [next] starts at 0.  (The
    second half is why [it_pre_go_start] reads [s_next] as well as [s_huff]:
    [CovInv]'s phase disjunction alone does not say which side the start is on.) *)
Lemma repl_pre : forall ty lens codes root0 t0 c st,
  0 <= codes ->
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  1 <= root0 <= 15 ->
  it_pre ty lens codes root0 t0 = PreGo c st ->
  ReplSt c (sw_cnt lens codes) st.
Proof.
  intros ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre.
  destruct (cov_pre ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre)
    as [Hctx Hinv].
  destruct (it_pre_go_start ty lens codes root0 t0 c st Hpre) as [Hh Hnx].
  destruct Hctx as (Hroot & _).
  destruct Hinv as (Hlen & Hhuff & _ & _ & _ & Hpos & _ & Hphase).
  assert (Hp0 : Pos (it_mass 15%nat 1 (sw_cnt lens codes)) st = 0).
  { rewrite Hpos, Hh, zrev_zero. ring. }
  split.
  - rewrite Hp0. apply classdone_zero. lia.
  - intros Hlt. exfalso.
    destruct Hphase as [(_ & _ & _ & _ & Hlr) | (_ & _ & Hnx2 & _ & _)]; [lia|].
    assert (0 < 2 ^ x_root c) by (apply pow2_pos_z; lia).
    rewrite Hnx in Hnx2. lia.
Qed.

(** THE MAIN RESULT, in [it_covers_root_pos]'s shape: root-table replication for
    every accepted [inflate_table] call.  This is obligation (b)
    reduced to their own words — no premise on the caller's table, and none on
    the code set beyond what [it_wf] already gives.

    The [PreEmpty] arm is not a formality: the [max = 0] path writes two
    invalid-code markers and returns [*bits = 1], and both entries have width 1,
    so replication holds there for a different reason than in the loop.  A
    theorem stated only for the loop would leave the empty-code call — which the
    decoder does make — outside its scope. *)
Theorem it_repl_root : forall ty lens codes root0 t0 out,
  0 <= codes ->
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  1 <= root0 <= 15 ->
  it_model ty lens codes root0 t0 = Some out ->
  o_ret out = 0 ->
  RootReplicated (o_tbl out) (o_bits out).
Proof.
  intros ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hmodel Hret.
  unfold it_model in Hmodel.
  destruct (it_pre ty lens codes root0 t0) as [ | temp | | c st] eqn:Hpre.
  - (* PreErr *) injection Hmodel as <-. cbn in Hret. lia.
  - (* PreEmpty *)
    rewrite (it_pre_empty_shape ty lens codes root0 t0 temp Hpre) in Hmodel.
    injection Hmodel as <-. cbn [o_tbl o_bits].
    intros i j Hi Hj Hmod.
    assert (Hb : forall k, 0 <= k < 2 ^ 1 ->
              c_bits (tset (tset t0 0 (mkCodeT 64 1 0)) 1 (mkCodeT 64 1 0) k) = 1).
    { intros k Hk. change (2 ^ 1) with 2 in Hk.
      destruct (Z.eq_dec k 1) as [->|H1].
      - rewrite tset_same, bits_mkCodeT by lia. reflexivity.
      - rewrite tset_other by lia.
        assert (Hk0 : k = 0) by lia. rewrite Hk0.
        rewrite tset_same, bits_mkCodeT by lia. reflexivity. }
    rewrite (Hb i Hi), (Hb j Hj). reflexivity.
  - (* PreOver *) injection Hmodel as <-. cbn in Hret. lia.
  - (* PreGo *)
    destruct (cov_pre ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre)
      as [Hctx Hinv].
    pose proof (repl_pre ty lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre) as Hrepl.
    destruct (it_loop (S (Z.to_nat codes)) c st) as [[st'|st'|tt]|] eqn:Hloop;
      try discriminate Hmodel;
      injection Hmodel as <-;
      try (cbn in Hret; lia).
    cbn [o_tbl o_bits].
    apply (repl_loop (S (Z.to_nat codes)) c (sw_cnt lens codes) st st'
             Hctx Hinv Hrepl Hloop).
Qed.

(** And the DIRECTIONAL form the fetch loop instantiates ([k] quantified,
    not fixed at the entry's width), chained through the reduction in [ItGTblRepl]
    whose positivity premise is [it_covers_root_pos]'s conclusion — so the
    consumer pays nothing extra for it. *)
Corollary it_prefixdet_root : forall ty lens codes root0 t0 out,
  0 <= codes ->
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  1 <= root0 <= 15 ->
  it_model ty lens codes root0 t0 = Some out ->
  o_ret out = 0 ->
  RootPrefixDet (o_tbl out) (o_bits out).
Proof.
  intros ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hmodel Hret.
  apply root_repl_gives_prefixdet.
  - intros i Hi.
    pose proof (it_covers_root_pos ty lens codes root0 t0 out
                  Hcodes Hlens Hroot0 Hmodel Hret i Hi). lia.
  - exact (it_repl_root ty lens codes root0 t0 out Hcodes Hlens Hroot0 Hmodel Hret).
Qed.

(* ######################################################################### *)
(* 7.  AN INSTANTIATION WITNESS, AT A NON-DIAGONAL PAIR                       *)
(* ######################################################################### *)

(** The non-vacuity gate, sharpened for THIS statement.  [ItGTblCover]'s witness
    ([lens_two_ones], root 1) cannot serve here: at root 1 with both widths 1,
    [RootReplicated]'s hypothesis [i mod 2 = j mod 2] forces [i = j], so that
    call would only ever instantiate the reflexive case and a theorem that said
    nothing about distinct indices would pass it.  An insensitive
    instance measures the instrument, not the claim.

    So the witness is a code with a SHORT code in it — [1;2;2] at [root0 = 2],
    complete by Kraft — where the one-bit code occupies root indices 0 AND 2.
    Computed: [o_ret = 0], [o_bits = 2],
    entries [(bits,val) = (1,1);(2,2);(1,1);(2,3)].  The pair [(0,2)] is distinct,
    its hypothesis genuinely holds, and the conclusion below is taken FROM the
    theorem rather than from the table dump. *)
Definition lens_one_two_two : zarr := zlist [1;2;2].

Example it_repl_root_instantiated :
  exists out,
    it_model CT_DISTS lens_one_two_two 3 2 tnone = Some out
    /\ o_ret out = 0
    /\ o_bits out = 2
    /\ c_bits (o_tbl out 0) = 1
    /\ 0 mod 2 ^ (c_bits (o_tbl out 0)) = 2 mod 2 ^ (c_bits (o_tbl out 0))
    /\ c_bits (o_tbl out 2) = c_bits (o_tbl out 0).
Proof.
  assert (H3 : 0 <= 3) by lia.
  assert (Hr2 : 1 <= 2 <= 15) by lia.
  assert (Hlens : forall i, 0 <= i < 3 -> 0 <= lens_one_two_two i <= 15).
  { intros i Hi. assert (Hd : i = 0 \/ i = 1 \/ i = 2) by lia.
    destruct Hd as [H0 | [H1 | H2]].
    - rewrite H0. assert (E : lens_one_two_two 0 = 1) by reflexivity. rewrite E. lia.
    - rewrite H1. assert (E : lens_one_two_two 1 = 2) by reflexivity. rewrite E. lia.
    - rewrite H2. assert (E : lens_one_two_two 2 = 2) by reflexivity. rewrite E. lia. }
  destruct (it_model CT_DISTS lens_one_two_two 3 2 tnone) as [out|] eqn:E;
    [|vm_compute in E; discriminate].
  exists out. split; [reflexivity|].
  assert (Hret : o_ret out = 0)
    by (vm_compute in E; injection E as E'; rewrite <- E'; reflexivity).
  split; [exact Hret|].
  assert (Hbits : o_bits out = 2)
    by (vm_compute in E; injection E as E'; rewrite <- E'; reflexivity).
  split; [exact Hbits|].
  assert (Hb0 : c_bits (o_tbl out 0) = 1)
    by (vm_compute in E; injection E as E'; rewrite <- E'; vm_compute; reflexivity).
  split; [exact Hb0|].
  split; [rewrite Hb0; reflexivity|].
  (* the equality is the THEOREM's output, at a pair of distinct indices *)
  apply (it_repl_root CT_DISTS lens_one_two_two 3 2 tnone out H3 Hlens Hr2 E Hret 0 2).
  - rewrite Hbits. change (2 ^ 2) with 4. lia.
  - rewrite Hbits. change (2 ^ 2) with 4. lia.
  - rewrite Hb0. reflexivity.
Qed.

Print Assumptions classdone_repl.
Print Assumptions unitdone_le.
Print Assumptions unit_pos_lower.
Print Assumptions unit_not_done_zero.
Print Assumptions classdone_zero.
Print Assumptions classdone_tset_undone.
Print Assumptions class_unit_window.
Print Assumptions pos_in_root_unit.
Print Assumptions class_window_z.
Print Assumptions unit_cross_short_z.
Print Assumptions unit_cross_long_z.
Print Assumptions fill_class_hit.
Print Assumptions fill_class_miss.
Print Assumptions classdone_fill_short.
Print Assumptions classdone_fill_miss_root.
Print Assumptions pos_in_root_unit_z.
Print Assumptions step_shape.
Print Assumptions step_shape_cont.
Print Assumptions step_shape_break.
Print Assumptions it_step_cnt_all.
Print Assumptions step_pos_advance_cont.
Print Assumptions step_pos_advance_break.
Print Assumptions step_break_cond.
Print Assumptions repl_after_fill.
Print Assumptions repl_step_cont.
Print Assumptions repl_step_break.
Print Assumptions repl_loop.
Print Assumptions it_pre_go_start.
Print Assumptions repl_pre.
Print Assumptions it_repl_root.
Print Assumptions it_prefixdet_root.
Print Assumptions it_repl_root_instantiated.
