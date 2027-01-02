(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.ItGTblReplLoop — the replication invariant, round the loop

    [ItGTblReplInv] pinned both ENDS of the induction ([repl_at_zero],
    [repl_at_full]) and validated the mid-loop clause's shape against the
    consumer's statement.  This file rides it round [it_loop]'s fixpoint and
    lands on huffman-id's obligation (b): [RootReplicated] for the root table of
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
        landed, but the loop does not need them: class disjointness arrives from
        the position geometry through the completeness clause.  Recorded because
        it revises my own price: the "PRESERVED half" I costed as the
        prefix-freeness argument is not what the fixpoint asks for.

    ONE STRENGTHENING OF THE CARRIED STATE, and it is forced by the sub-table
    phase.  When the last code of a sub-table is placed, a ROOT unit completes
    without any root entry being written — the entry that becomes done is the
    sub-table POINTER, written on an earlier trip.  [ClassDone] then owes that
    index's class, which is a singleton exactly when the pointer's width is
    [root].  [CovInv]'s phase-2 clause gives only [1 <= c_bits <= root], so this
    file carries the exact form as a second conjunct ([ReplSt]).  It is cheap —
    the pointer is written by [mkCodeT _ (x_root c) _] — but it is not free, and
    a version of this file that assumed [CovInv] sufficed would fail in exactly
    the arm the incomplete-code fix-up lives in.

    GTBL-ARMS, 2026-08-18.  Scratch; not landed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ItGTblRev ItGTblGeom ItGTblSortWin ItGTblCover ItGTblRepl
  ItGTblReplInv.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGTblReplLoop () := KReplay.lz_vm "##zCI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00C!t-q4Base4zarr!u/{4ItSt00C8!t,b;ItGTblCover8CovCtxOk!s|p6CovInv!szd>!sz%ReplLoop6ReplStI47Corelib4Init5Logic3and!v:f!t@29ClassDoneC!xCz6x_root!t,{5s_tbl!xKp3Pos!swd:!sw%Geom7it_massK!xE19Datatypes3nat02!sEA1!sE,7Numbers7BinNums1Z!sc/!sD38positive03C56Stdlib6ZArith6BinInt1Z2l!wf~_len!{882eq00I!uM?!#4qw6c_bits!ug~low!#5yz6ItStep!v8t!t/+7it_stepK!u7~tep01!#4xr?repl_after_fill!v?~!t-%!|[;6to_nat!sF<3div!sc=shift!u3|6s_curr!tj=sub!tJ~drop!tJ=add!tJ~next!w=Br!tM~huff!zQ~_here!vy=pow!#8pF!#9=G1!#<[o=cov_step_con!wg=2l!#@/~mask!#8^{x_maxC!#CY7not!#=m?1!yH|x_codes!vr~len!#A|d=!y@%SortWin6sw_cnt!u'~work!u'r7sw!s}$!#A98or!#IJe!t?5off!#@o~sym!zX|s_coun!#Lr2!#G4+4bool00!#5B<ltb!sC=eq!sC>mu!#Jgd9!#?|&v4zrev!#R&sBelow!#:f<modulo!#B:rEstep_pos_advance!#7S@>pow!sT$nonneg!{`84True!x5>:pow!sf&!#M/;4list01I4!sj&9micromega:ZM!s1';!t#%!u|$!#K5-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#SU<!v>%1!sF<6option02!wG<8B!uI&C!z8@CZ!sT$Checker_soundK!#Rg:!t^=!#5G$1!t:A=!t:0C!zf<4find!#N9s!~}$shap!~w%!x3I5!#U3v4ztbl!#Vl9x00I!tAwCode!#eDytset!yI83and01!#E+78eq_ind_r!#4z?3!sD@!~|G!#\=<=mod_pos_bou!z+f!#;I-:pow2!t&$z!tM=pow_le_mono_r!vB89False_ind!sE86!va%!#>h<opp!#]O<!#MA+0C5!sK+!sC&6PosDef3Pos4succ!t2<7pos_sub!#;DA2K!~v@!#;D/2!}OD5Psatz06!sOK!tLO!#8&I1!}t85!ww$!#>n=7div_pos!u0K4!#99=3Pol!#eGA!{c=?!#VI$_!t^%w2!{ep?fill_miss_below!#;ND4!tNp7!#]5$!#=`E3!#LDjReplInv8UnitDone!#:[rBpos_in_root_unit_z!uTE!#APF7!#HTsclassdone_tset_und!#qnt4Base9!t-$same".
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

(** THE BRIDGE TO THE LANDED ENDPOINT.  Everything downstream of here is already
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
    practice (Inftrees.v:'s own note, measured > 150 s; this lane lost an
    afternoon to the same class three times).  So every field this file needs is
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
           open, and [rewrite bits_mkCodeT] then has no [mkCodeT] to match —
           measured: that is exactly how this leaf first failed, and the error
           ("unable to unify x_root c with c_bits (mkCodeT ...)") named the
           SECOND conjunct while pointing at the FIRST bullet. *)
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
       deterministic — not the [repeat split] order the fleet rule warns about *)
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
  ltac2:(KReplay.run1z (kr_t_ItGTblReplLoop ()) [] "#/bzp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001PS10g002iS11Q11g004HS12f3f2O2g005^S13f4!s6$3g0072S14f5f4f3!s6$8IS15g008dS16g00:>S17f6O1g00;]S18f4!s2$=;S19g00>LS1:g00?`S1;Q!s%Lg00@?S1<O1O1O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1C!sM%!sS'Dg00@^S1Eg00A<S1FO1f5O3f4O!uJ%AaS1GQ!u,+B=S1Hf4O1!uw$C[S1Ig00D5S1Jg00DSS1KQ18f5g00EnS1Lf5O1O2O1Q17f7O1O3pB1000Q!s]$GLS1Mg00HmS1Nf7f5!s{$JMS1O!t1$3Q14f8!s?$!s^&f0Q16Q17f8O1Q18f6O1Q19Q1:Q1DQ1EQ!u5$7O3f6O2O3Q!u0%9O1Q1H!tM$2Q1IQ1JQ!tt%8Q1Lf8!to,:!to0Q1MQ1Nf:f8O2Q1O!u5%g00Knf;f:f9f7f6f2f1O7!tb&;!v@$MNS1Pg00NnS1Qg00ONS1Rg00OkS1S!tr'g00PKS1Tf9!tc%!s?/QjS1UQ1Hf9!s5$RGS1V!sN%O2S1W!t{%8!sD&SfS1Xg00TCS1Y!s:&UbS1Zg00VBS1[!ut%!sg+Q1Wg00WaS1\f;f9O2O5Q1X!vb5:O3f9!wU$YAS1]Q!y6$Y^S1^!sF$O1S1_Q1U!s>%ZCS1`Q!s%&!sD&aO1S1bO1S1c!uB&O2!s$$3g00Zhf<!vc&8f7!va%3!s9$9O3f9Q12f=f<O2f9Q13f>!s3$3Q15Q!|]$\CS1d!tx'Q17f?!vc%d!s2&Q1c!ua%5!x\%g00\_S1e!sB%UQ1]Q1_!s^-!so%!yG%5!s%$d!wU-^>S1f!t1-f!t11g00_\S1g!t9%f>!sG&!sa$`5S1hO3O1!s{$J!s+$GQ1ff@O1f0!sv$f0!sq$S1i!zZ'f@f1O1Q1h!zI'i201lpB1120!sn-!tq+f0O2S1jQ1iO2S1k!s@$h!sk%O2!sh%!sc-dQ1hg00`SS1l!uK'!sz/h!su%mQ1Gf0Q1lf@!yN'!sc,b3S1nfAf1O2S1o!v5&o!v1&!u&'11i!tE$1!wM'0f>g00cRS1pQ1n!vc%!tQ&!w?&IQ10g00dhS1qf?!v`$fGS1r!sU:d!zq2>O3S1s!xL'!vs$t!wi'g^S1u!~Z'sQ1t!tA,J!xA+!xv&3!sN-!sr%EQ1^Q1a!{?%vO2S1wO3!v4%!z2,!y:&!s$9Q14f@f?f=O3f;!x-1Q17fA!{#-A!{#5Q1efB!zz2B!zzDQ1f!sL'd!s2&!t#/!zp'A!sN'!z2%!zk5C!zk'!za,C!za2!z\1!zB'C!zB>Q1l!tk'!t<+!z3,C!z32Q1nfD!z-%x!uF&x!z-0!z%3AQ!y|%!uj$!t8&!y|-Q1q!sA%r!sK:!yr3AO3S1yQ!yg&Q!yb,y!yb5B!yb7yQ!yJ2B!wg-!yJ;!xm-C!xm2C!xmHC!xm-C!xm9B!sN'!xm;D!xm5D!xmHD!xmBC!xm<D!xm6E!xm%z!uF&z!xm@B!xm&!uj$!ye'!xm1C!xm+!sK6!xm3BO3S1{!xm6{!xm5C!xm7{!xm3C!wg-!xk94fDfCfAO3f0!xu,E!xu2E!xuHF!xu-F!xu9E!sN'!xu;G!xu5G!xuHG!xuBF!xu<G!xu6H!xu%|!uF&|!xu@E!xu&!uj$!t8&!xu2F!xu+!sK6!xu3EO3S1}!xu6}!xu5F!xu7}!xu3!wg/!xu9!x=6G!x=-G!x=9F!sN'!x=;H!x=5H!x=HH!x=BG!x=<H!x=6I!x=%~!uF&~!x=@F!x=&!uj$!y5'!x=1G!x=+!sK6!x=3FO3S20!x=5!s:%!x=1G!x=620!x=3G!wg-!x;74fHfGfE!~2%!xE3I!xE-I!xE9IQ1ffJ!xE>K!xE5K!xEHK!xEBJ!xE<K!xE6L!xE$2!uF&21!xE@I!xE&J!wx%J!xE6J!xE+!sK6!xE3IO3S22!xE62!xE5J!xE72!xE3!sL$!w?%!}Z;!wh'J!wL&!wh<L!wh5L!whHL!whBK!wh<L!wh6M!wh%3!wh&3!wh@J!wh&K!wC%K!wh6K!wh+!sK6!wh3JO3S24!wh64!wh5K!wh74!wh3!sL$f!zJ'!wf34fLfKfI!},%!wp'LQ1ffM!wp>O!wp5O!wpHO!wpBN!wp<O!wp6P!wp%5!wp&5!wp@M!wp&N!wK%N!wp6N!wp+!sK6!wp3MO3S26!wp66!wp5N!wp76!wp3!sL$f!tC&!|X7!wH-P!wH5P!wHHP!wHBO!wH<P!wH6Q!wH%7!wH&7!wH@N!wH&O!v{%O!wH6O!wH+!sK6!wH3NO3S28!wH68!wH5O!wH78!wH3!sL$f!z&'!wF14fPfOfM!|8%!wP-R!wP5R!wPHS!wPBR!wP<S!wP6T!wP%9!wP&9!wP@Q!wP&R!w'%R!wP6R!wP+!sK6!wP3QO3S2:!wP6:!wP5R!wP7:!wP3!sL$f!tC&!{p8!ve'T!veBS!ve<T!ve6U!ve%;!ve&;!ve@R!ve&S!v@%S!ve6S!ve+!sK6!ve3RO3S2<!ve6<!ve5S!ve7<!ve3!sL$f!yG'!vc/4fTfSfQ!{5+!vm'V!vmBV!vm<W!vm6X!vm%=!vm&=!vm@U!vm&V!vH%V!vm6V!vm+!sK6!vm3UO3S2>!vm6>!vm5V!vm7>!vm3!sL$f!tC&!zR3!v@'W!v@<X!v@6Y!v@%?!v@&?!v@@V!v@&W!us%W!v@6W!v@+!sK6!v@3VO3S2@!v@6@!v@5W!v@7@!v@3!sL$f!xz'!v>,4fXfWfU!z,%!vH'Y!vH<[!vH6\!vH%A!vH&A!vH@Y!vH&Z!u{%Z!vH6Z!vH+!sK6!vH3YO3S2B!vH6B!vH5Z!vH7B!vH3!sL$f!tC&!y`1!v+3\!v+6]!v+%C!v+&C!v+@Z!v+&[!u_%[!v+6[!v++!sK6!v+3ZO3S2D!v+6D!v+5[!v+7D!v+3!sL$f!xf'!yL,\f[fY!#<b-!v4,^!v46_!v4%E!v4&E!v4@]!v4&^!ug%^!v46^!v4+!sK6!v43]O3S2F!v46F!v45^!v47F!v43!sL$f!u`'!y8-!u6$^!u6&_!ti%_!u66_!u6+!sK6!u63^O3S2G!u66G!u65_!u67G!u63!sL$f!tC&!xB+`f_f]!#`K'0f`!u>&a!tq%a!u>6b!u>+!s0$lfb!u>>aO3S2H!u>6H!u>5b!u>7H!u>3!sL$f!tC&!wL1Q1qfc!tl+!s0$lfc!tl>bO3S2I!tl6I!tl5c!tl7I!tl3!sL$f!tC&!w&&dfcfa!w&,Q1qfe!tt+!s0$lfe!tt>eO3S2J!tt6J!tt5f!tt7J!tt3!sL$!sS$!v`-!tE3fO3S2K!tE6K!tE5g!tE7K!tE3!sL$!sS$!v9'hfgfe!#:#'!tM0hO3!tJ5!sI1iO3S2L!t\5j!t\7L!t\3!sL$!sS$!uy+!t59jO3S2M!t55k!t57M!t53!sL$!sS$!ui%lfkfi!ui%!t=9lO3S2N!t=5m!t=7N!t=3n!t=%nO!#=e&!xH%!s^%Q1HfmO!#`N&!s2$!#`N-!#7c'[!sL'G!s2&!#l9&!se&!yJ,g00h8S2Ofn!sC+S2Pg00iOS2Q!sm'5Q1GQ!s5%Q1XQ2P!sU,!wC,!#Fw$I!$%@$jmS2Rfof!$17$lMS2S!s?%lmS2Tf!u@$o!t'%hQ!sB'mJS2U!sB0U!t=$Ofp!s:+!s1,1O2Q2Q!s<'f1O1n010!s#$20000!s41!#PN5!w_%!$,i2nO3fmO2S2Vg00mgS2Wg00nDS2XQ1Q!ul+!w&-!vx%UQ!$,X$!v~+!xl$g00oTS2YQ17foO1Q18!vb$2VO3!yU$!tT+V!vz%h!yJ0T!s;%!sa$!s?0Y!sT7Lf!yx'`!s%vb!$70$!s$WS2ZO3!zp/!uG%!#<t3!u},!uh/G!vZ+H!zM-d!#tK+!sr$S2[!v5&!sv0!v2$g010jS2\!{r'2[!#7Q-!|h'K!wc$!sY&O2O1S2]!|w%2]!u%4!s$3Q14fpfofmO3fj!}j5!{4&d!s2&!}j:pO!}j,p!}j/pO!#8602Ofq!s>+S2^Q2Q!sc'!}`'p!}`&^!sP,!}`7Q2Rfrf!|X$S!s5$!}Q&rO!}Q/Q!}L'!s=&!}L's!s:+!s1,!}L&!s<&!}LlqO3fpO2S2_Q2WQ!}B+!uN$!vZ-!}B1!vV+!x\%!}=%r!}=%pO1Q2_!}=5p!}=7!s;$!sa$!}=2!sT6L!t%%!{Y,!sc-!yF-!tA3!t+/G!tv+H!xF-!{Y-!sr$S2`!tQ&!{Y2!tN$\!y\'2`!{T<p!sT&!{T%a!{T&a!t|4!s$3!zw3qO!zw,q!zw/qO!zw4r!s>+S2bQ2Q!sc'!zw'q!zw&b!sP,!zw;s!zw6sO!zw8!s=&!zw't!s:+!s1,!zw&!s<&!zwlrO3fqO2S2c!zw0q!zw'!uu&!zw1!vV+!zw/s!zw%qO1Q2c!zw5q!zw7!s;$!sa$!zw2!sT6L!t%%!zw,!sc-!xi1!tA0!t+/G!tv+H!xF-!zw-!sr$S2d!tQ&!zw2q!zw+!s0$d!zw<q!sT&!zw%e!zw&e!t|4!s$1Q14ftfsfq!#{_-!{#$!y5&G!s2&!{#,!st+!{#,uQ1Hft!u>%fQ2Q!s2%!{#,t!{#&f!sP,!{#;v!{#6vO!{#8!s=&!{#'w!s:+!s1,!{#&!s<&!{#luO3ftO2S2g!{#0t!{#'!uu&!{#1tO!{#6v!{#%tO1Q2g!{#5t!{#7!s;$!sa$!{#2!sT6L!t%%!{#,!sc-!{#9!t+4G!tv+H!xF-!{#-!sr$S2h!tQ&!{#2t!{#+!s0$h!{#<t!sT&!{#%i!{#&i!t|4!s$1!zC,vQ1Hfu!tZ%jQ2Q!s2%!zC,u!zC&j!sP,!zC;w!zC6w!zC9w!zC1x!s:+S2k!s4,!zF&!s?$fx!zFlvO3fuO2S2l!zF0u!zF'u!zF7u!zF7w!zF%uO1Q2l!zF5u!zF7!s;$!sa$!zF2!sT6L!t%%!zF,!sc-!zF9!t+4G!tv+H!xI-!zF-!w=&m!tQ&!zF2u!zF+!s0$m!zF<u!sT&!zF%n!zF&n!t|4!s$/Q14fxfw!~w$0!sV$k!x^+!z@,x!z@&OfyQ1Hfx!x|$!s1+!zK;z!zK6z!zK9z!zK1{!s:+!s1,!zH&!s<&!zHlyO3fxO2S2o!zH0x!zH'x!zH7x!zH7z!zH%xO1Q2o!zH5x!zH7!s;$!sa$!zH2!sT6L!t%%!zH,!sc-!zH9!t+4G!tv+!u:&!zH3!sr$S2p!tQ&!zH2x!zH+!s0$p!zH<x!sT&!zH%q!zH&q!t|4!s$/!z+,y!z++zQ1Hfy!x`$!s1+!z+;{!z+6{!z+9{!z+1|!s:+!s1,!u}$rQ2Q!s?'!z/lzO3fyO2S2s!z/0y!z/'y!z/7y!z/7{!z/%yO1Q2s!z/5y!z/7!s;$!sa$!z/2!sT6L!t%%!z/,!sc-!z/9!t+4G!tv+!u:&!z/3!sr$S2t!tQ&!z/2y!z/+!s0$t!z/<y!sT&!z/%u!z/&u!t|4!u-/4f|f{!~^$0!z7&{O1Q2r!yt8~!yt6~!yt9~!yt0p+01@!s=+!s40!#5$%!s?,!yzl}O3f|O2S2v!yz0|!yz'|!yz7|!yz7~!yz%|O1Q2v!yz5|!yz7!s;$!sa$!yz2!sT6L!t%%!yz,!sc-!yz9!t+4G!tv+!u:&!yz3!sr$S2w!tQ&!yz2|!yz+!s0$w!yz<|!sT&!yz%!$[Z%2x!t|4!u-2!y^0!xU'!ya2!s=$!yd8!s@-!yg-A!s@/!s73!ym%!sE1!ypl~O3f}O2S2y!yp0}!yp'}!yp7}!yp6!tn&Q18f}O1Q2y!ys5}!ys7!s;$!sd'!yv2!sW6L!t+%!yv,!sf1!yy9!t27G!u&/!uI&!z#2!s{+S2z!t]&!z&2}!z&+!s0$z!z&<}!sT&!z&%{!z&&{!u07!u8,4!xY$!sG$!~`$0!z;6B!z;9B!z;<B!z;4C!s@/!s73!z;,!sE,!z;k!s|%3!u\$O2S2|!zA/!s<%!zD%!s2'!zG3!s>+!zJ6C!zJ$!sH&Q2|!zM4!sA'!zP3!s>+!sm'!zS1!s]:L!t8+!zY+!so5!z\8!t>;G!u?/!ua,!zb6!t%$S2}!tl,!ze1!ti+\!vj,Q2}!zk;!sH$!s],!zq%!$YT%2~!uE7!uM6!xY6C!xY%BO2S30!xY3B!xY-B!xY:B!xY:D!xY+BO1Q30!xY8B!xY:B!wA+D!xY7B!xY:B!xY4!so1!xY<!t>7G!u?/!}\/!xY4!t%$S31!tl,!xY5B!xY/!v0$1!xY?B!s],!xY$3!u'$dQ32!uE7!uK'4p+01E!sE$!sc%!$h1,!xj6E!xj%DO2!xg3D!xg-D!xg:D!xg:G!xg+EO1!tF8F!tF%E!sa%!y'4E!y':E!wk+G!y'7E!y':E!y'4!so1!y'<!t>7G!u[/!ss'!y'8!t%$S33!tl,!y'5E!y'/EO1Q33!y'?E!s],!y'%4!y'&4!uE7!uK,!wa+H!wa+F!wa:G!wa%F!wa:F!wa:F!vI+H!wa7F!wa:F!wa4!so1!wa<!t>7G!u[/!ss'!wa8!t%$S35!tl,!wa5F!wa/FO1Q35!wa?F!s],!wa%6!wa&6!uE7O!}d,I!sC$!sa%3f0!wr,J!wr+H!wr:I!wr%H!wr:I!wr:I!vZ+K!wr7I!wr:I!wr4!so1!wr<!t>7G!s8,!ss,!wr8!t%$S37!tl,!wr5I!wr/IO1Q37!wr?I!s],!wr%8!wr&8!uE7O2O2g011J!wG5KO3S39p+0!sv%J!s{$g0130S3:!u9$!uQ$!$k$%GQ1hQ1_O2S3;!tf$h!sF&K!sF/]!s^,!$f\%!#C='00!$KC'!sl$<g013XS3=g0144S3>!sa,MO1f1O3pB0000i222HapB0122Q3<Q3=!sm']!sX0!t;0!sR$!u;%cO2S3?Q!u+,c!t},t!tn1S3@!t0&!t\&c!tU,!tO%S3A!tR1t!tC1S3B!tF'vO2S3C!tF-v!tF,w!tF3D!tF1v!tF5E!tF1w!tF3F!tF'!#;&,!$ak&!tR,!sC-Q!sC&!x$0!sF-!$[D%S3G!x32!tx0!sW-S!{R%H!u23!w{63HO2S3I!ww9!{'$T!yl$!u/,!s;$U!z%5!s>$V!tH%J!tw?!sO$W!yo/!yi=!sR'!yi41Jg014XS3Kg0158S3LO1g015dS3MQ!s3&6DS3NQ1Jf!tb$Og016bS3PQ1J!sE$7@S3Qg017dS3R!s;'8OS3Sg018nS3TQ3Tg019NS3Ug019nS3VQ!sQ&Q3SQ!sG$Q!sB$:RS3W!sB:;6S3X!u#%;aS3YQ1J!~['O2S3Zg01<DS3[g01<kS3\!sF$FO2S3]O4g01=NS3^O7S3_Q!t29Q!t,$Q3]Q3[Q!t-&!|z$`O4Q!sa%aO7S3bg01=nS3cQ3TO1Q3bO8g01>P!sz,UO2S3dg01?2S3ef0f2g01?dQ2Sg01@>S3fO2S3gQ1I!s9&^f0f!{>$fO!s^$AJ!tL$hf1O3S3hO4S3ii234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y'$6!su$k!#7$0!x>%jQ1df!$76$S3k!y506f0!{p&UO1fTO2i277__arith!t3$7i286__sat3!s6$8i29!s6%4!s6$9i2:!s6%5!s6$:i2;!s6%6!s6$;i2<!s6%7!s6$<i2=!s6%8!s6$=i2>!s6%9!s6$>i2?7!s6$10!s7$?i2@!s7&1!s7$@i2A!s7&2!s7$Ap+01AO6!#:?&9Q!#8p$IO2Q!%Gu$!s6%JO!#Gz6!$z#%S3lO2!#=t$@!vb$!#:g0!#9L-d!s5,!$;&8p!#9x/!s5'!#8J/!${E'!s^&!#W$$L!sD/S3m!#Vp%!$~n+G!s8,Q1XQ3m!s\31!sz+!#Xp3L!#Xp8L!t'%!#Xp5!s@&!#Xp,N!s@/!s731!#Xp'!sE,!#XpnL!wd%JO2S3n!#MT2J!#MT,!vM%!x>%Q!#HZ-M!#Cf'!}y$n!#CJ7J!#CJ9J!#B2'M!#CJ6J!#CJ9J!#CJ3!so1!#CJ;!t>7G!u?/!zQ/!#CJ3!t%$S3o!tl,O2!ti8\!z_-3o!#CJ>!s]-!#CJ$p!{s%3p!uE7!s$5!|3-!|d0!#Bj%d!s5,!|d=!#C>+!s5'!|d0!#Dt'!s^&!zt%M!sD/S3q!zd&!%'j+G!s8,!|d$q!s\3!|d>M!|d9!v&$!|d8!s@&!|d-O!s@/!s73!|d,!sE,!|doM!|d%KO2S3r!|d3K!|d-!vM&!#6>3!#I0+!|{1N!|{+KO1Q3r!|{8K!|{:K!{c+N!|{7K!|{:K!|{4!so1!zJ1!tV3!t>2G!u?/!zh/!|{4!t%$S3s!tl,!|{5K!|{/!v0$s!|{?K!s],!|{%t!|{&t!uE7!s$3!#RG%!#7Z$p!#6:$!$>K+!}40!zM&d!s5,!}4=!%0:%G!s5,!}40!ta+Q!}4/P!sD/S3u!{4&!%1-+G!s8,!}4$u!s\3!}4>P!}49PO!}4;!s@&!}4-R!s@/!s73!}4,!sE,!}4oP!}4%NO2S3v!}43N!}4-!vM&!}44!xu,!}41Q!}4+NO1Q3v!}48N!}4:N!{t+Q!}47N!}4:N!}44!so1!z]-!tV6!t>2G!u?/!ua,Q!}45!t%$S3w!tl,!}45N!}4/!v0$w!}4?N!s],!}4%!#{[%3x!uE7!s$3!|H6!%5:%G!s5,!|H0!%2]'!|H0Q!sD/S3y!zH&!%6-+G!s8,!|H$y!s\3!|H>Q!|H9!uO$!|H8!s@&!|H-S!s@/!s73!|H,!sE,!|HoQ!|H%OO2S3z!|H3O!|H-!vM&!|H4!%6q+!|H1R!|H+OO1Q3z!|H8O!|H:O!{0+R!|H7O!|H:O!|H4!so1!yq1!tV3!t>2G!u?/!ua,!|H6!t%$S3{!tl,!|H5O!|H/!v0${!|H?O!s],!|H%!%Us%3|!uE7!s$1!#:T%S!sM$p!#5t$!$Qy0p!zF,G!s5,!|Y0!}P+!|Y0T!sD&!uh&}!zY&!%;7+G!s8,!|Y$}!s\3!|Y>T!|Y9!#[T$!|Y7!s@&!|Y-V!s@/!s73!|Y,!sE,!|YoT!|Y%RO2S3~!|Y3R!|Y-!vM%3G!|B4U!|B+RO1Q3~!|B8R!|B:R!{&+U!|B7R!|B:R!|B4!so1!|B<!t>7G!u?/!y@,!|B6!t%$S40!tl,!|B5R!|B/RO1Q40!|B?R!s],!|B$4!sy$dQ4!uE8!s$1!{L0U!u2&!#c[$4!yL'S!{L4S!{L%42!s\3!{L>U!{L9U!{L<U!{L4W!s@/S43!s:3!{O,U!{O'W!{OoU!{O%SO2S44!{O3S!{O-!vP%3I!{O4V!{O+SO1Q44!{O8S!{O:S!z7+V!{O7S!{O:S!{O4!so1!{O<!t>7G!u?/!yC,!y]&3!tZ-!{=5S!{=/SO1Q3J!{=?S!s],!{=%!%S<%45!u37!{;14p+01W!sK$p!#4P$!$T3$43!y7/!{:0!uH$!z$'X!uS&V!y^'!s7/!{K>X!{K9X!{K<X!{K4Z!s@/!s73!{H,!sE,!{HoX!{H%VO2S46!{H3V!{H-!%G{%!#AL3!wZ,!{_1Y!{_+VO1Q46!{_8V!{_:V!zG+Y!{_7V!{_:V!{_4!so1!{_<!t>7G!u?/!ua,!z{'!#80,!t%$S47!tl,!{q5V!{q/!v0$!#{E?V!s],!{q%!#{E%48!uE7!s$/!{I0W!{I/Y!u=&W!y_'!s7/!{I>Y!{I9Y!{I<Y!{I4[!s@/!s73!v[$9!u$&!sH,!{LoY!{L%WO2S4:!{L3W!{L-W!{L:W!{L:Z!{L+WO1Q4:!{L8W!{L:W!z4+Z!{L7W!{L:W!{L4!so1!{L<!t>7G!u?/!ua,!{L6!t%$S4;!tl,!{L5W!{L/!v0$;!{L?W!s],!{L%<!{L&<!uE7!uO/4p+0!t4%Zp!#4t$!$Vy&p!}i&49!{6;\!{69\!{6<\!{64^!s@/!s73!#7Y+!sE,!{3o\!{3%ZO2S4=!{33Z!{3-Z!{3:Z!{3:]!{3+ZO1Q4=!{38Z!{3:Z!ys+]!{37Z!{3:Z!{34!so1!{3<!t>7G!u?/!ua,!{36!t%$S4>!tl,!{35Z!{3/!v0$>!{3?Z!s],!{3%!%X~%4?!uE7!uO2!zc4]!zc9]!zc<]!zc4_!s@/!s73!zc,!sE,!zco]!zc%[O2S4@!zc3[!zc-[!zc:[!zc:^!zc+[O1Q4@!zc8[!zc:[!yK+^!zc7[!zc:[!zc4!so1!zc<!t>7G!u?/!ua,!zc6!t%$S4A!tl,!zc5[!zc/!v0$A!zc?[!s],!zc%B!zc&B!uE7!uM,4p+01_!sG$p!#41$!$Xb7_!zt9_!zt<_!zt4a!s@/!s73!zt,!sE,!zto`!zt%^O2S4C!zt3^!zt-^!zt:^!zt:a!zt+^O1Q4C!zt8^!zt:^!y\+a!zt7^!zt:^!zt4!so1!zt<!t>7G!u?/!ua,!zt6!t%$S4D!tl,!zt5^!zt/!v0$D!zt?^!s],!zt%!%^{%4E!uE7!uM6!xY6a!xY%_O2S4F!xY3_!xY-_!xY:_!xY:b!xY+_O1Q4F!xY8_!xY:_!wA+b!xY7_!xY:_!xY4!so1!xY<!t>7G!u?/!}\/!xY4!t%$S4G!tl,!xY5_!xY/!v0$G!xY?_!s],!xY%H!xY&H!uE7!uK'4p+01c!sE$p!}}%!$Xb?c!xj%aO!$Xb3a!xg-a!xg:a!xg:e!xg+!vX$!tF6d!tF%b!sa%!y'4b!y':b!wk+e!y'7b!y':b!y'4!so1!y'<!t>7G!u[/!ss'!y'8!t%$S4I!tl,!y'5b!y'/bO1Q4I!y'?b!s],!y'%J!y'&J!uE7!uK,!wa+f!wa+c!wa:e!wa%c!wa:c!wa:c!vI+f!wa7c!wa:c!wa4!so1!wa<!t>7G!u[/!ss'!wa8!t%$S4K!tl,!wa5c!wa/cO1Q4K!wa?c!s],!wa%L!wa&L!uE7O!}d,g!sC$p!{|%!$Xb-h!wr+e!wr:g!wr%e!wr:f!wr:f!vZ+i!wr7f!wr:f!wr4!so1!wr<!t>7G!s8,!ss,!wr8!t%$S4M!tl,!wr5f!wr/fO1Q4M!wr?f!s],!wr%N!wr&N!uE7O!$Xb$Aip+01jp+01hp+01gQ!$XE-h!te$!$X:1!sm$!ub$!$V}0!%gy%!$Q4<!sL$k!$Q4H!sR'O!$Ww9!#7W,!uM&!$U78!%i^'!$U79!t1&!$U4Il!w|%O!u8F4O!u15?Q3@Q3AQ3BQ3CQ3DQ3EQ!$WZ+!t0$o!w8620!w8921!w8G22!w8M22!w8G!sL'!w8823!w8A24!w8O25!w8%P!w8GP!u1;7p+026!vx2!s;$7!vx5!s>$8!tE%Q!$YCB29!$YCL29!s{%R!$YF3Q3KQ3LO1Q!$Y7%Q3OQ!$X{%Q3Q!$Vv8bQ!$VK'!$Xh7!$WWA!$WQ$hO2S4SQ3[Q3]!$WW&4T!$X:Bg01CIS4UQ!$YG+^!s%:FO1O1S4VO1S4WO1S4!#o[$!s;$YO1S4ZO2!tG&O7O8Q3dQ3i!$WT$!$WH$!$W?$!$W76hf!vl$[Q1Gf1Q!so$!$W/3!w='p+01gO!$U4$!$V5$!$V'$!$Uy$:!$VW$!$VM$!$VC$!$V9$!$V-$!$U{$!$Up$i2B!$V%%!tn%Bi2C!s7&!ty%Ci2D!s7&!$Wf$Di2E!s7&!$Wg$Ep+01_O5!#:y'g01D0S4\!#7m%gO1Q1PQ1QQ1R!&y2,!#;+%!#78$!s=/!#}E&hO1!#:8%!sJ$O2S4]O2!#<\'!sE$X!#9e%!s3$Z!#9P%!s_4Q4]Q1\p!#8f'O2O5O3!#:9/!ts$L!sZ'3O2g01EIS4^g01EcS4_Q4_!#:m%!uO+hO1g01G>S4`!uW>i!uW<i!tv+!#8@%S4a!uW-i!uW/i!uW/!s_4Q4a!uW&k!s<%2O5S4b!uH,f0O3!#>i/Kf0O!#>,&k!#>,$G!s5,!wH,!#50$i2F1e!zr$F!#5a$u!v&6Q4b!vs2h!vs+i!vs%Q4^Q!vi8iO1Q!vd@j!vd<j!v'+!#;a%S4c!vd-j!vd/j!vd/!s_4Q4c!vd&l!s<%!vd$d!u9,!vd@l!vd1l!vd+!#@4'!v_'!#E$%!t3$!wv&!$7m&!v13d!vp2i!vp+j!vp&!s\2!uK$!vd<k!vd<k!v'+!#?#%S4e!vd-k!vd/k!vd/!s_4Q4e!vd&m!s<%!vd$f!u?2j!u?+!z<&!v1$n!s]-3S4g!#Rt$!uS+l!uS@m!uS<m!tr+!%},%S4h!uS-m!uS/m!uS/!s_4Q4h!uS&o!s<%!#3P4m!uP+nO1O3g01HWS4i!'0D$!#@s%!tG&nO!#JO720O3S4j!sH%2S4k!yn-!sd%H!t,'2S4l!zK+!s|&o!tM&!%zH$1S4m!sa&2O!'2O'g01I2S4n!vz$!vp<o!vp<o!v7+!%{V%S4o!vp-o!vp/o!vp/!s_4Q4o!vp%21!s<%!yE$p!tg$6!u/,f0!vH81!#Mq$oO2O3i2G1z!|r$GQ4n!v1$XQ19Q!vh%oO!#Xj6!%}d'!sU$!t>-!v4=!#F;&!v4520!uS'!sJ%O2S4q!v4,!sE%!v4&!s3%!v4&!s_5Q4q!v4&2!s<%2O5f0O3!uU%p+01eQ4kfTO6!ya,f1O6Q4l!#Pp5!w;$!#Pp5!s>$!y1,!sE-Y!s]:!yo'!#Pp1!so1!#Pp;!t>7G!w:/!wZ,!#AK&!#ED,!t%$S4r!tl,O2!ti8\!z&-4r!#Pp54mO!#PW$m!u+7O2!|`220!t+%!wc&1S4s!s^&3O1O3f8!u^2!x=%!w652!#8{'!s_%!w62!s]7!tE'!w61!so2!w6;!#32$!tV61!se+4!tV71!tV:1!tV4!so1!v\:2!se&!w'%!sW'5O1O3S4t!#d#+V!uF&!u%84!s_+7!u%74!u%:4!u%4!so1!vW5T!tk&!sK&8!t<75!t<:5!t<4!so1!v=86!sc&6!ys'u!sX&9!v@%v!v@,T!u,&!sG&:!sG%w!tm38!tm:8!tm48!sr+;!tm'S4x!sv39!sv:9!sv49!sv+<!#4v%!uc2:!sa&:!xz0=!u?%y!u`,Y!tb&!tF$S4z!tI3<!tI4<!st+!':7%S4{!s\3=!s\4=!s\+!%Xy%!t}1>!s_&>!t}0A!t}%|!t},L!tF&!t+$S4}!t/,@!s\+!%MR$4~!#Xl-2B!s;$50!#Xo2!'34%!#Xo3!%Ev%!#Tr-S51!#Xr5E!#Tu4S5!#Xu<E!tV%3!#Tx0S54!#X{5!%NO%S55!#X~8!%JX$56O!#Y%<!t=&7!uB58!#Y/;!%-a$59!uM5:!uM659O2S5;!uF3<!#]JF2I!t9%=!w\3J!w\:K!w\7>!w\6L!w\7?!w\<L!tV%@!u<3A!w\6!sR&BO2S5C!w_9!${9$5D!w_>!$nB$5EO2S5F!uH3G!wb<!$eW$5!%833S5I!wb7HO2S5J!uL3K!#]t/P!sy%L!#]w2QO!#]w8!$]O$5M!u'3N!#]z5S!wM7O!#]};!$V+$5P!u#3Qp-!$,'$!#^-3g01IPS5R!sA$Of2Q!s1%!s+-g01InS5SQ1JO1f2Q!%8k$!|e$TO4f2Q!sA&!s21S5UO4!#_0C!#^'?!%7y$!#]`%2S5VQ4U!s<'`!#]|&!'R7'5WO1S5X!sQ%Y!#]o%!#`7+!tOV5YQ3[Q5V!sr2g01JLS5Z!s`7f4O6S5[O8!#_6Bi2H4__x!#So$Hi2I4__p!%7c$I!wr,1Gf0f!uG$\Q1df2f1O2f4!yL/!#_V$!s+$H!s+$IS5]!#8<+!#8l&P!#8G%!%B/$1!yD-3!{~&P!s</fQf?O!#_&$!#`A_!s+$B!s+$C!s+$D!s+$Ei2J4Hlr'!uf$Ji2K3_H!v%%Kf1f0O2n21!$30&12!s/&i2L1H!sK$Li2M3_H!vM%M!sX'01!sX3!sS'N3_H!s3%N!sSEO2_!t4%O!sRC!#YH$!#FF0!#G^6G!s8,!w3&!#NV%!#JV33!z|%^!#H4+!#JV3!#H1$\!#NL,5^!#JV6s!#JV%!#Iv-!#JV/!u-1!#H66G!s8,!u-&!$Ox$5_!u164!sA%`!#Hg+!u151!u1/1O1Q5`!#vS=21!s],O2O1S5!&H~%5a!tB/!uH+!#Ho8!sO$6!uJ47!uJ+4!wR:7!uG%b!#I,+!uG54!uG/4O1Q5b!uG?4!s],!uG%c!uG&c!tB/!wi0!t~'8!t~+!#qL$5d!t3&4Q!#I`+!to55!to/5O1Q4Q!to?5!s],!to%!&E?%5e!tU,!w6,v!$O?$!s@%:!to+!vW&f!vr6;!sA%g!#It+!u%58!u%/8O1Q5g!u%?8!s],!u%%h!u%&h!tB/!s$%S5i!tc6<!tc%j!#Ja+!tc59!tc/9O1Q5j!tc?9!s],!tc%k!tc&k!tB/!vd%y!$d<$!t`/>!t`%l!#J{+O2S5m!tc3<!tc/<O1!sj0?!s[%n!tu?<!so,!tu%!'aj%5o!sk/!vX%p!tL3=!tL/=!tL2!%wc&!tI<=!sl,!tI%!&5V%5q!sh1Q!#L&8!tF'?!tF2!#Kk%rO2O3S5s!tL;@!sr&@!tL'!%6P%5!%6P%!#JW+ug01K0S5v!t?&A!t?2!#J`%wg01KWS5x!s=,Q50Q51Q52Q54Q55Q58Q5:Q!#IM=5=Q5>Q5?Q5AQ5CQ5GQ5IQ5KQ5LQ5NQ5OQ!#CL'!#zQU!#zF9_Q!#@V93O6S5y!#Aw,4T!#@aB!#@K$S5z!#@N&5Q1jf1O2Q4[!#@;3IS5{!{_&!vO$SO!%9b$!s5,!w4%!t6%!#?kw!z]/h!yi,AO1Q5wO2S5|O2Q1GQ5|!s6$O2g01Lo!xi,E!u%$!#NL/!#S?$5}!#NL2!%qz%GQ1hQ!#Qp/000S5~!#N=5F!#In560!#N=;!%in$!#Ik061!tj&56O2S6!$&^,57!t\,;!t\263!#MQ;!%pa$64!tg55!tg664!t`56!#R2G!%RP$67!vd3!%f#-!#Px/!u-$8!vd6M!vd79!vd<!%e[5S6:!vd'DO2S6;!vd-E!t\,!%`H1S6<!vd<!#P<$6=!tg5>!vd7=!t`5?!#Q4/!%;9$6@!#Q42R!vL/P!tn3A!#Pz5T!vL7B!#Pz;T!tG%C!tm3D!#4N3!#O{%!#4S+!#N4>4SQ!$-]+_!$,y'!#4&:Q3;f!%[c$!#3'wQ5}Q5~Q60Q61Q62Q63Q65Q!{/>67Q68Q69Q6:Q6;Q6<Q6>Q6?Q6@Q6AQ6BQ6D!#7lr5yQ3a!#RJ-a!#7QI6E!#7Q'f1!'Ja$3k!#7Q56F!#7Q%!#<6&!xn,!s2,p+02B!#7V~O!#C@3!#`&$6!'3;&!#sS22DO!#kh8D!u:+F!#jR6!s]6L!s>'2ZO3S6H!tX$H!sr5!#Mv;!tA7G!s8,!#8v0!u_4!#XO$6I!to,!#Ey4D!#AN-DO1Q6!$Nw>2D!s],O2O1S6JO2S6KQ1dQ6J!uH7O!#hA&!sE+GO1!&xK'!ua-!&+n92!&'V'2!&+n62!&+n92!&+n3!so2!w9<F!tV:!{$,!&%c6!s]7L!s>'!xl%L!tY,!sr1!vF1!w1+F!sh,!w1%M!sZ&IO1O3S6N!#Qn1H!u/:!%}`'2K!u/7!%~x92!%~x3!so2!v]5!t<$J!sK+L!t<7J!t<:J!t<4!so1!v@8!sc-!v@%O!sX&M!v@%P!#s_1L!sy+N!tj7M!tj:M!tj4M!so+!%N50!ss-!%R@92!%R@32!%Qq'2!']C'!u]1N!sa,!u]%Q!sV&Q!u]%R!#s\1P!tI:Q!tI4Q!tI+!'Z<-!sY-!%AX32!%A1'!#7o&!tz1R!s_,!tz%S!sT&U!tz%T!#NU1T!t/4U!t/+WO1O2g01MV!t43U!sd&U!t4'U!sY&XO!$3W$N5S6V!t4,!sz$!#Jy$!#5&5Vf0!sl%WO2Q1dQ6W!st&!%0a%pB012Gf!#5Q&VO1fWO6!st;U!sM,!s|%X!s|&X!tr-2O2Q!to/V!to&IQ1Jf0!#77+WO!#PF0!%'9$6YO2!$/P&f!#3,&WO1fX!%tp+!s:'!sr,V!sr2!%4S$6ZO2O3!t[0X!t[-!s9,!$0k+fYQ2Zf3!t:7Z!sq2Y!w?@Y!w?'[!vA&[!ti&\!w?02Q2Zf4!w8=XQ2Z!sn%\!sn&\!sn&[!w16Z!w1:Z!v=2!$}s%S6]!un+!tW$5!un+2Z!sd,Y!sd2!u8&!v,2[!tJ&!#=Y&!$y$'!sV%!{M3]f!yY$!sS&_O!$:;'!t^%p+02SQ2Zf6O6!sz,!%%a'!ut%!sz3\!vK&!tP,!s{'!tx&2Z!xk3\!xk03!uk,[!uk2!$v&%S6^f1!y42[O1Q6^!v,+!t3&!x>9]!y,'_!x=&!t-'`!y,0!tW-\!tW2!$r$%S6`f2!yN=\Q6`!t7%!#gH%6a!sf1!t{1!w#'!$v/'!sM%!w#3`!w{0b!w{3f2!u,,]!u,2!uV&!|i%G!s;,!t=&^!t=7_!su,^!su2!$o=%S6b!t_-a!x_F`!x_0:Q6b!}5%!sI-_O1Q6bO3!#T0/!u6$!#T,2!$q'%!$#93!$sq$6c!#Pq0!#T<5c!$]cM!'P]%!#Ph-!tp'J!#z2$NQS6d!tQ-1Q1cQ1Eg01NnS6eQ6ef0Q1^Q!s1+`!s19g01OSS6ff0!sk%^Q!s2'S6g!#yV&i2P1yi2Q1qn0112P00031012Q!s'$00S6h!sb&hO1S6i!#z?&!#z9$6j!s\;k!s\&kO1S6lQ1`Q4VO1S6m!sW9O1!u2/!sW%!s4+i!s40gQ1`!#tO$!tU%!sw<4V!sA=W!sA=X!sA-112Q!s'$00O1S6ng01P5Q1bf0O2S6oi2R2y'!sV,001112R1012R!y}0JQ1JQ!xC+c!xC'6nQ6o!se<!zO0!sh1d!shH!zv?!sv1e!svFS6p!{KF6p!{D;!{d,!}63d!}6:e!|92!}39f!}3N!$t;$6q!tp97p+02!$mt2!s;$!$mt5!s>$!$mtC!sL$k!$eeMk!~}A!wy,g!y[I!zB;h!zBdi!zBrj!zBHr!zBGr!va3p-0!s%/!tI&!s%'g01PVS6sQ3Lg01Q6S6tg01QbS6u!sD%RKS6v!sR$?O2S6wQ!s?$Q!s:&>O2S6x!s4'=O2O3O3g01S4S6yO2!#^M&O3!#am+!$3P-!$3E%5!s6;!s+$!$3a$5O2S6zf3!$3_,5!s2,O4O4f1!sm2!$4e5!ss&4O2S6{!sg/S6|!s5/!t&3!$4bf!$4C%2S6}!&E3,!$kr94Y!$k^&!s$'S6~!#df,!$4pA!#b29!#ru87O6S70!u:K`Q4!%W#%S71Q4UQ6}!$mG'!$6X_!v/%2ZO2g01S`S72Q71!uga!t>AZ!wM$!$9G'`Q6!'`X&!tC&!vN:8O6S73!tc~!tc1jO1S74!tfF9O6S75!tf]!#y-;:O6S76!t#-!sN:;O6O8!s$,!#h}EHi2S4__x!#FL$Si2T4__x4!s4$Ti2U4__x!sV%U!s+$Ii2V4__p!#K+$Vi2W4__p!sd%Wi2X4__p!sd%Xi2Y4__p!sd%Y!#5\@!&Lm$6~O2Q15f6Q1Gf4f!#]k-2Zf5O!#eM1f7O2S77f!%W_&!s?,6O2S78f;!s?45O2S79f=O2f?!#8j-!s+>!$=_0S!s+$T!s+$U!#l7$!s+$V!s+$W!s+$X!s+$Yf0g01TGS7:!tP$7p+02!'jG&!s8$H!#<b%!s82j!s8/!#|1,!s>$!#=D,!'jC$7;O2S7<O2!sd-7<!t'-7;!sV,fWfXf@p+01Mp!$mR%2[O!#m8$!#mt$Ei2Z!$wC%!s7%Zi2[!s7&!#n8$[i2\!s7&!#nC$\i2]!s7%2!#s9$]i2^!s7&!&Ov$^i2_!s7&!$yh$_i2`!s7&!zW%`i2a!s7&!zb%ai2b!s7&!$A$$bQ7:ei2c4Hlow!s8$ci2d4Hptr!s4$di2e4Hlb'!s4$ei2f5Hlow!s5%f!sI'g6Hlow2!s<%g!sQ%!sH-!s8&O2i2h3Hlr!zy$h!s+$c!$A9<!sF$Li2i3Hnx!s3$i!$@_Dj2Hc!s2$j!sREk2Hd!s2$k!$A3V!#m86G!s8,!yA&!&qh9!$$,%7=!#mf+O!#d53!&qh-!s3$7=!#p3>E!s],O2O1S7>!{S%7>!tB/O!#nA@!sO$!&oN32!&oN'2F!uG:!&oN$7?!#nW+!uG5F!uG/FO1Q7?!uG66M!u-%!#n8'!&qT0!#n@8!sO$J!u-4!&lb'2!&lb9!#mk$S7@!#nV+!u-5!&lb-!s3$7@!wO?I!s],!wO%!+6F%7A!tB/!wM0!t~'L!t~+!&R>9!$VN%7B!#o@+!t~5J!t~/JO1Q7B!w-7O!w-&O!t%/!w+'P!$@~-!&J$'!sJ%!te6!$Vh$7C!#o;+!te5M!te/MO1Q7C!ve?M!s],!ve%D!ve&D!tB/!vc-!t`1!$-9$7E!#p$+!t`5!&AT-!s3$7E!vG7Q!vG&Q!t%/!vE%R!$#S$5M!#ol+!t55Q!t5/QO1Q5P!uo?Q!s],!uo%F!uo&F!tN&!+E:'!t73!&16-!s3$6!w$76S!uF&!#p4&!+Hl&!#p68!sv'T!#;o1!%|`&!t,4U!t,&!#p,&!+F+&!$zuA!sw%!$wg7VO!$w-&!tC&S7GO!$wg+!&%x%!wH%!s3$!$wg&!s_4Q7G!$wg%X!s<%2O5!td$!#cf%f!$sZ&!&&N$!#3`&Y!#cF$!$zb-!sL'!s3$!sd&!uS>W!uS<W!tr+!vG&S7H!uS-W!uS/W!uS/!s_2S7IO2Q7H!uV&!sV&2f0O6!u>>!xM+!#q_2!$\K$7JO!$|r$!+>N+6!%:`%!sk$!$DZ'VO1Q7JQ!$DC'XO1!#[l/!xK%!#[l1!v3&!#[l3!#t[%!#[lAY!#[lM!#s}$7K!#Y}8!$:P,!vi&L!%Dd:!v5&MO!$f'<!t:&N!u9A!sW-!#v^$7!%H|F7OO2S7!$cy1!$?OG]!wG7^!wG:_!wGH`!wGN`!uZ%Q!wGD!#nM%!wD9!%fS$7R!wD>!#lP$7S!wDLc!sW%T!wDGTO2S7U!#bI=d!w+2!s;$e!w+5!s>$f!w+C!sL$g!#bIMg!uB%V!tp25zQ!$KH0gO!$KH/g!$:p$UO!$:p-E!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$bi2l!#K$%!%Du$li2m!s7&!s~%mi2n!s7&!#Li$ni2o!s7&!#Li$!&kT%!#6`&!#w}$5!ue'!#7E'!vq%!#7-'7J!#9\&1JQ1R!#5{-!v@%!#6%-W!#5,%m!#4v$g01Td!sX-7W!|J0!s[&X!|M3X!xG-!#3b/000S7Y!|A6Z!$EM57Z!|D<!~x&[!x>1S7\!tm&7MO2S7]!tf,7N!t_,!$G-27^!{j<[!t6%_!tj5`!{m7_O2S7a!tc3b!#46G!%yD$7c!vj3_!vj/!%R-1S7d!vj6a!vj7e!vj<!#3B%f!u,3!%\8&7RO2S7h!vj-S!t_,U!t_3i!vj<!~a$S7j!tj5k!vj7jO2S7l!tc3m!#3\/!%iB$7n!#3_2f!vR/V!tq3o!#3S5h!vR7p!#3V;h!tG%!#pk1S7r!$IMr4TQ!$YxW!$Yu,m!$Yu;!#L9%[!vQ&Q6qO2!s5,p+01b!#5Pf!s+$l!s+$m!s+$n!s+$oQ5x!#4'+Q7XQ7YQ7ZQ7\Q7]Q7^Q7`Q!|J>7cQ7dQ7eQ7gQ7hQ7iQ7kQ7mQ7nQ7oQ7pQ!wS$!#a256sQ3LQ6t!#o@0AO2!s71@!s7'g01UE!s-&n!s-%VOQ1!#Tx$6xO3!sX'<O2S7sO3O3O3Q!#ou@Tf1!#ne53O2S7tf5Q6|!#nQ$!sH%!#p416z!#nl2!#nnE!#hib`Q!#ha$S7u!#ki'!sc?7u!sc$!'5\&O7S7v!#hvC!$}5V!$~N,6mO2S7w!%^F&7x!t?,!#oQH^Q6j!#oQ&yQ72!$~5+O8!#lk|7y!vp'70!#l;D!uL/!#q'V]!uN0!uL~w!y>Iw!y>2!t`}!uk,!#r'/4T!#o&-!#o+H!s+$S!s+$T!s+$!#nl%!s+$V!#n19!#Uc-f!'UL$f4!&|J'Gf2f3O!+}U&5f3O!$7~&15Q79f!$f+$f4f5!sK+4!#nb&77Q1df7!&}>,77f!&H:%1hf7!#;G0!s+D!#nAI!#G^-hO!#m[,!#ZN&!%t~%!#IE%1S7z!#<+-!#>T%eO1Q7z!s3&!%w9'2!%cZ'!#:$&!#AZ$f@fIfMp!%z9%2VO!$\%$!#:=wS7{O2O4Q7Ig01Vm!#V[6Q7{O3O6!#AN&I!#Zk%_!$FI'!uw%!#G5$4_!#YD,!u_+[O1O3i2p1!#ke$pp+02P!#DG/!#S`%|!#DG2Y!#@s-[!#@s2}!#DG5[!#@s6~!#DG;!$H>%!#@p/80!#DD&NO2S81!#DD,O!t\,a!t\282!#DD;\!uT$83!tg484!tg683!t`55!#H,G_!t6%6!vd3`!vd/f!u-37!vd6b!vd688!t{0!$A>/!sF$9!vU'SO2S8:!vU-T!tM,l!tM3;!vU<!#Fx$8<!tX5=!vU7<!vU5>!#Gp/!$8<$8?!#Gp2g!v=/q!tn3@!#Gp5i!v=7A!#Gp;!&%~$8B!tm3C!#65%!$m]3RQ!#Aw'!$1C'8D!$1#`]Q4U!#8n+S8E!#8l'8E!#8`H!t|&5\Q1Gf1f!w41!#6M%f!'M0%!#Vd$!vK+J!#H2~O!%`h>!#TU%!#eR5X!#5<'!#4+$8FO2S8GO2O1S8H!#55&O!#eX,!s3$!#eX&!se2O2S8IQ8!#h0&Z!s?%2S8J!#5w,6g01WVQ!t+0!s\%!sM/!#Wm&!{=%FO!#WT$G!,iQ%!wR$GQ5xQ8FQ7|Q7}Q7~Q80Q81Q82Q84Q!#34=86Q87Q88Q89Q8:Q8;Q8=Q8>Q8?Q8@Q8AQ8C!#=m2!#Ji2!$;4'xQ!#J#$!#I}1S8K!#J$=!#I^%3!s624!#In&{f4!#In2S8L!{`C!#HFE!|&?6}Q4U!&#D+!sr`5VQ72!$8N+!srDb!#D;|!tS,!$4J96O!$4o-!sx@4SQ3[g01Y3!t-$]Q5VO3!#JW'!s$'S8M!#E1WI!#Dz3!#Dw/!,OJ$f!,OI&S8NQ1Gf3f1!#DU'3f4O3Q8NQ15Q78!,{6$!#7,$Uf5f6!#e@2!s+8!#DA<IS8O!#D8-i!#D8%S8P!#C[3!%}^'!#5X$!#5b&p+01IfJfNp!&>v%2WO:S8Q!v;$!#5lx2Q8Gg01YV!#3/~!#3/,!~V-!}h-!y$&ef0f2Q3gQ3hO!y$%!y4NQ8OQ!vI~oO2O6!v@z!#M;6!#6U7!#YU$C!#Z@2B!s7,wQ!#YoI!s+5!#6d%7!#Yz%7O2O4!#6g-f2Q6z!$JL53!#ZY/6O2f7!$Izm!&7;$!#6%L!#5_875!#A/F!#XO$5WO2S8R!#T7~!#T7%!$F+'!%Y_%8S!#V%G8S!#V%R!st@R!%Z67!#DnX!uG$4VO2S8T!vp,74O2S8U!#Ya~!vn$!t1-!uh@U!#Ya~!#Ya/8T!#Ya'!#<4K!zJ$g01ZkS8V!zO$VQ6}!#<75!#ZC\i2q4__x!sF%qi2r4__x7!s4$!$Ar$!#Z_@!s%%dQ1hf2O2S8WQ15f8!#Ig$5O!$6+,!#=1%!#<X$f8!#Z6'df7!#[?$Gf!$I}6:!sJ%:!'X~-!sD,9O2f>!sc&Q1Xf8f9!#=QG!#=]H!#Zx$q!s+$r!#=o$!s+$Vf0Q8P!#>o&Lp!#Oy+!#=r+!#LB'8B!#>#-!#J'&g!#>4-O2!#JN%!&?#'2gO1f?!$I]$IfFfJ!#>D,!$Ia/!s+$!#:vl8O6i2s3Hs!$H_$si2t6Hlowl!'ub$t!tl&U!$~^&8!s4'XO6i2u3Hlb!yD$u!s+$!$H>'0!$H>9!s+$i!sLCi2v3Hrl!s3$v!$GdB!s+$!$H2Gn21!sD'2!s/$!s'$i2w5Hle!&E~%wi2x6Hmod!uw&!$J9$!&@T$g!u-Ey4Hnx!%eb$y!sTEz4Hrl!sT%z!$JoD{3Hd!sS%{!ud_|3Hlt!sM$|O!$UK$fi2}4Htb!w7%}!$MJBf0O1!&Bq;j!&Bq$4!&Y|&j!&A6Am!$G{$G!s5,!|X%!&B<&O!&A6+!tA;k!&D4Bl!#U7:!&>Y$V!sJ+O2S8X!$;c+!sE%!&:/&l!~+-!s_5Q8X!&=y%n!s<%2O!%a8%1k!uyBn!uy1n!uy+k!uy1Q4gf0!uv6m!uvCn!uv<n!u=+n!uv'Y!uv-n!uv/n!uv/!s_4Q8Y!#W~%0!s<%!uv,m!uvA20!uv0!%le$Hp!&At+!#8R%!uh-n!y{&p!t0&!&:e$!t03!$B>+1!t0$4lO!&Gk%!&;e$!&>x%!&pS%!t''!tN$!vm?!%kV&!#[v51!v4'!%k-%2S8Z!$BJ,1!vm-!s3%!#8k&!s_4Q8Z!vm&3!s<%!vm+20O1f3!uc4!&4O+!%n3$5_O!$I6-Kf!&3Z+5!w615!w6'!&6i$!v@&6!sA$!tO$!&sm-Kf!&3O+!&6Q$5d!%JL56O!%BU8!$DY+9O!%?S5!s]6L!s>'!%;W0!so1!$RL0!tV3!t>2G!s8,!ss,!#?N'4R!tZ,O2!tW8!$FQ&6O1Q4R!$Ki54!+l~%!&7:/2!tt/gg01[NS8!%8&&:O!#>E&!v}$!&F159O3S8!y#$7O2S8]O3O1f?!uf37!v_-!&8047!v}:7!v}4!&8|0!v}<8!xU:!&8o03Q4x!uk$Q!uf+<!uf+9!uf:;O!{_$9O2O3O1S8^!$Z51:!tI:;!tI+>!x`'!&8V4;!ug4!s]1!ue5Tp!&8{3!z|4<!ta'4{!ue2@!ue+=!ue:?!ue%=!ue'_f!%Ht0>!tI+A!tI7?!xf/!&9>,?!s]+B!#6J1!sa+@!y':@!vB'4~!uD2D!uD+A!uD:!+_0$2A!uD'`f!%H[0!+]K92C!w^4C!u7+!%SG%Q15Q!%V28!-<C%!tw-H!tw+E!tw:!+U:$!%i6$O1S8af0Q!%QJ-G!t++!$^H$!%mn-!$Jz4J!#8C&b!$J}8!$aC$8!+JR,]Q1_Q5BO!#L01S8!$?w05D!#sR4!$?p65DO2S8!$?i28g!#xiG!$]h$8h!#xi2!&695!s>$!'n0%!u-1i!#xx5!&6668j!#|^;!&66$8k!u<3l!w86!$]A%S8m!w89!%e-$8n!u73!sI-!'dc$8o!uB5p!#ym;V!sZ%q!uM5r!#ym6qO2S8s!uF3t!#yp/!$Iz$8u!#yp2!$Iz-6Z!tq3v!#yp5!$Iz68w!#}/0Y!t[3x!#U@+!#ya9U!#ya-!#y^e!#^,,!#]V^!&ql0!sr+!&8FF!s+$!#Xn$IQ!&7P$!#3C,Z!#3C'W!#3C9!'X}$2W!#3C$!y1&!'V<'!wN$!&7b~12E!u2$J!s+$K!#NtB!s+$M!#SSGN!sLH!&7:W!&Q=1Q15Q!&-\7:!{u%y!#@H+!#Bk47!#Bk-7O1Q8y!$in>7!s],!#}W$!-Xu%8z!tB/!#@{A!sO$;!#Dz3;!xn+!&0V$5iO2Q!#@B8!sV$=!sh4>!sh+;!ub'!&,|4;!uh/;O1Q5l!uh?;!s],!uh%!+}n%8{!tC,!uf2!t]'?!t]+<!wA+dQ5n!#@y+O2Q5pO2Q!#@9$!s^'A!s^+>!s^/r!#@6+!uR&!&+~;?!u'&?!u''!+$x%8!+$x%!#@X+!t,+!yO/!%~u$8}!#@l+!yO5@!ve/@O1Q8!+yb$5uO2Q!#@;$dQ6G!#@;+!si5C!si/C!%m8CC!s],!uK%!+zM%8!+zM%!%m5+!t73!%nI3!$}<+!%mx1!$|n%Q8a!$pu1FO!${^1!vN/!$y<$!u1>!$^B&!t,%1S9!-qJ$Q9!'#>&!#A+%!$l_&!'DX/2H!$oL$[!s2'!&jl5!$|o+S9!$oU$gQ1dQ2WQ1X!sr'!t7$LO1O1S9!&aO&!$|:%!t~%!t#3!sW+!s}$3O2f0O2O!&E|$!$nZ3H!$|b%S94!tN69!sb$!t7-93!'G83!t[$!u^'I!u^:!w1'2!tX,g01\f!t|&!%#3+H!vQ/!#EJ/8bQ8dQ8eQ!#CZ=8hQ8iQ8jQ8lQ8mQ8pQ8rQ8tQ8uQ8vQ8wQ!#>'>!$8QD!$7|,!#p?Q_Q5[!#>,-!$ZI;!#>|B!#t`-!#oy$!#>#L!uq,5\Q15Q3j!$+j$5Q8W!&O>$!$AR0!#AZ&!&O>/!$'p-ZO!$I&&!#>>5!x=&!#>A}!y5wQ6EQ!&$63!uT'!u`/fyO!&$3}ff!%a%$91!~k6!+Ra$94!~aB!%w;-!&+}-!#HI$8c!$p\-5BO!#H8&8!$FA1!#NL0E!$p??!&^@/!$v=J!#M{$!#N81!&3=-!#L~/!$v-8T!$v-M!%&r%!tv1!v2%n!tW/8o!tP,s!tP>7L!tIF7L!tB:!wr%X!uz2!s;$!$N]-!#K}/!$t|8[!$t|M[!uz<!yX/!'re%!#Pn3!si/!#Pk6!sF$!%oX&!u,>!sT-!'p}$95!u8F95O2S96!u421!#}8,!#O,9!s+$6{!&aa/1Q7t!#O:`g01^IS97!t'$}Q8TO3S98Q4UQ!s:%!$$Y$3]Q3ZO3Q5VO3S99!#Nr1g01^l!#OhT99Q3[Q98!#8^&6!$%MT!vV01GQ2W!$\4%2WQ1Xf0!#3h+f!x]&!#>]%f!-5j+2f2!sW$f!/=l$2Q7:!xb/!#9:3!$#\%f0Q7P!#?0/!'z9,!z:%Q96!#5P/]!sG$6]O2fA!#Pk~!s+$!$#O%i2~4Hlt!%I>$~!#B_%H!$|&&!#Rz5J!#Rz$HO2S9:fVO6!#Sb/KO1!sj,Q9:O3O!'>#%!#|WI!s+$y!sLHz!#R'G!#|@]!uP09!uP+!/Al6p+028!v8%6!#V4%!'7I-:O!#s0&7O1Q8]O3Q5f!#IA%!&Y:/!$cZ&!%:Q$!#t[?!&Zv%!#t[58O1!#R8+O2O2S9;!#t[,!sE$!#t[&!s3$!#t[&!s_4Q9;!#t[%:!s<%2O5S9<!#Sv+f:O3!'6Y/;!'6Y;:!v=%8O!&'S'g01_P!v@-9<Q8]!t&/!'6u/!#p2$8!#HO7!'&',J!tZ0!v^>9!v^<9!u}+!/Df&9=!v^-9!v^/9!v^/!s_4Q9=!v^&;!s<%!v^$>!'6x0nQ8]f]O6f0O7!y<,f6O6Q5f!xx,9!'#c&8O1f;!w=&!#Os$!%>|+9!%>|/<!yh%!#M0&4_f;!$e<9!sP,pf3!t<5!s2,O4g01a6!t\4!$2`'8O1f7O!#72$OO4i308HnotdonepB2130i314Hlt'pB0131i323Hb!~{$32!~UH}!#^NGF!sL%i331x!~Z1133!~ZFi341o!u#$4i357Hphase!u&%5i365Hcov!s5%6!$1VC376Hpos'!sV%7!u6+!#4e>M!sLH!#`^ii386Hhuff!tp%8!sVE95Hlen!sU%9!sU=i3:2c0!ve$:i3;5!u}$!s5$;i3<6!vt%!sk$<i3=4Hcov!s4$=!tPE>4Hpos!sT$>!vJCi3?4Hcnt!sT$?!sTE@5HwinU!sU$@!tYEA!sU$!w2$3A!sUEB5!w2$!sU$B!sUEC4Hlen!sT$C!w0?D7Hrootmx!sQ$Di3E5Hc!v}'E!|CCi3F6Hupper!sV$F!tfEG5Hwork!sU$G!sUEH5Hcnt!s5$3H!sUEI!yw$!xN%I!sUEJ6Hcode!sV%J!sVEK3Hn!vr%K!sSEL4Hmxz!sT$L!sTEM5Hmxn!sU%!&{}D3N3H!wy&!&{}D3O5Hmas!w:%!~4FP5!y%$!sU$P!yR?Q5Hinv2!}P$Qi3R5Hctx!s5%Ri3S!sD$!}n%Si3T5Hfill!s5$Ti3U5Hstep!t3$!$}}$di3V3Hcd!s9$V!tF+!z8<W4Hin!~W%Wi3X4Hct!v0%Xi3Y3s!#8y%Yi3Z2s!uC%Zi3[4!ye+[!so$po").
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

(** THE LOOP.  Bookkeeping, as priced: both per-step lemmas above are stated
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

(** THE DELIVERABLE, in [it_covers_root_pos]'s shape: root-table replication for
    every accepted [inflate_table] call.  This is huffman-id's obligation (b)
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

(** And the DIRECTIONAL form huffman-id's fetch loop instantiates ([k] quantified,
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

(** rt-scout's gate, sharpened for THIS statement.  [ItGTblCover]'s witness
    ([lens_two_ones], root 1) cannot serve here: at root 1 with both widths 1,
    [RootReplicated]'s hypothesis [i mod 2 = j mod 2] forces [i = j], so that
    call would only ever instantiate the reflexive case and a theorem that said
    nothing about distinct indices would pass it.  (Registered: an insensitive
    instance measures the instrument, not the claim.)

    So the witness is a code with a SHORT code in it — [1;2;2] at [root0 = 2],
    complete by Kraft — where the one-bit code occupies root indices 0 AND 2.
    Measured, not assumed (probe/ReplWitnessProbe.v): [o_ret = 0], [o_bits = 2],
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
