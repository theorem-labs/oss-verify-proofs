(* SPDX-License-Identifier: MIT *)
(** * ItGTblSortWin — the [inflate_table] PROLOGUE facts the root-region COVERAGE
      theorem needs: sorted-work placement, the offsets layout, and the
      max/min scans.

    SPEC-SIDE ONLY.  Imports [Spec.PngModel.Base] and [Spec.PngModel.Inftrees]
    and nothing else; so a chain
    that consumes these lemmas stays independent of any other table model.

    Shape of the development.  (A sort
    whose recursion applies the
    last symbol AFTER the recursive call would need other lemmas.)  The spec's [it_count]/[it_sort]
    are TAIL-recursive and carry the symbol index, so the whole file is built
    on SNOC lemmas ([spec_count_snoc], [spec_sort_snoc]) that convert the
    tail recursion into the template's shape.

    TRAPS, recorded here because a consumer will hit them:

    - Every peel lemma whose statement contains [let l := ... in] tests the
      BOUND VARIABLE, not the body: [destruct (Z.eqb (lens i) 0)] leaves the
      [if] unresolved and the branch's [reflexivity] then fails.  [cbv zeta]
      before any such destruct.  All the derived peels below
      ([sort_fst_snoc0_zero] and friends) are stated let-free and if-free
      precisely so no consumer has to know this.
    - A nat numeral IS a constructor application, so a lemma keyed on [S k]
      fires on the literal [1] (= [S O]).  Give the arguments explicitly
      rather than debugging occurrence order.
    - [it_findmax]/[it_findmin] BOTH need a fuel-sufficiency premise for their
      zero-above / zero-below halves; see the two [*_as_stated_false] lemmas.
*)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGTblSortWin () := "I47Corelib4Init9Datatypes3nat00I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrC47Corelib4Init5Logic3notI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums1Z01C47Corelib4Init5Logic8eq_ind_rI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4bool00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees7it_sortK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zsetC47Corelib4Init9Datatypes3fstC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init9Datatypes3sndI47Corelib4Init5Logic3and00K47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z7eqb_neqK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes3nat02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel=ItGTblSortWin:sort_snoc0C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel=ItGTblSortWin7sw_offsK47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel=ItGTblSortWin9sw_offs_1C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel=ItGTblSortWin=sw_offs_step'K47Corelib7Numbers7BinNums8positive02K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula05I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z;lt_ge_casesI47Corelib4Init5Logic2or00I47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula03".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Open Scope Z_scope.

(** [Z.of_nat] on the three literals this file needs.  [lia] is not asked to
    do this: it treats [Z.of_nat 14] as an atom in some positions. *)
Lemma zon14 : Z.of_nat 14%nat = 14. Proof. reflexivity. Qed.
Lemma zon15 : Z.of_nat 15%nat = 15. Proof. reflexivity. Qed.
Lemma zon16 : Z.of_nat 16%nat = 16. Proof. reflexivity. Qed.

(** ** The three objects under study — verbatim mirrors of [it_pre] *)

Definition sw_cnt (lens : zarr) (codes : Z) : zarr := it_count (Z.to_nat codes) 0 lens zzero.
Definition sw_offs (cnt : zarr) : zarr := it_offs 14%nat 1 cnt (zset zzero 1 0).
Definition sw_work (lens : zarr) (codes : Z) : zarr :=
  snd (it_sort (Z.to_nat codes) 0 lens (sw_offs (sw_cnt lens codes)) zzero).

(** ** Peeling the tail recursions from the BACK *)

Lemma spec_sort_step : forall n i lens offs work,
  it_sort (S n) i lens offs work
  = (let l := lens i in
     if Z.eqb l 0 then it_sort n (i + 1) lens offs work
     else it_sort n (i + 1) lens (zset offs l (offs l + 1)) (zset work (offs l) i)).
Proof. intros. reflexivity. Qed.

Lemma spec_sort_snoc : forall n i lens offs work,
  it_sort (S n) i lens offs work
  = (let l := lens (i + Z.of_nat n) in
     if Z.eqb l 0 then it_sort n i lens offs work
     else (zset (fst (it_sort n i lens offs work)) l
                (fst (it_sort n i lens offs work) l + 1),
           zset (snd (it_sort n i lens offs work))
                (fst (it_sort n i lens offs work) l)
                (i + Z.of_nat n))).
Proof.
  induction n as [|k IH]; intros i lens offs work.
  - rewrite spec_sort_step. cbn [it_sort fst snd]. cbv zeta.
    rewrite Z.add_0_r. destruct (Z.eqb (lens i) 0); reflexivity.
  - rewrite (spec_sort_step (S k) i lens offs work).
    rewrite (spec_sort_step k i lens offs work).
    cbv zeta.
    destruct (Z.eqb (lens i) 0) eqn:E0.
    + rewrite (IH (i + 1) lens offs work).
      replace (i + 1 + Z.of_nat k) with (i + Z.of_nat (S k)) by lia.
      reflexivity.
    + rewrite (IH (i + 1) lens _ _).
      replace (i + 1 + Z.of_nat k) with (i + Z.of_nat (S k)) by lia. reflexivity.
Qed.

Lemma spec_count_step : forall n i lens cnt,
  it_count (S n) i lens cnt
  = it_count n (i + 1) lens (zset cnt (lens i) (cnt (lens i) + 1)).
Proof. intros. reflexivity. Qed.

Lemma spec_count_snoc : forall n i lens cnt,
  it_count (S n) i lens cnt
  = (let l := lens (i + Z.of_nat n) in
     zset (it_count n i lens cnt) l (it_count n i lens cnt l + 1)).
Proof.
  induction n as [|k IH]; intros i lens cnt.
  - cbn [it_count]. cbv zeta. rewrite Z.add_0_r. reflexivity.
  - rewrite (spec_count_step (S k) i lens cnt).
    rewrite (spec_count_step k i lens cnt).
    cbv zeta. rewrite (IH (i + 1) lens (zset cnt (lens i) (cnt (lens i) + 1))).
    replace (i + 1 + Z.of_nat k) with (i + Z.of_nat (S k)) by lia. reflexivity.
Qed.

(** The peels the rest of the file uses: START INDEX 0, let-free and if-free,
    so that neither the [cbv zeta] trap nor an unresolved [if] can reach a
    consumer. *)

Lemma count_snoc0 : forall n lens cnt,
  it_count (S n) 0 lens cnt
  = zset (it_count n 0 lens cnt) (lens (Z.of_nat n))
         (it_count n 0 lens cnt (lens (Z.of_nat n)) + 1).
Proof.
  intros n lens cnt. rewrite (spec_count_snoc n 0 lens cnt). cbv zeta.
  rewrite Z.add_0_l. reflexivity.
Qed.

Lemma count_hit0 : forall n lens cnt,
  it_count (S n) 0 lens cnt (lens (Z.of_nat n))
  = it_count n 0 lens cnt (lens (Z.of_nat n)) + 1.
Proof. intros n lens cnt. rewrite (count_snoc0 n lens cnt). apply zset_same. Qed.

Lemma count_miss0 : forall n lens cnt l,
  l <> lens (Z.of_nat n) ->
  it_count (S n) 0 lens cnt l = it_count n 0 lens cnt l.
Proof.
  intros n lens cnt l H. rewrite (count_snoc0 n lens cnt). now apply zset_other.
Qed.

Lemma sort_snoc0 : forall n lens offs work,
  it_sort (S n) 0 lens offs work
  = (let l := lens (Z.of_nat n) in
     if Z.eqb l 0 then it_sort n 0 lens offs work
     else (zset (fst (it_sort n 0 lens offs work)) l
                (fst (it_sort n 0 lens offs work) l + 1),
           zset (snd (it_sort n 0 lens offs work))
                (fst (it_sort n 0 lens offs work) l)
                (Z.of_nat n))).
Proof.
  intros n lens offs work. rewrite (spec_sort_snoc n 0 lens offs work).
  cbv zeta. rewrite Z.add_0_l. reflexivity.
Qed.

Lemma sort_fst_snoc0_zero : forall n lens offs work,
  lens (Z.of_nat n) = 0 ->
  fst (it_sort (S n) 0 lens offs work) = fst (it_sort n 0 lens offs work).
Proof.
  intros n lens offs work H.
  rewrite (sort_snoc0 n lens offs work). cbv zeta. rewrite H. reflexivity.
Qed.

Lemma sort_fst_snoc0_nz : forall n lens offs work,
  lens (Z.of_nat n) <> 0 ->
  fst (it_sort (S n) 0 lens offs work)
  = zset (fst (it_sort n 0 lens offs work)) (lens (Z.of_nat n))
         (fst (it_sort n 0 lens offs work) (lens (Z.of_nat n)) + 1).
Proof.
  intros n lens offs work H.
  rewrite (sort_snoc0 n lens offs work). cbv zeta.
  apply Z.eqb_neq in H as ->. reflexivity.
Qed.

Lemma sort_snd_snoc0_zero : forall n lens offs work,
  lens (Z.of_nat n) = 0 ->
  snd (it_sort (S n) 0 lens offs work) = snd (it_sort n 0 lens offs work).
Proof.
  intros n lens offs work H.
  rewrite (sort_snoc0 n lens offs work). cbv zeta. rewrite H. reflexivity.
Qed.

Lemma sort_snd_snoc0_nz : forall n lens offs work,
  lens (Z.of_nat n) <> 0 ->
  snd (it_sort (S n) 0 lens offs work)
  = zset (snd (it_sort n 0 lens offs work))
         (fst (it_sort n 0 lens offs work) (lens (Z.of_nat n)))
         (Z.of_nat n).
Proof.
  ltac2:(KReplay.run1 (kr_t_ItGTblSortWin ()) [] "p%1p'2g0000g000OS10Q10i201xpB1120g000mS11Q11g002FS12g002_S13Q10f2g0039S14f3O1O1g003YS15O3O1g0047S16g004UQ11Q11O2S17f3Q14f4O1O1S18Q10g0055S19Q17g005US1:f0Q15O2g0062S1;f5Q15f4f3f2O5S1<g007RS1=Q11Q11g0082S1>g009KS1?Q11Q11Q1<O3f0g009hS1@Q1?Q11Q11Q1<f0O4S1Ag00:ES1Bg00:cS1CO1O2O3Q1>g00;HS1DQ11Q11Q1<O3S1EQ1AQ14f5O1O3O4n0100000020000i211lpB2121S1FQ17Q13Q11Q1DQ11Q11f0O3Q1>Q1EQ1?Q11Q11Q1<f4Q14f5O1O1S1GO4Q14f5O1O3O3i221ppB0122Q10Q10g00;eQ13Q19Q1:f1f0O2g00<@S1HO3Q12Q13Q10f2f1O3O1S1IpB1000Q12Q13Q10f1f0O3O1Q13Q19Q1:f2f1O2Q1HO3pB1000S1JQ1IQ13Q19Q1:f3f2O2Q1HO3pB1000g00<`f1f0O2f0n2001000000120000000i231ypB0123pB0120Q10Q10Q1JpB1123pB1120f0Q1GQ15f1O3Q13Q19Q1:Q1GQ15O2Q1HO3Q16Q19Q1HQ19Q13Q11Q1DQ11Q11Q19Q17f0Q1;f7Q15f6f5f4O5S1KQ1=Q11Q11Q1>Q1?Q11Q11Q1KO3f6Q14f7O1O1S1LQ1@Q1?Q11Q11Q1KQ1LO4S1MQ1BQ1CO1O2O3Q1>Q1DQ11Q11Q1KO3Q1MQ14f7O1O3S1NO4n0100000020001O3Q1NO3i241bpB0124g00=AQ11Q1>Q1DQ11Q11Q1;f6Q15f5f4f3O5S1OO3Q1?Q11Q11Q1Of5Q14f6O1O1S1PO4Q14f6O1O3O2Q1:Q1PQ15O2f0O6i251HpB2125i262H0pB2126Q13Q11Q1DQ11Q11Q1FO3Q1>Q1DQ11Q11Q1;f4Q15f3f2f1O5S1QO3Q1?Q11Q11Q1QQ18O4Q14f4O1O3O3eQ1;g00=[f4O1Q15f3f2f1O5g00>:f4f3f2f1O4O6pB0125i274workpB0127i284offspB0128i294lenspB0129i2:1npB012:o").
Qed.

(** ** LEMMA 1 — the histogram is nonnegative *)

Lemma count_nonneg_gen : forall n i lens cnt,
  (forall l, 0 <= cnt l) -> forall l, 0 <= it_count n i lens cnt l.
Proof.
  induction n as [|k IH]; intros i lens cnt Hc l; cbn [it_count].
  - apply Hc.
  - apply IH. intros l'. unfold zset. destruct (Z.eqb l' (lens i)).
    + specialize (Hc (lens i)). lia.
    + apply Hc.
Qed.

Lemma count_zzero_nonneg : forall n i lens l, 0 <= it_count n i lens zzero l.
Proof.
  intros n i lens l. apply count_nonneg_gen.
  intros l'. unfold zzero, zconst. lia.
Qed.

Lemma sw_cnt_nonneg : forall lens codes l, 0 <= sw_cnt lens codes l.
Proof. intros lens codes l. unfold sw_cnt. apply count_zzero_nonneg. Qed.

(** The prefix histogram never exceeds the full one. *)
Lemma count_mono : forall m n i lens cnt l,
  (n <= m)%nat -> it_count n i lens cnt l <= it_count m i lens cnt l.
Proof.
  induction m as [|k IH]; intros n i lens cnt l H.
  - replace n with O by lia. lia.
  - destruct (Nat.eq_dec n (S k)) as [->|Hne]; [lia|].
    assert (Hk : (n <= k)%nat) by lia.
    specialize (IH n i lens cnt l Hk).
    rewrite (spec_count_snoc k i lens cnt). cbv zeta.
    destruct (Z.eq_dec l (lens (i + Z.of_nat k))) as [->|Hd].
    + rewrite zset_same. lia.
    + rewrite zset_other by exact Hd. exact IH.
Qed.

(** ** LEMMAS 2-4 — the cumulative offsets layout *)

(** Indices at or below the scan's start are never written. *)
Lemma it_offs_below : forall n len cnt offs j,
  j <= len -> it_offs n len cnt offs j = offs j.
Proof.
  induction n as [|k IH]; intros len cnt offs j Hj; cbn [it_offs]; [reflexivity|].
  rewrite IH by lia. apply zset_other. lia.
Qed.

(** The step relation, at an arbitrary start and fuel. *)
Lemma it_offs_step_gen : forall n len cnt offs j,
  len < j <= len + Z.of_nat n ->
  it_offs n len cnt offs j = it_offs n len cnt offs (j - 1) + cnt (j - 1).
Proof.
  induction n as [|k IH]; intros len cnt offs j Hj.
  - cbn [Z.of_nat] in Hj. lia.
  - cbn [it_offs].
    destruct (Z.eq_dec j (len + 1)) as [->|Hne].
    + rewrite it_offs_below by lia. rewrite it_offs_below by lia.
      replace (len + 1 - 1) with len by lia.
      rewrite zset_same. rewrite zset_other by lia. reflexivity.
    + rewrite (IH (len + 1) cnt (zset offs (len + 1) (offs len + cnt len)) j)
        by (rewrite Nat2Z.inj_succ in Hj; lia).
      reflexivity.
Qed.

Lemma sw_offs_1 : forall cnt, sw_offs cnt 1 = 0.
Proof.
  intros cnt. unfold sw_offs. rewrite it_offs_below by lia. apply zset_same.
Qed.

Lemma sw_offs_step : forall cnt l,
  1 <= l <= 14 -> sw_offs cnt (l + 1) = sw_offs cnt l + cnt l.
Proof.
  intros cnt l Hl. unfold sw_offs.
  rewrite it_offs_step_gen by (rewrite zon14; lia).
  replace (l + 1 - 1) with l by lia. reflexivity.
Qed.

(** Same fact with the successor index supplied as a separate equation, so a
    caller can instantiate it at LITERAL indices ([sw_offs cnt 2 = ...]) and
    not at [sw_offs cnt (1 + 1)], which is a different [lia] atom. *)
Lemma sw_offs_step' : forall cnt a b,
  1 <= a <= 14 -> b = a + 1 -> sw_offs cnt b = sw_offs cnt a + cnt a.
Proof. intros cnt a b Ha ->. apply sw_offs_step. exact Ha. Qed.

(** NOTE the shape change: [1 <= a <= b <= 15] does NOT parse in Rocq (the
    chained-comparison notations are 3-ary only, so the 4-chain is read as
    [(1 <= a <= b) <= 15] and is a type error).  Split into two premises. *)
Lemma sw_offs_mono : forall cnt a b,
  (forall i, 1 <= i <= 15 -> 0 <= cnt i) ->
  1 <= a <= b -> b <= 15 -> sw_offs cnt a <= sw_offs cnt b.
Proof.
  intros cnt a b Hnn Hab Hb.
  remember (Z.to_nat (b - a)) as d eqn:Hd. revert a b Hab Hb Hd.
  induction d as [|d IH]; intros a b Hab Hb Hd.
  - replace b with a by lia. lia.
  - specialize (IH (a + 1) b ltac:(lia) ltac:(lia) ltac:(lia)).
    pose proof (sw_offs_step cnt a ltac:(lia)) as Hs.
    specialize (Hnn a ltac:(lia)). lia.
Qed.

(** ** The running offsets during the sort *)

Lemma sort_offs_advance0 : forall n lens offs0 wk0 l,
  l <> 0 ->
  fst (it_sort n 0 lens offs0 wk0) l = offs0 l + it_count n 0 lens zzero l.
Proof.
  intros n lens offs0 wk0 l Hl.
  induction n as [|k IH].
  - cbn [it_sort it_count fst]. unfold zzero, zconst. lia.
  - destruct (Z.eq_dec (lens (Z.of_nat k)) 0) as [Hz|Hnz].
    + rewrite (sort_fst_snoc0_zero k lens offs0 wk0 Hz).
      rewrite IH. rewrite (count_miss0 k lens zzero l) by (rewrite Hz; exact Hl).
      reflexivity.
    + rewrite (sort_fst_snoc0_nz k lens offs0 wk0 Hnz).
      destruct (Z.eq_dec l (lens (Z.of_nat k))) as [->|Hne].
      * rewrite zset_same. rewrite IH. rewrite (count_hit0 k lens zzero). lia.
      * rewrite zset_other by exact Hne. rewrite IH.
        rewrite (count_miss0 k lens zzero l) by exact Hne. reflexivity.
Qed.

(** ** LEMMA 5 — the placement theorem

    Symbols of length [l] occupy exactly the work slots
    [[sw_offs cnt l, sw_offs cnt l + sw_cnt lens codes l)].

    Stated at an arbitrary PREFIX [n] of the sort (the prefix count is the
    window WIDTH, the FULL count's layout supplies the offsets), which is what
    makes the induction go through: the windows are disjoint only because
    [sw_offs] is the cumulative layout of the FULL counts.

    [lens i <= 15] is load-bearing, not decoration, and this is STRONGER than
    the template needed.  The template's [it_offs] is monotone at every index,
    so [0 <= lens i] sufficed there.  Here [sw_offs] has fuel 14: it is only
    a cumulative layout on [1..15], so the disjointness argument needs the
    placed length to be INSIDE that range, i.e. [lens i <= 15]. *)
Lemma places_prefix : forall lens codes cnt n s l,
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  cnt = sw_cnt lens codes ->
  (n <= Z.to_nat codes)%nat ->
  1 <= l <= 15 ->
  sw_offs cnt l <= s < sw_offs cnt l + it_count n 0 lens zzero l ->
  lens (snd (it_sort n 0 lens (sw_offs cnt) zzero) s) = l.
Proof.
  intros lens codes cnt n s l Hlens Hcnt Hn Hl Hs.
  assert (Hnn : forall i, 1 <= i <= 15 -> 0 <= cnt i)
    by (intros i _; rewrite Hcnt; apply sw_cnt_nonneg).
  revert Hn Hs. induction n as [|k IH]; intros Hn Hs.
  - cbn [it_count] in Hs. unfold zzero, zconst in Hs. lia.
  - assert (Hkr : 0 <= Z.of_nat k < codes) by lia.
    assert (Hoff : forall l', l' <> 0 ->
              fst (it_sort k 0 lens (sw_offs cnt) zzero) l'
              = sw_offs cnt l' + it_count k 0 lens zzero l')
      by (intros l' Hl'; apply sort_offs_advance0; exact Hl').
    destruct (Z.eq_dec (lens (Z.of_nat k)) 0) as [Hz|Hnz].
    + rewrite (sort_snd_snoc0_zero k lens (sw_offs cnt) zzero Hz).
      apply IH; [lia|].
      rewrite (count_miss0 k lens zzero l) in Hs by (rewrite Hz; lia). exact Hs.
    + rewrite (sort_snd_snoc0_nz k lens (sw_offs cnt) zzero Hnz).
      assert (Hl'r : 1 <= lens (Z.of_nat k) <= 15)
        by (specialize (Hlens (Z.of_nat k) Hkr); lia).
      destruct (Z.eq_dec l (lens (Z.of_nat k))) as [Heq|Hne].
      * assert (Hc2 : it_count (S k) 0 lens zzero l
                      = it_count k 0 lens zzero l + 1)
          by (rewrite Heq; apply (count_hit0 k lens zzero)).
        rewrite Hc2 in Hs.
        destruct (Z.eq_dec s (fst (it_sort k 0 lens (sw_offs cnt) zzero)
                                  (lens (Z.of_nat k)))) as [->|Hsne].
        -- rewrite zset_same. symmetry. exact Heq.
        -- rewrite zset_other by exact Hsne.
           apply IH; [lia|].
           rewrite Hoff in Hsne by exact Hnz.
           rewrite <- Heq in Hsne. lia.
      * rewrite (count_miss0 k lens zzero l) in Hs by exact Hne.
        assert (Hd : s <> fst (it_sort k 0 lens (sw_offs cnt) zzero)
                            (lens (Z.of_nat k))).
        { rewrite Hoff by exact Hnz.
          assert (Hlt : it_count k 0 lens zzero (lens (Z.of_nat k))
                        < cnt (lens (Z.of_nat k))).
          { rewrite Hcnt. unfold sw_cnt.
            pose proof (count_mono (Z.to_nat codes) (S k) 0 lens zzero
                          (lens (Z.of_nat k)) Hn) as Hm.
            rewrite (count_hit0 k lens zzero) in Hm. lia. }
          assert (Hle : it_count k 0 lens zzero l <= cnt l)
            by (rewrite Hcnt; unfold sw_cnt; apply count_mono; lia).
          pose proof (count_zzero_nonneg k 0 lens (lens (Z.of_nat k))) as Hcnn.
          destruct (Z.lt_ge_cases l (lens (Z.of_nat k))) as [Hlt2|Hge].
          - pose proof (sw_offs_mono cnt (l + 1) (lens (Z.of_nat k))
                          Hnn ltac:(lia) ltac:(lia)) as Hmono.
            rewrite sw_offs_step in Hmono by lia. lia.
          - pose proof (sw_offs_mono cnt (lens (Z.of_nat k) + 1) l
                          Hnn ltac:(lia) ltac:(lia)) as Hmono.
            rewrite sw_offs_step in Hmono by lia. lia. }
        rewrite zset_other by exact Hd. apply IH; [lia|]. exact Hs.
Qed.

Theorem sw_places : forall lens codes l s,
  0 <= codes ->
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  1 <= l <= 15 ->
  sw_offs (sw_cnt lens codes) l <= s
    < sw_offs (sw_cnt lens codes) l + sw_cnt lens codes l ->
  lens (sw_work lens codes s) = l.
Proof.
  intros lens codes l s Hc Hlens Hl Hs. unfold sw_work.
  apply (places_prefix lens codes (sw_cnt lens codes) (Z.to_nat codes) s l);
    [ exact Hlens | reflexivity | lia | exact Hl | exact Hs ].
Qed.

(** ** LEMMA 6 — the windows tile [[0, N)]

    Pure tiling: it needs neither the [lens] bound nor nonnegativity of the
    counts, only [sw_offs cnt 1 = 0] and the step equation.  The general form
    is stated over an arbitrary [cnt] for exactly that reason. *)
Lemma sw_window_exists_gen : forall cnt s,
  0 <= s < sw_offs cnt 15 + cnt 15 ->
  exists l, 1 <= l <= 15 /\ sw_offs cnt l <= s < sw_offs cnt l + cnt l.
Proof.
  ltac2:(KReplay.run1 (kr_t_ItGTblSortWin ()) [] "p%1p%2p%3p'2g000mg000OS10g00;eS11g00?bS12g003YS13f0O2g00@>S14f0g009hS15g00@ZS16f1g00:ES17g00B?S18Q18Q18g00:cS19O1O1S1:O1S1;O1S1<O2f1Q1<O1O2O2O2g00Bdf2O1g002_S1=Q10Q16f2Q17Q19O1O2Q13O3g00DKS1>f3Q17Q19O1Q17g00F6S1?Q19O1O1S1@g00F[S1Ag00G;S1BO1g00GgS1CQ1BO1g00HGS1DQ10O1g00HeS1EQ10O1g00ICS1Fg00IgS1GQ10O1g00JRS1Hg00K1S1IQ1Ig00KQS1Jg00L1S1KQ1GQ10O1Q1HQ1IQ1IQ1Jg00LUS1LQ10g00M@S1MQ10Q17Q19O1O2S1Ng00McS1OQ1NO4g00NJS1PO7S1QQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1MQ10Q17Q1?Q1:O1S1RO1S1SO2S1TO4Q1PO7S1UO7g00NjQ1GQ10O1Q1JO2S1Vg00OLf0f2g00=Ag0055S1Wg00P>S1XO2Q1=Q1Wg00P^f0f2O2Q1XO3dg00QJQ10Q13f1O3O4S1Yi204__ffpB2120i218__varmappB2121i225__witpB2122Q11Q12Q17Q19O1Q17Q19O1O2S1ZQ12Q17Q19O1Q1SO2S1[O2f0i237__arithpB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1@O2S1\g00QiS1]g00RPS1^Q10Q1NQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1@Q15Q17Q19O1Q17Q19O1O2O3f0pB2123O5Q1=Q10Q16f3Q1@O2Q15Q16f3Q17Q19O1O2f3Q17Q19O1O1O2O3Q1>f4Q1@Q17Q18Q19O1O1S1_Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1\O4Q1PO7S1`Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1\Q1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1@O2S1aQ12Q1@Q1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1_O2S1bQ1]Q1^Q10Q1\Q1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1_Q15Q1@Q17Q19O1O2O3f0pB2123O5Q1=Q10Q16f4Q1_O2Q15Q16f4Q1@O2f4Q1@O1O2O3Q1>f5Q1_Q17Q1?Q1?Q19O1O1S1cO1S1dQ1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1bO4Q1PO7S1eQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1bQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1_O2S1fQ12Q1_Q1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1dO2S1gQ1]Q1^Q10Q1bQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1dQ15Q1_Q17Q19O1O2O3f0pB2123O5Q1=Q10Q16f5Q1dO2Q15Q16f5Q1_O2f5Q1_O1O2O3Q1>f6Q1dQ17Q18Q1?Q19O1O1S1hO1S1iQ1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1gO4Q1PO7S1jQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1gQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1dO2S1kQ12Q1dQ1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1iO2S1lQ1]Q1^Q10Q1gQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1iQ15Q1dQ17Q19O1O2O3f0pB2123O5Q1=Q10Q16f6Q1iO2Q15Q16f6Q1dO2f6Q1dO1O2O3Q1>f7Q1iQ17Q1?Q18Q19O1O1S1mO1S1nQ1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1lO4Q1PO7S1oQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1lQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1iO2S1pQ12Q1iQ1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1nO2S1qQ1]Q1^Q10Q1lQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1nQ15Q1iQ17Q19O1O2O3f0pB2123O5Q1=Q10Q16f7Q1nO2Q15Q16f7Q1iO2f7Q1iO1O2O3Q1>f8Q1nQ17Q1:O1S1rQ1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1qO4Q1PO7S1sQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1qQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1nO2S1tQ12Q1nQ1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1rO2S1uQ1]Q1^Q10Q1qQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1rQ15Q1nQ17Q19O1O2O3f0pB2123O5Q1=Q10Q16f8Q1rO2Q15Q16f8Q1nO2f8Q1nO1O2O3Q1>f9Q1rQ17Q1?Q1cO1S1vO1S1wQ1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1uO4Q1PO7S1xQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1uQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1rO2S1yQ12Q1rQ1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1wO2S1zQ1]Q1^Q10Q1uQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1wQ15Q1rQ17Q19O1O2O3f0pB2123O5Q1=Q10Q16f9Q1wO2Q15Q16f9Q1rO2f9Q1rO1O2O3Q1>f:Q1wQ17Q18Q1cO1S1{O1S1|Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ1zO4Q1PO7S1}Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1zQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1wO2S1~Q12Q1wQ1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1|O2S20Q1]Q1^Q10Q1zQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1|Q15Q1wQ17Q19O1O2O3f0pB2123O5Q1=Q10Q16f:Q1|O2Q15Q16f:Q1wO2f:Q1wO1O2O3Q1>f;Q1|Q17Q1?Q1hO1S21O1S22Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ20O4Q1PO7S23Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q20Q1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q1|O2S24Q12Q1|Q1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q22O2S25Q1]Q1^Q10Q20Q1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q22Q15Q1|Q17Q19O1O2O3f0pB2123O5Q1=Q10Q16f;Q22O2Q15Q16f;Q1|O2f;Q1|O1O2O3Q1>f<Q22Q17Q18Q1hO1S26O1S27Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ25O4Q1PO7S28Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q25Q1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q22O2S29Q12Q22Q1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q27O2S2:Q1]Q1^Q10Q25Q1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q27Q15Q22Q17Q19O1O2O3f0pB2123O5Q1=Q10Q16f<Q27O2Q15Q16f<Q22O2f<Q22O1O2O3Q1>f=Q27Q17Q1?Q1mO1S2;O1S2<Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ2:O4Q1PO7S2=Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2:Q1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q27O2S2>Q12Q27Q1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q2<O2S2?Q1]Q1^Q10Q2:Q1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q2<Q15Q27Q17Q19O1O2O3f0pB2123O5Q1=Q10Q16f=Q2<O2Q15Q16f=Q27O2f=Q27O1O2O3Q1>f>Q2<Q17Q18Q1mO1S2@O1S2AQ1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ2?O4Q1PO7S2BQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2?Q1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q2<O2S2CQ12Q2<Q1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q2AO2S2DQ1]Q1^Q10Q2?Q1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q2AQ15Q2<Q17Q19O1O2O3f0pB2123O5Q1=Q10Q16f>Q2AO2Q15Q16f>Q2<O2f>Q2<O1O2O3Q1>f?Q2AQ1SQ1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ2DO4Q1PO7S2EQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2DQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q12Q17Q19O1Q2AO2S2FQ12Q2AQ1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1TQ1]Q1^Q10Q2DQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1SQ15Q2AQ17Q19O1O2O3f0pB2123O5Q1=Q10Q16f?Q1SO2Q15Q16f?Q2AO2f?Q2AO1O2O3Q1>f@Q1SQ1<Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1UQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1TQ1OQ1TO4Q1PO7O7Q1VQ1YpB2120pB2121pB2122Q11Q1[Q12Q1SQ1SO2O2f0pB2123Q1AQ1BO1Q1CQ1BO1Q1DQ10O1Q1EQ10O1Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1MQ10Q1<O2S2GQ1]Q1^Q10Q1TQ1NO3O4Q1PO7Q1VQ1YpB2120pB2121pB2122Q1=Q10Q1<Q15Q1SQ17Q19O1O2O3f0pB2123O5Q1=Q10Q16f@Q1<O2Q15Q16f@Q1SO2f@Q1SO1O2O3g00S3S2Hf@Q16fAQ1@O2S2IO2g00SXS2JQ14f@Q2IO2Q12Q2If@O2O2Q2JQ14fAQ16fBQ1@O2S2KO2Q12Q2KfAO2g00T2S2LQ10Q10Q11Q11Q12Q17Q19O1f0O2Q12f0Q1<O2O2S2MQ11Q12Q16fDf0O2S2NfCO2Q14fCQ15Q2NfDf0O1O2O2O2O2i241lpB0124O2f0Q14fBQ16fCQ1@O2S2OO2g00TLS2PQ10Q10Q11Q2MQ11Q12Q16fEf0O2S2QfDO2Q14fDQ15Q2QfEf0O1O2O2O2O2pB0124Q17Q19O1p-0Q10Q10Q10Q10g00TfS2RQ1Bg00UFS2Sg00V2S2TQ10g00V[S2UQ10g00=[S2VQ2Vg00WDS2WO1O1S2XO2Q2TQ10Q2UQ10Q2VQ2WO1O2Q2UQ10Q2WO2S2YO3S2ZO3g00WcS2[O2Q2RQ1BQ2SQ2TQ10Q2UQ10Q2VQ2VQ2XO1S2\O1O2Q2TQ10Q2UQ10Q2\O2S2]Q2YO3O3Q2[O2Q1AQ1BO1O3O3Q1CQ1BO1g00XOS2^Q10Q2^Q10Q1DQ10O1f2g00XmS2_Q10f4O2S2`O4f1Q2_Q10f3O2S2aO4Q1EQ10O1g00YKS2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10g00YoS2cQ10Q1?Q19O1O2S2dg00ZRS2eQ2cQ10Q1mO2S2fO4Q1PO7g00[9S2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2fQ1]Q1^Q10Q2cQ10Q19O2S2hQ2cQ10Q18Q19O1O2O3S2iO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2hQ1]Q1MQ10Q13O2S2jO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2jQ1OQ2dO4Q1PO7g00[[S2kQ1GQ10O1Q1HQ1IQ1IQ1Jf6O6O7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1QQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1NQ1OQ2GO4Q1PO7S2lO7Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2hQ1OQ2dO4Q1PO7S2mQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2iO4Q1PO7S2nO7S2oO7O8O8O8O8Q1VQ1YpB2120pB2121pB2122i254__x1pB0125i264__x2pB0126i274__x3pB0127i284__x4pB0128i294__p1pB0129p-0Q10Q10Q10Q10Q14f1f3O2S2pQ1=Q10f4Q15f1f3O2S2qO3Q1=Q10f2Q13O3Q11Q12Q13f4O2f7O2Q11Q11Q1ZQ12Q17Q19O1Q1<O2S2rO2Q11Q12f4f5O2Q14f5Q15f4f6O2O2O2O2pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB1128pB1129f0Q14fDQ15Q16fEQ1<O2fEQ1<O1O2O2Q16fEQ1@O2fEQ17Q19O1O1fDQ16fEQ17Q19O1O2f1fAfBfCO9pB2123O4i2:1HpB012:f0O1Q12Q2OfBO2Q2HfCQ16fDQ1_O2S2sO2Q2JQ14fCQ2sO2Q12Q2sfCO2O2Q2JQ14fDQ16fEQ1_O2S2tO2Q12Q2tfDO2Q2LQ10Q10Q11Q2MQ11Q12Q16fGf0O2S2ufFO2Q14fFQ15Q2ufGf0O1O2O2O2O2pB0124O2f0Q14fEQ16fFQ1_O2S2vO2Q2PQ10Q10Q11Q2MQ11Q12Q16fHf0O2S2wfGO2Q14fGQ15Q2wfHf0O1O2O2O2O2pB0124Q1@Q10Q10Q10Q10Q2RQ1BQ2SQ2TQ10Q2]Q2ZO3Q2[O2Q1AQ1BO1O3S2xQ1CQ1BO1Q2^Q10Q2^Q10Q2^Q10Q2`f4Q1DQ10O1O4S2yf2Q1DQ10O1O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1vO2S2zO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2zQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1`Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1\Q1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ12f1f2O2S2{Q1=Q10f5Q15f2f4O2S2|O3S2}Q11Q11Q1aQ12Q1@Q1<O2O2Q11Q12f3f4O2Q14f4Q15f3f5O2O2O2S2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fHQ1_O2fHQ1@O1fGQ16fHQ1@O2f1f4fCO7pB2123O4i2;2H2pB012;f0O1Q12Q2vfEO2Q2HfFQ16fGQ1dO2S30O2Q2JQ14fFQ30O2Q12Q30fFO2O2Q2JQ14fGQ16fHQ1dO2S31O2Q12Q31fGO2Q2LQ10Q10Q11Q2MQ11Q12Q16fJf0O2S32fIO2Q14fIQ15Q32fJf0O1O2O2O2O2pB0124O2f0Q14fHQ16fIQ1dO2S33O2Q2PQ10Q10Q11Q2MQ11Q12Q16fKf0O2S34fJO2Q14fJQ15Q34fKf0O1O2O2O2O2pB0124Q1_Q10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q1DQ10O1f2Q2yO4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q21O2S35O4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q35Q1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1eQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1bQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q1fQ12Q1_Q1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fKQ1dO2fKQ1_O1fJQ16fKQ1_O2f1f4fEO7pB2123O4i2<2H3pB012<f0O1Q12Q33fHO2Q2HfIQ16fJQ1iO2S36O2Q2JQ14fIQ36O2Q12Q36fIO2O2Q2JQ14fJQ16fKQ1iO2S37O2Q12Q37fJO2Q2LQ10Q10Q11Q2MQ11Q12Q16fMf0O2S38fLO2Q14fLQ15Q38fMf0O1O2O2O2O2pB0124O2f0Q14fKQ16fLQ1iO2S39O2Q2PQ10Q10Q11Q2MQ11Q12Q16fNf0O2S3:fMO2Q14fMQ15Q3:fNf0O1O2O2O2O2pB0124Q1dQ10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q2^Q10Q1DQ10O1f4Q2`O4S3;f2Q1DQ10O1O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q2;O2S3<O4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3<Q1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1jQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1gQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q1kQ12Q1dQ1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fNQ1iO2fNQ1dO1fMQ16fNQ1dO2f1f4fGO7pB2123O4i2=2H4pB012=f0O1Q12Q39fKO2Q2HfLQ16fMQ1nO2S3=O2Q2JQ14fLQ3=O2Q12Q3=fLO2O2Q2JQ14fMQ16fNQ1nO2S3>O2Q12Q3>fMO2Q2LQ10Q10Q11Q2MQ11Q12Q16fPf0O2S3?fOO2Q14fOQ15Q3?fPf0O1O2O2O2O2pB0124O2f0Q14fNQ16fOQ1nO2S3@O2Q2PQ10Q10Q11Q2MQ11Q12Q16fQf0O2S3AfPO2Q14fPQ15Q3AfQf0O1O2O2O2O2pB0124Q1iQ10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q1DQ10O1f2Q3;O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1RO2S3BO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3BQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1oQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1lQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q1pQ12Q1iQ1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fQQ1nO2fQQ1iO1fPQ16fQQ1iO2f1f4fIO7pB2123O4i2>2H5pB012>f0O1Q12Q3@fNO2Q2HfOQ16fPQ1rO2S3CO2Q2JQ14fOQ3CO2Q12Q3CfOO2O2Q2JQ14fPQ16fQQ1rO2S3DO2Q12Q3DfPO2Q2LQ10Q10Q11Q2MQ11Q12Q16fSf0O2S3EfRO2Q14fRQ15Q3EfSf0O1O2O2O2O2pB0124O2f0Q14fQQ16fRQ1rO2S3FO2Q2PQ10Q10Q11Q2MQ11Q12Q16fTf0O2S3GfSO2Q14fSQ15Q3GfTf0O1O2O2O2O2pB0124Q1nQ10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q2^Q10Q2yf4Q1DQ10O1O4S3Hf2Q1DQ10O1O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q1vO1O2S3IO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3IQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1sQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1qQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q1tQ12Q1nQ1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fTQ1rO2fTQ1nO1fSQ16fTQ1nO2f1f4fKO7pB2123O4i2?2H6pB012?f0O1Q12Q3FfQO2Q2HfRQ16fSQ1wO2S3JO2Q2JQ14fRQ3JO2Q12Q3JfRO2O2Q2JQ14fSQ16fTQ1wO2S3KO2Q12Q3KfSO2Q2LQ10Q10Q11Q2MQ11Q12Q16fVf0O2S3LfUO2Q14fUQ15Q3LfVf0O1O2O2O2O2pB0124O2f0Q14fTQ16fUQ1wO2S3MO2Q2PQ10Q10Q11Q2MQ11Q12Q16fWf0O2S3NfVO2Q14fVQ15Q3NfWf0O1O2O2O2O2pB0124Q1rQ10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q1DQ10O1f2Q3HO4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q1{O1O2S3OO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3OQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1xQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1uQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q1yQ12Q1rQ1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fWQ1wO2fWQ1rO1fVQ16fWQ1rO2f1f4fMO7pB2123O4i2@2H7pB012@f0O1Q12Q3MfTO2Q2HfUQ16fVQ1|O2S3PO2Q2JQ14fUQ3PO2Q12Q3PfUO2O2Q2JQ14fVQ16fWQ1|O2S3QO2Q12Q3QfVO2Q2LQ10Q10Q11Q2MQ11Q12Q16fYf0O2S3RfXO2Q14fXQ15Q3RfYf0O1O2O2O2O2pB0124O2f0Q14fWQ16fXQ1|O2S3SO2Q2PQ10Q10Q11Q2MQ11Q12Q16fZf0O2S3TfYO2Q14fYQ15Q3TfZf0O1O2O2O2O2pB0124Q1wQ10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q2^Q10Q1DQ10O1f4Q2yO4S3Uf2Q1DQ10O1O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q21O1O2S3VO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3VQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1}Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1zQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q1~Q12Q1wQ1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fZQ1|O2fZQ1wO1fYQ16fZQ1wO2f1f4fOO7pB2123O4i2A2H8pB012Af0O1Q12Q3SfWO2Q2HfXQ16fYQ22O2S3WO2Q2JQ14fXQ3WO2Q12Q3WfXO2O2Q2JQ14fYQ16fZQ22O2S3XO2Q12Q3XfYO2Q2LQ10Q10Q11Q2MQ11Q12Q16f\f0O2S3Yf[O2Q14f[Q15Q3Yf\f0O1O2O2O2O2pB0124O2f0Q14fZQ16f[Q22O2S3ZO2Q2PQ10Q10Q11Q2MQ11Q12Q16f]f0O2S3[f\O2Q14f\Q15Q3[f]f0O1O2O2O2O2pB0124Q1|Q10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q1DQ10O1f2Q3UO4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q26O1O2S3\O4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3\Q1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ23Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q20Q1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q24Q12Q1|Q1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16f]Q22O2f]Q1|O1f\Q16f]Q1|O2f1f4fQO7pB2123O4i2B2H9pB012Bf0O1Q12Q3ZfZO2Q2Hf[Q16f\Q27O2S3]O2Q2JQ14f[Q3]O2Q12Q3]f[O2O2Q2JQ14f\Q16f]Q27O2S3^O2Q12Q3^f\O2Q2LQ10Q10Q11Q2MQ11Q12Q16f_f0O2S3_f^O2Q14f^Q15Q3_f_f0O1O2O2O2O2pB0124O2f0Q14f]Q16f^Q27O2S3`O2Q2PQ10Q10Q11Q2MQ11Q12Q16f`f0O2S3af_O2Q14f_Q15Q3af`f0O1O2O2O2O2pB0124Q22Q10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q2^Q10Q3;f4Q1DQ10O1O4S3bf2Q1DQ10O1O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q2;O1O2S3cO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3cQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ28Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q25Q1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q29Q12Q22Q1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16f`Q27O2f`Q22O1f_Q16f`Q22O2f1f4fSO7pB2123O4i2C3H10pB012Cf0O1Q12Q3`f]O2Q2Hf^Q16f_Q2<O2S3dO2Q2JQ14f^Q3dO2Q12Q3df^O2O2Q2JQ14f_Q16f`Q2<O2S3eO2Q12Q3ef_O2Q2LQ10Q10Q11Q2MQ11Q12Q16fbf0O2S3ffaO2Q14faQ15Q3ffbf0O1O2O2O2O2pB0124O2f0Q14f`Q16faQ2<O2S3gO2Q2PQ10Q10Q11Q2MQ11Q12Q16fcf0O2S3hfbO2Q14fbQ15Q3hfcf0O1O2O2O2O2pB0124Q27Q10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q1DQ10O1f2Q3bO4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q2@O1O2S3iO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3iQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ2=Q1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2:Q1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q2>Q12Q27Q1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fcQ2<O2fcQ27O1fbQ16fcQ27O2f1f4fUO7pB2123O4i2D3H11pB012Df0O1Q12Q3gf`O2Q2HfaQ16fbQ2AO2S3jO2Q2JQ14faQ3jO2Q12Q3jfaO2O2Q2JQ14fbQ16fcQ2AO2S3kO2Q12Q3kfbO2Q2LQ10Q10Q11Q2MQ11Q12Q16fef0O2S3lfdO2Q14fdQ15Q3lfef0O1O2O2O2O2pB0124O2f0Q14fcQ16fdQ2AO2S3mO2Q2PQ10Q10Q11Q2MQ11Q12Q16fff0O2S3nfeO2Q14feQ15Q3nfff0O1O2O2O2O2pB0124Q2<Q10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q2^Q10Q1DQ10O1f4Q3;O4S3of2Q1DQ10O1O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q1RO1O2S3pO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3pQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ2BQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2?Q1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q2CQ12Q2<Q1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16ffQ2AO2ffQ2<O1feQ16ffQ2<O2f1f4fWO7pB2123O4i2E3H12pB012Ef0O1Q12Q3mfcO2Q2HfdQ16feQ1SO2S3qO2Q2JQ14fdQ3qO2Q12Q3qfdO2O2Q2JQ14feQ16ffQ1SO2S3rO2Q12Q3rfeO2Q2LQ10Q10Q11Q2MQ11Q12Q16fhf0O2S3sfgO2Q14fgQ15Q3sfhf0O1O2O2O2O2pB0124O2f0Q14ffQ16fgQ1SO2S3tO2Q2PQ10Q10Q11Q2MQ11Q12Q16fif0O2S3ufhO2Q14fhQ15Q3ufif0O1O2O2O2O2pB0124Q2AQ10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q1DQ10O1f2Q3oO4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1?Q1;O1O2S3vO4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3vQ1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ2EQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2DQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q2FQ12Q2AQ1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16fiQ1SO2fiQ2AO1fhQ16fiQ2AO2f1f4fYO7pB2123O4i2F3H13pB012Ff0O1Q12Q3tffO2Q2HfgQ16fhQ1<O2S3wO2Q2JQ14fgQ3wO2Q12Q3wfgO2O2Q2JQ14fhQ16fiQ1<O2S3xO2Q12Q3xfhO2Q2LQ10Q10Q11Q2MQ11Q12Q16fkf0O2S3yfjO2Q14fjQ15Q3yfkf0O1O2O2O2O2pB0124O2f0Q14fiQ16fjQ1<O2S3zO2Q2PQ10Q10Q11Q2MQ11Q12Q16flf0O2S3{fkO2Q14fkQ15Q3{flf0O1O2O2O2O2pB0124S3|Q1SQ10Q10Q10Q10Q2xQ1CQ1BO1Q2^Q10Q2^Q10Q2`f2Q1DQ10O1O4f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2dQ2eQ2cQ10Q1cO2S3}O4Q1PO7Q2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q3}Q1]Q2iO4Q1PO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1UQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q1TQ1OQ2GO4Q1PO7O7Q2oO7O8O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0128Q10Q10Q10Q10Q2pQ2{Q2}Q11Q11Q1[Q12Q1SQ1<O2O2Q2~O2pB1000pB1000pB1000pB1125pB1126pB1127pB1128f0Q16flQ1<O2S3~flQ1SO1fkQ16flQ1SO2f1f4f[O7pB2123O4i2G3H14pB012Gf0O1Q12Q3zfiO2Q2PQ10Q3|Q1<p-0Q10Q10Q10Q1AQ1BO1Q1CQ1BO1Q2^Q10Q2_Q10f2O2f1Q2aO4Q1EQ10O1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ2mQ2gQ1IO1Q2bQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ2kQ1GQ10O1Q1HQ1IQ1IQ1Jf5O6Q2nO7Q2gQ1IO1Q1FQ1GQ10O1Q1HQ1IQ1IQ1JQ1FQ1GQ10O1Q1HQ1IQ1IQ1JQ2lQ1KQ1GQ10O1Q1HQ1IQ1IQ1JQ1LQ10Q2GQ1OQ2GO4Q1PO7O7Q2oO7O8O8Q1VQ1YpB2120pB2121pB2122pB0125pB0126pB0127pB0129p-0Q10Q10Q10Q12f0f1O2Q11f4Q14f2Q2qO2O2Q11Q11Q2rQ12Q1<Q1<O2O2Q11Q12f2f3O2Q14f3Q2|O2O2O2pB1000pB1000pB1125pB1126pB1127pB1129f0Q12Q13fkO2flQ1<O1fkQ3~f1fjO6pB2123O4pB012Gf0O1n200100000021100011000i2H1opB212HpB012Ff0O1n200100000021100011000pB212HpB012Ef0O1n200100000021100011000pB212HpB012Df0O1n200100000021100011000pB212HpB012Cf0O1n200100000021100011000pB212HpB012Bf0O1n200100000021100011000pB212HpB012Af0O1n200100000021100011000pB212HpB012@f0O1n200100000021100011000pB212HpB012?f0O1n200100000021100011000pB212HpB012>f0O1n200100000021100011000pB212HpB012=f0O1n200100000021100011000pB212HpB012<f0O1n200100000021100011000pB212HpB012;f0O1n200100000021100011000pB212HpB012:f0O1n200100000021100011000pB212Hi2I3S14pB212Ii2J3S13pB212Ji2K3S12pB212Ki2L3S11pB212Li2M3S10pB212Mi2N2S9pB212Ni2O2S8pB212Oi2P2S7pB212Pi2Q2S6pB212Qi2R2S5pB212Ri2S2S4pB212Si2T2S3pB212Ti2U2S2pB212Ui2V2S1pB212Vi2W2O1pB212Wi2X2HspB012Xi2Y1spB012Yi2Z3cntpB012Zo").
Qed.

Theorem sw_window_exists : forall lens codes s,
  0 <= codes ->
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  0 <= s < sw_offs (sw_cnt lens codes) 15 + sw_cnt lens codes 15 ->
  exists l, 1 <= l <= 15 /\
            sw_offs (sw_cnt lens codes) l <= s
              < sw_offs (sw_cnt lens codes) l + sw_cnt lens codes l.
Proof. intros lens codes s _ _ Hs. now apply sw_window_exists_gen. Qed.

(** ** LEMMA 7 — the downward max scan

    [it_findmax] steps DOWN from [m] with fuel [n], so it only ever inspects
    [(m - n, m]].  See [sw_findmax_spec_as_stated_false]: without a
    fuel-sufficiency premise the zero-above half is FALSE. *)

Lemma findmax_step_zero : forall k m cnt,
  cnt m = 0 -> it_findmax (S k) m cnt = it_findmax k (m - 1) cnt.
Proof. intros k m cnt H. cbn [it_findmax]. rewrite H. reflexivity. Qed.

Lemma findmax_step_nz : forall k m cnt,
  cnt m <> 0 -> it_findmax (S k) m cnt = m.
Proof.
  intros k m cnt H. cbn [it_findmax]. apply Z.eqb_neq in H as ->. reflexivity.
Qed.

(** Zero-above, in the form that is true for EVERY [n], [m]: the conclusion is
    restricted to the window the scan actually visited. *)
Lemma findmax_zero_above : forall n m cnt l,
  m - Z.of_nat n < l -> it_findmax n m cnt < l -> l <= m -> cnt l = 0.
Proof.
  intros n. induction n as [|k IH]; intros m cnt l Hw Hlt Hle.
  - cbn [Z.of_nat] in Hw. lia.
  - destruct (Z.eq_dec (cnt m) 0) as [Hz|Hnz].
    + destruct (Z.eq_dec l m) as [->|Hne]; [exact Hz|].
      rewrite (findmax_step_zero k m cnt Hz) in Hlt.
      apply (IH (m - 1) cnt l);
        [ rewrite Nat2Z.inj_succ in Hw; lia | exact Hlt | lia ].
    + rewrite (findmax_step_nz k m cnt Hnz) in Hlt. lia.
Qed.

(** Nonzero-at-the-max, true for every [n], [m]. *)
Lemma findmax_range : forall n m cnt,
  it_findmax n m cnt = 0
  \/ (m - Z.of_nat n < it_findmax n m cnt <= m /\ cnt (it_findmax n m cnt) <> 0).
Proof.
  intros n. induction n as [|k IH]; intros m cnt.
  - left. reflexivity.
  - destruct (Z.eq_dec (cnt m) 0) as [Hz|Hnz].
    + rewrite (findmax_step_zero k m cnt Hz).
      destruct (IH (m - 1) cnt) as [H|[H1 H2]].
      * left. exact H.
      * right. split; [rewrite Nat2Z.inj_succ; lia | exact H2].
    + rewrite (findmax_step_nz k m cnt Hnz).
      right. split; [rewrite Nat2Z.inj_succ; lia | exact Hnz].
Qed.

(** SHAPE CHANGE (reported): the requested statement needs the extra premise
    [m <= Z.of_nat n] — "the fuel reaches index 1".  Both real call sites
    satisfy it: [it_pre] calls [it_findmax 15 MAXBITS], i.e. [15 <= 15]. *)
Theorem sw_findmax_spec : forall (n : nat) (m : Z) (cnt : zarr),
  0 <= m -> m <= Z.of_nat n ->
  (forall l, it_findmax n m cnt < l <= m -> cnt l = 0)
  /\ (it_findmax n m cnt = 0
      \/ (m - Z.of_nat n < it_findmax n m cnt <= m
          /\ cnt (it_findmax n m cnt) <> 0)).
Proof.
  intros n m cnt Hm Hfuel. split; [|apply findmax_range].
  intros l [Hlt Hle]. apply (findmax_zero_above n m cnt l); [|exact Hlt|exact Hle].
  destruct (findmax_range n m cnt) as [H|[H1 _]]; lia.
Qed.

(** The call site, with the premise discharged. *)
Corollary sw_findmax_15 : forall cnt : zarr,
  (forall l, it_findmax 15%nat MAXBITS cnt < l <= MAXBITS -> cnt l = 0)
  /\ (it_findmax 15%nat MAXBITS cnt = 0
      \/ (0 < it_findmax 15%nat MAXBITS cnt <= MAXBITS
          /\ cnt (it_findmax 15%nat MAXBITS cnt) <> 0)).
Proof.
  intros cnt.
  destruct (sw_findmax_spec 15%nat MAXBITS cnt
              ltac:(unfold MAXBITS; lia) ltac:(rewrite zon15; unfold MAXBITS; lia))
    as [HA HB].
  split; [exact HA|]. rewrite zon15 in HB. unfold MAXBITS in *. exact HB.
Qed.

(** ** LEMMA 8 — the upward min scan

    See the FUEL BOUNDARY comment at [Inftrees.v:91]: fuel 16 from [m = 1]
    can reach index 16.  The statement below is deliberately kept free of any
    [mx <= 15] side condition; what it DOES need is the fuel-sufficiency
    premise [mx <= m + Z.of_nat n] (at the call site, [mx <= 17] — weaker than
    the [mx <= 16] a fold bridge needs, so the trap is untouched).  See
    [sw_findmin_spec_as_stated_false]. *)

Lemma findmin_step_ge : forall k m mx cnt,
  mx <= m -> it_findmin (S k) m mx cnt = mx.
Proof.
  intros k m mx cnt H. cbn [it_findmin].
  destruct (Z.geb_spec m mx) as [_|Hlt]; [reflexivity|lia].
Qed.

Lemma findmin_step_lt_zero : forall k m mx cnt,
  m < mx -> cnt m = 0 -> it_findmin (S k) m mx cnt = it_findmin k (m + 1) mx cnt.
Proof.
  intros k m mx cnt Hlt Hz. cbn [it_findmin].
  destruct (Z.geb_spec m mx) as [Hge|_]; [lia|]. rewrite Hz. reflexivity.
Qed.

Lemma findmin_step_lt_nz : forall k m mx cnt,
  m < mx -> cnt m <> 0 -> it_findmin (S k) m mx cnt = m.
Proof.
  intros k m mx cnt Hlt Hnz. cbn [it_findmin].
  destruct (Z.geb_spec m mx) as [Hge|_]; [lia|].
  apply Z.eqb_neq in Hnz as ->. reflexivity.
Qed.

Lemma findmin_le : forall n m mx cnt, it_findmin n m mx cnt <= Z.max m mx.
Proof.
  intros n. induction n as [|k IH]; intros m mx cnt.
  - cbn [it_findmin]. lia.
  - destruct (Z.le_gt_cases mx m) as [Hge|Hmx].
    + rewrite (findmin_step_ge k m mx cnt Hge). lia.
    + destruct (Z.eq_dec (cnt m) 0) as [Hz|Hnz].
      * rewrite (findmin_step_lt_zero k m mx cnt ltac:(lia) Hz).
        specialize (IH (m + 1) mx cnt). lia.
      * rewrite (findmin_step_lt_nz k m mx cnt ltac:(lia) Hnz). lia.
Qed.

Lemma findmin_zero_below : forall n m mx cnt l,
  mx <= m + Z.of_nat n -> m <= l -> l < it_findmin n m mx cnt -> cnt l = 0.
Proof.
  intros n. induction n as [|k IH]; intros m mx cnt l Hf Hml Hlt.
  - cbn [it_findmin] in Hlt. cbn [Z.of_nat] in Hf. lia.
  - destruct (Z.le_gt_cases mx m) as [Hge|Hmx].
    + rewrite (findmin_step_ge k m mx cnt Hge) in Hlt. lia.
    + destruct (Z.eq_dec (cnt m) 0) as [Hz|Hnz].
      * rewrite (findmin_step_lt_zero k m mx cnt ltac:(lia) Hz) in Hlt.
        destruct (Z.eq_dec l m) as [->|Hne]; [exact Hz|].
        apply (IH (m + 1) mx cnt l);
          [ rewrite Nat2Z.inj_succ in Hf; lia | lia | exact Hlt ].
      * rewrite (findmin_step_lt_nz k m mx cnt ltac:(lia) Hnz) in Hlt. lia.
Qed.

(** SHAPE CHANGE (reported): extra premise [mx <= m + Z.of_nat n]. *)
Theorem sw_findmin_spec : forall (n : nat) (m mx : Z) (cnt : zarr),
  mx <= m + Z.of_nat n ->
  (forall l, m <= l < it_findmin n m mx cnt -> cnt l = 0)
  /\ it_findmin n m mx cnt <= Z.max m mx.
Proof.
  intros n m mx cnt Hf. split; [|apply findmin_le].
  intros l [H1 H2]. apply (findmin_zero_below n m mx cnt l); assumption.
Qed.

(** The call site ([it_pre] calls [it_findmin 16 1 mx]), with the premise
    discharged from the bound every caller has on [mx]. *)
Corollary sw_findmin_16 : forall (mx : Z) (cnt : zarr),
  mx <= 17 ->
  (forall l, 1 <= l < it_findmin 16%nat 1 mx cnt -> cnt l = 0)
  /\ it_findmin 16%nat 1 mx cnt <= Z.max 1 mx.
Proof.
  intros mx cnt H. apply sw_findmin_spec. rewrite zon16. lia.
Qed.

(** ** Why lemmas 7 and 8 needed a premise: the requested forms are FALSE

    Both counterexamples are the same phenomenon — a scan whose FUEL runs out
    before it has covered the interval the conclusion talks about.  Kept in
    the file (rather than only in prose) so the claim is machine-checked. *)

Lemma sw_findmax_spec_as_stated_false :
  ~ (forall (n : nat) (m : Z) (cnt : zarr),
       0 <= m ->
       (forall l, it_findmax n m cnt < l <= m -> cnt l = 0)
       /\ (it_findmax n m cnt = 0
           \/ (m - Z.of_nat n < it_findmax n m cnt <= m
               /\ cnt (it_findmax n m cnt) <> 0))).
Proof.
  intros H. assert (H1 : 0 <= 1) by lia.
  specialize (H 0%nat 1 (zset zzero 1 5) H1).
  destruct H as [H0 _]. specialize (H0 1). cbn [it_findmax] in H0.
  assert (Hc : zset zzero 1 5 1 = 0) by (apply H0; lia).
  rewrite zset_same in Hc. discriminate.
Qed.

Lemma sw_findmin_spec_as_stated_false :
  ~ (forall (n : nat) (m mx : Z) (cnt : zarr),
       (forall l, m <= l < it_findmin n m mx cnt -> cnt l = 0)
       /\ it_findmin n m mx cnt <= Z.max m mx).
Proof.
  intros H. specialize (H 0%nat 1 5 (zset zzero 3 7)).
  destruct H as [H0 _]. specialize (H0 3). cbn [it_findmin] in H0.
  assert (Hc : zset zzero 3 7 3 = 0) by (apply H0; lia).
  rewrite zset_same in Hc. discriminate.
Qed.

(** ** The assumptions of the eight results above *)

Print Assumptions sw_cnt_nonneg.
Print Assumptions sw_offs_1.
Print Assumptions sw_offs_step.
Print Assumptions sw_offs_mono.
Print Assumptions sw_places.
Print Assumptions sw_window_exists.
Print Assumptions sw_findmax_spec.
Print Assumptions sw_findmin_spec.
