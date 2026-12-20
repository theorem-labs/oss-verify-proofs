(* SPDX-License-Identifier: MIT *)
(** * ItGTblT0 — leg (3b): the spec's table output is t0-GENERIC on the written set.

    This is the leg that makes the [t0 = tnone] anchor
    (3a) legitimate: composed with it, the result is general in [t0], which is
    what the composite needs: it quantifies t0 spec-side with no
    residual pin.

    SPEC-INTERNAL BY CONSTRUCTION, and that is the point.  This file imports
    Base and Inftrees and NOTHING ELSE — no flat inflate-table model, no coercion, no [ttbl].
    So no import-discipline hazard from doubly-bound names
    EXISTS HERE: only one model is in scope, so
    [Import] is safe and unqualified names are unambiguous.

    WHY THIS LEG IS THE CHEAP ONE: it relates the SAME
    function to ITSELF, differing only in one argument.  Both runs step in
    lockstep by construction, there is no cross-model representation gap, and the
    written-set notion — which is the only genuinely new content — is needed only
    here, in its easy form.

    Spec side is Inftrees.v / Base.v, used as they are. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGTblT0 () := "I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_countC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5zzeroI47Corelib4Init9Datatypes4bool00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4tsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base7mkCodeTK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_kraftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees=it_incompleteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees9it_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findminK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx01C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_sortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5lbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5dbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4lextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4dextK47Corelib7Numbers7BinNums8positive01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5tnoneI47Corelib4Init5Logic4True00I47Corelib4Init5Logic5False00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ItGTblT0;AgreeOrInitI47Corelib4Init5Logic3and00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ItGTblT0<StSameButTblC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_tblC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ItGTblT0@agreeorinit_tsetC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit8ItGTblT0Eagreeorinit_refl_initK47Corelib4Init5Logic4True01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_huffC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_nextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_currC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_dropC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_lowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6s_usedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_minC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7s_countC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6it_pre".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Open Scope Z_scope.

(** ** 1.  The written-set relation, stated WITHOUT a written set

    The obvious formulation carries an explicit set of written indices and proves
    it grows correctly.  This one does not need it: at every index, either the two
    runs' tables AGREE (the index was written, and both runs wrote the same entry
    because the entry depends only on the non-table state) or each still holds its
    OWN initial value (the index was never written by either).

    That disjunction IS the written-set characterisation, and it is pointwise, so
    nothing has to track a set through the loop.  It also makes the [s_used] NAME
    TRAP a non-issue: the spec's own comment (Inftrees.v :227-238) warns that a
    claim over [[0, s_used)] is false at trip 0 because [s_used] is ALLOCATED and
    not WRITTEN capacity — this relation never mentions [s_used], so it cannot
    make that mistake. *)
Definition AgreeOrInit (t0 : ztbl) (a b : ztbl) : Prop :=
  forall i, a i = b i \/ (a i = t0 i /\ b i = tnone i).

Lemma agreeorinit_refl_init : forall t0, AgreeOrInit t0 t0 tnone.
Proof. intros t0 i. right. split; reflexivity. Qed.

(** A write that both runs perform, at the same index with the same entry, moves
    that index into the AGREE case and leaves every other index alone. *)
Lemma agreeorinit_tset : forall t0 a b j e,
  AgreeOrInit t0 a b ->
  AgreeOrInit t0 (tset a j e) (tset b j e).
Proof.
  intros t0 a b j e H i. unfold tset.
  destruct (Z.eqb i j); [left; reflexivity | exact (H i)].
Qed.

(** The same for the replication loop, through the spec's own pointwise
    characterisation rather than by induction on [it_fill]. *)
Lemma agreeorinit_fill : forall t0 a b n bi incr h,
  0 < incr ->
  AgreeOrInit t0 a b ->
  AgreeOrInit t0 (it_fill n a bi incr h) (it_fill n b bi incr h).
Proof.
  intros t0 a b n bi incr h Hi H i.
  rewrite (it_fill_get n a bi incr h i Hi), (it_fill_get n b bi incr h i Hi).
  destruct (andb (andb (Z.leb bi i) (Z.ltb i (bi + Z.of_nat n * incr)))
                 (Z.eqb (Z.modulo (i - bi) incr) 0));
    [left; reflexivity | exact (H i)].
Qed.

(** ** 2.  Everything except the table is equal, and stays equal

    [s_count] is compared POINTWISE (it is a function), which forces two
    congruence lemmas below: the two loops that READ a count array must give the
    same answer on pointwise-equal inputs. *)
Definition StSameButTbl (st st' : ItSt) : Prop :=
  s_huff st = s_huff st'
  /\ s_sym  st = s_sym  st'
  /\ s_len  st = s_len  st'
  /\ s_next st = s_next st'
  /\ s_curr st = s_curr st'
  /\ s_drop st = s_drop st'
  /\ s_low  st = s_low  st'
  /\ s_used st = s_used st'
  /\ s_min  st = s_min  st'
  /\ (forall i, s_count st i = s_count st' i).

(** The entry written by a trip depends only on the context and the non-table
    fields, so the two runs write the SAME entry — which is what collapses the
    fill and the pointer write into the [agreeorinit_*] lemmas above. *)
Lemma it_here_ext : forall c st st',
  StSameButTbl st st' ->
  it_here c st = it_here c st'.
Proof.
  intros c st st' (_ & Hsym & Hlen & _ & _ & Hdrop & _).
  unfold it_here. rewrite Hsym, Hlen, Hdrop. reflexivity.
Qed.

Lemma it_subsz_ext : forall n cnt cnt' drop mx curr left,
  (forall i, cnt i = cnt' i) ->
  it_subsz n cnt drop mx curr left = it_subsz n cnt' drop mx curr left.
Proof.
  induction n as [|k IH]; intros cnt cnt' drop mx curr left Hc; [reflexivity|].
  cbn [it_subsz]. rewrite (Hc (curr + drop)).
  destruct (Z.ltb (curr + drop) mx); [|reflexivity].
  destruct (Z.leb (left - cnt' (curr + drop)) 0); [reflexivity|].
  apply IH. exact Hc.
Qed.

Lemma zset_ext : forall (a a' : zarr) j v i,
  (forall k, a k = a' k) ->
  zset a j v i = zset a' j v i.
Proof.
  intros a a' j v i H. unfold zset.
  destruct (Z.eqb i j); [reflexivity | exact (H i)].
Qed.

(** ** 3.  ONE TRIP is t0-generic

    Both runs take the SAME branch, because every test reads only the fields
    [StSameButTbl] equates — nothing reads the table except the writes
    themselves.  So the outcome and every non-table field are identical, and the
    two tables move together through [agreeorinit_fill] / [agreeorinit_tset].

    The one wrinkle is [s_count]: a FUNCTION compared pointwise, not
    syntactically, so it cannot be substituted away.  It reaches exactly two
    places that matter — the exit test and the sub-table width — and both are
    Z-VALUED, which is why [zset_ext] and [it_subsz_ext] suffice and why no
    functional extensionality is needed anywhere in this file. *)
Theorem it_step_t0_generic : forall c t0 st st',
  StSameButTbl st st' ->
  AgreeOrInit t0 (s_tbl st) (s_tbl st') ->
  0 <= s_len st - s_drop st ->
  match it_step c st, it_step c st' with
  | ItCont st1, ItCont st1' =>
      StSameButTbl st1 st1' /\ AgreeOrInit t0 (s_tbl st1) (s_tbl st1')
  | ItBreak st1, ItBreak st1' =>
      StSameButTbl st1 st1' /\ AgreeOrInit t0 (s_tbl st1) (s_tbl st1')
  | ItOverflow ta, ItOverflow tb => AgreeOrInit t0 ta tb
  | _, _ => False
  end.
Proof.
  intros c t0 st st' HS HT Hd.
  assert (HSc := HS).
  (* expose the fields and substitute every SCALAR equality, so the two sides
     differ only in the count array (pointwise) and the table *)
  destruct st  as [h  sy  l  nx  cu  dr  lo  us  mn  cnt  tbl ].
  destruct st' as [h' sy' l' nx' cu' dr' lo' us' mn' cnt' tbl'].
  destruct HS as (Hh & Hs & Hl & Hn & Hc & Hdr & Hlo & Hu & Hm & Hcnt).
  cbn [s_huff s_sym s_len s_next s_curr s_drop s_low s_used s_min s_count s_tbl]
    in Hh, Hs, Hl, Hn, Hc, Hdr, Hlo, Hu, Hm, Hcnt, HT, Hd |- *.
  subst h' sy' l' nx' cu' dr' lo' us' mn'.
  assert (Hincr : 0 < Z.shiftl 1 (l - dr)).
  { rewrite Z.shiftl_mul_pow2 by lia.
    pose proof (Z.pow_pos_nonneg 2 (l - dr) ltac:(lia) Hd). lia. }
  assert (Hcnt1 : forall i, zset cnt l (cnt l - 1) i = zset cnt' l (cnt' l - 1) i).
  { intro i. rewrite <- (Hcnt l). exact (zset_ext cnt cnt' l (cnt l - 1) i Hcnt). }
  unfold it_step. cbv zeta.
  (* the projections reappear applied to the literal records after the unfold, so
     they must be reduced again before anything can match a field-level lemma *)
  cbn [s_huff s_sym s_len s_next s_curr s_drop s_low s_used s_min s_count s_tbl].
  (* the two Z-valued places the counts reach, turned into the [cnt] side *)
  rewrite <- (Hcnt1 l).
  rewrite <- (it_subsz_ext 16%nat (zset cnt l (cnt l - 1)) (zset cnt' l (cnt' l - 1))
                _ _ _ _ Hcnt1).
  destruct (andb (Z.eqb (zset cnt l (cnt l - 1) l) 0) (Z.eqb l (x_max c))).
  - split.
    + unfold StSameButTbl.
      cbn [s_huff s_sym s_len s_next s_curr s_drop s_low s_used s_min s_count].
      repeat apply conj; try reflexivity. exact Hcnt1.
    + cbn [s_tbl]. exact (agreeorinit_fill t0 tbl tbl' _ _ _ _ Hincr HT).
  - destruct (andb (Z.ltb (x_root c) _) (negb (Z.eqb (Z.land _ (x_mask c)) lo))).
    + destruct (it_enough (x_type c) _).
      * cbn. exact (agreeorinit_fill t0 tbl tbl' _ _ _ _ Hincr HT).
      * split.
        -- unfold StSameButTbl.
           cbn [s_huff s_sym s_len s_next s_curr s_drop s_low s_used s_min s_count].
           repeat apply conj; try reflexivity. exact Hcnt1.
        -- cbn [s_tbl].
           exact (agreeorinit_tset t0 _ _ _ _
                    (agreeorinit_fill t0 tbl tbl' _ _ _ _ Hincr HT)).
    + split.
      * unfold StSameButTbl.
        cbn [s_huff s_sym s_len s_next s_curr s_drop s_low s_used s_min s_count].
        repeat apply conj; try reflexivity. exact Hcnt1.
      * cbn [s_tbl]. exact (agreeorinit_fill t0 tbl tbl' _ _ _ _ Hincr HT).
Qed.

Print Assumptions it_step_t0_generic.

(** ** 4.  THE WHOLE LOOP is t0-generic

    Induction on the shared fuel.  Both runs are the SAME function, so they
    consume fuel in lockstep by construction and there is nothing to reconcile —
    the [it_loop] fuel argument applies here a
    fortiori.

    [P] is the caller's side-condition carrier, exactly as in the cross-model
    loop lemma: it must imply the fill's [0 <= s_len - s_drop] and survive a
    continue.  Only ONE copy is needed even though there are two runs, because
    [StSameButTbl] makes the two states agree on every field [P] could read. *)
Theorem it_loop_t0_generic :
  forall (P : ItSt -> Prop) n c t0 st st' r r',
  (forall u, P u -> 0 <= s_len u - s_drop u) ->
  (forall u u', P u -> it_step c u = ItCont u' -> P u') ->
  P st ->
  StSameButTbl st st' ->
  AgreeOrInit t0 (s_tbl st) (s_tbl st') ->
  it_loop n c st = Some r ->
  it_loop n c st' = Some r' ->
  match r, r' with
  | ItBreak a, ItBreak b => StSameButTbl a b /\ AgreeOrInit t0 (s_tbl a) (s_tbl b)
  | ItOverflow a, ItOverflow b => AgreeOrInit t0 a b
  | _, _ => False
  end.
Proof.
  intros P n. induction n as [|k IH]; intros c t0 st st' r r' Hside Hpres HP HS HT
    H1 H2.
  - cbn in H1. discriminate.
  - cbn in H1, H2.
    pose proof (it_step_t0_generic c t0 st st' HS HT (Hside st HP)) as HStep.
    destruct (it_step c st) as [st1|st1|ta] eqn:E1;
      destruct (it_step c st') as [st1'|st1'|tb] eqn:E2;
      cbn in HStep; try contradiction.
    + (* both continue *)
      destruct HStep as [HS1 HT1].
      exact (IH c t0 st1 st1' r r' Hside Hpres (Hpres st st1 HP E1) HS1 HT1 H1 H2).
    + (* both exit *)
      injection H1 as <-. injection H2 as <-. exact HStep.
    + (* both overflow *)
      injection H1 as <-. injection H2 as <-. exact HStep.
Qed.

(** ** 5.  Across the epilogue

    [it_finish]'s test, index and written entry all read only fields
    [StSameButTbl] equates, so the incomplete-code fixup is the same write on
    both runs. *)
Theorem it_finish_t0_generic : forall t0 st st',
  StSameButTbl st st' ->
  AgreeOrInit t0 (s_tbl st) (s_tbl st') ->
  AgreeOrInit t0 (it_finish st) (it_finish st').
Proof.
  intros t0 st st' HS HT.
  destruct HS as (Hh & _ & Hl & Hn & _ & Hdr & _).
  unfold it_finish. rewrite <- Hh, <- Hl, <- Hn, <- Hdr.
  destruct (Z.eqb (s_huff st) 0); [exact HT|].
  exact (agreeorinit_tset t0 _ _ _ _ HT).
Qed.

Print Assumptions it_loop_t0_generic.
Print Assumptions it_finish_t0_generic.

(** ** 6.  The PROLOGUE is t0-independent, and this is where the leg gets cheap

    [it_pre] has four decision points — [mx = 0], [it_kraft]'s option, the
    incompleteness test, and the ENOUGH test — and **[t0] appears in NONE of
    them.**  Checked, not assumed: in the whole of [it_pre] (Inftrees.v) [t0] occurs exactly twice, as the [PreEmpty] table and as
    [PreGo]'s [s_tbl], and every computed quantity ([cnt0], [mx], [mn], [r],
    [lft], [offs], [wk], [used0]) is derived from [lens]/[codes]/[root0] alone.

    THAT IS WHY (3b) DOES NOT NEED THE CROSS-MODEL PRE-PHASE that (3a) does. The
    scope correction for (3a) — that its §1 table never enumerated the
    prologue — does not touch this leg, because here the prologue only has to be
    shown t0-BLIND, which is a syntactic property of one function, not a
    correspondence between two. *)
Theorem it_pre_t0_generic : forall ty lens codes root0 t0,
  match it_pre ty lens codes root0 t0, it_pre ty lens codes root0 tnone with
  | PreErr, PreErr => True
  | PreOver, PreOver => True
  | PreEmpty a, PreEmpty b => AgreeOrInit t0 a b
  | PreGo c st, PreGo c' st' =>
      c = c' /\ StSameButTbl st st' /\ AgreeOrInit t0 (s_tbl st) (s_tbl st')
  | _, _ => False
  end.
Proof.
  ltac2:(KReplay.run1 (kr_t_ItGTblT0 ()) [] "p%1p%2p%3p'2g0000S10g000NS11Q10Q10g001fg003>S12g003[S13g005=S14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14g005\O1O1O1O1O1O1O1O1O1O1O1O1O1O1S15O1S16g006;S17g007ZS18g009:S19f2O1g009ZS1:f3g00:8S1;O4S1<O3Q1:O2S1=g00;QS1>Q1>g00<1S1?p-0Q1>Q1?f0g00=PS1@g00>oS1AQ1Af2Q1:g00@Gg00AbS1Bg00B@S1CQ1CQ1CQ1CQ1CQ1Cg00BeS1DO1O1O1O1O1O1S1EO1Q1BQ1DO1Q1:O3S1FO3Q1BQ1DO1Q1FO3O1g00CJS1GQ10Q1?g00ClS1HQ16Q1BQ1DO1Q1BQ1DO1Q18Q19f4O1Q1:f5Q1;O4S1IO4S1JQ1>Q1?g00ELS1Kf7f0Q13Q16Q17Q18Q19f5O1Q1:f6Q1;O4S1LO3S1MO3S1Ng00G1S1OQ1>Q1?g00HPS1Pf7g00J1S1QQ1BQ1DO1Q1>Q10g00JQS1RQ1>Q10Q1RQ1Mf4O2Q1Mf4n0100000020000S1Sg00JnS1TQ14Q16O1S1UQ1BQ1DO1Q1MQ1LO4S1VO2Q1VQ1Sn0100000020101S1WO2S1XO2S1Yg00LPS1Zg00MoS1[g00ONS1\f7f5f6Q1WQ1Mg00PmS1]Q1XQ1BQ1DO1O2g00QJS1^Q11Q11g00QgS1_Q19f5O1Q1:f6g00SFS1`Q15Q1BQ1DO1Q1Lg00TeQ1;Q1BQ1DO1Q1:O3S1aO4Q1;O5O3S1bQ1>Q11Q12f7g00V=S1cO2S1dg00W\S1eQ1>Q11Q12f7g00Y9S1fO2S1gg00ZYS1hQ1bn0100000020000n0100000020001Q1>Q11Q1dg00\6S1iQ1>Q11Q1gg00]RS1jQ1bn0100000020000n0100000020001Q1>Q10Q1dQ1Bg00^nS1kQ1CQ1EO1O1O1S1lQ1>Q10Q1gQ1:Q1BQ1CQ1CQ1kQ1CQ1DO1O1O1O1O1S1mn0100000020000n0100000020000O:S1ng00_SS1oQ1:Q1:Q1VQ1:Q1WQ1:Q1BQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1kQ1DO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1pQ1XQ1VQ1Lf3O;O2n0100000020001n0100000020001Q1Oi201xi213lftn10112000021112100n0100000020001Q1?p-0Q1>Q1?f0Q1@Q1AQ1Ag00a1S1qQ1:Q1FO3S1rQ1BQ1DO1Q1FO3O1S1sQ1GQ10Q1?Q1JQ1>Q1?Q1NQ1OQ1>Q1?Q1YQ1ZQ1[Q1nQ1oQ1:Q1:Q1VQ1:Q1WQ1:Q1pQ1XQ1VQ1LQ1qO;O2n0100000020001n0100000020001Q1On10112000021112100S1tn0100000020001S1ug00bJS1vg00bfS1wQ1wQ1wi221ti231ci242stn01120000400101220020123124Q1?p-0Q1>Q1?f1Q1sQ1GQ10Q1?Q1HQ16Q1BQ1DO1Q1BQ1DO1Q1LO4Q1>Q1?Q1Kf8f0Q13Q16Q17Q18Q19f6O1Q1:f7Q1;O4S1xO3S1yO3S1zQ1OQ1>Q1?Q1Pf8Q1QQ1BQ1DO1Q1>Q10Q1RQ1>Q10Q1RQ1yf5O2Q1yf5n0100000020000S1{Q1TQ1UQ1BQ1DO1Q1yQ1xO4S1|O2Q1|Q1{n0100000020101S1}O2S1~O2S20Q1ZQ1[Q1\f8f6f7Q1}Q1yQ1]Q1~Q1BQ1DO1O2Q1^Q11Q11Q1_Q19f6O1Q1:f7Q1`Q15Q1BQ1DO1Q1xQ1aO4Q1;O5O3S21Q1>Q11Q12f8Q1cO2S22Q1eQ1>Q11Q12f8Q1fO2S23Q1hQ21n0100000020000n0100000020001Q1>Q11Q22Q1iQ1>Q11Q23Q1jQ21n0100000020000n0100000020001Q1>Q10Q22Q1lQ1>Q10Q23Q1:Q1mn0100000020000n0100000020000O:S24Q1oQ1:Q1:Q1|Q1:Q1}Q1:Q1pQ1~Q1|Q1xQ1qO;O2n0100000020001n0100000020001S25Q1On10112000021112100n0100000020001Q1wg00cCS26f4f1f0O3Q1wQ1wi251bn01120000400101250020123124Q1?p-0Q1uQ1wQ1wQ1vQ1wn01120000400101220020123124Q1?p-0Q1>Q1?f2Q1sQ1GQ10Q1?Q1HQ16Q1BQ1DO1Q1BQ1DO1Q1xO4Q1>Q1?Q1Kf9f0Q13Q16Q17Q18Q19f7O1Q1:f8Q1;O4S27O3S28O3Q1OQ1>Q1?Q1Pf9Q1QQ1BQ1DO1Q1>Q10Q1RQ1>Q10Q1RQ28f6O2Q28f6n0100000020000S29Q1TQ1UQ1BQ1DO1Q28Q27O4S2:O2Q2:Q29n0100000020101S2;O2S2<O2S2=Q1ZQ1[Q1\f9f7f8Q2;Q28Q1]Q2<Q1BQ1DO1O2Q1^Q11Q11Q1_Q19f7O1Q1:f8Q1`Q15Q1BQ1DO1Q27Q1aO4Q1;O5O3S2>Q1>Q11Q12f9Q1cO2S2?Q1eQ1>Q11Q12f9Q1fO2S2@Q1hQ2>n0100000020000n0100000020001Q1>Q11Q2?Q1iQ1>Q11Q2@Q1jQ2>n0100000020000n0100000020001Q1>Q10Q2?Q1lQ1>Q10Q2@Q1:Q1mn0100000020000n0100000020000O:Q1oQ1:Q1:Q2:Q1:Q2;Q1:Q1pQ2<Q2:Q27Q1qO;O2n0100000020001n0100000020001S2AQ1On10112000021112100n0100000020001Q1wQ1wQ1wg00dXS2Bg00e3S2Cg00eMS2Df3f1O3S2EQ2Bg00flS2Ff2f0O2S2GQ26f6g00hBS2Hf2O1Q2Hf0O1O3O2O2i262c'i273st'n01120000400101220020126127i281an01120000401111280121123124f0g00i_S2If1Q1Af1Q1:Q1FO3Q1rQ1BQ1DO1Q1FQ2If1f1Q1qQ1:Q1Fg00k9S2Jf1O1O6O6Q1HQ16Q1BQ1DO1Q1BQ1DO1Q18Q19f3O1Q1:f4Q1;O4S2KO4S2LQ1GQ10O1Q1GQ10Q1?p-0Q1GQ10Q1?f0Q1>Q1?Q1zQ1OQ1>Q1?Q20Q1ZQ1[Q24Q1oQ1:Q1:Q1|Q1:Q1}Q1:Q1pQ1~Q1|Q1xf4O;O2n0100000020001n0100000020001Q1On10112000021112100Q1?p-0Q1GQ10Q1?f0Q25Q1On10112000021112100S2MQ1vQ1wQ1wQ1wn01120000400101220020123124Q1?p-0Q1GQ10Q1?f1Q2AQ1On10112000021112100Q1wQ26f5f1f0O3Q1wQ1wn01120000400101250020123124Q1?p-0Q2MQ1wQ1wQ1vQ1wn01120000400101220020123124Q1?p-0Q1GQ10Q1?f2Q1>Q1?Q1Kf:f0Q13Q16Q17Q18Q19f8O1Q1:f9Q1;O4S2NO3S2OO3Q1OQ1>Q1?Q1Pf:Q1QQ1BQ1DO1Q1>Q10Q1RQ1>Q10Q1RQ2Of7O2Q2Of7n0100000020000S2PQ1TQ1UQ1BQ1DO1Q2OQ2NO4S2QO2Q2QQ2Pn0100000020101S2RO2S2SO2S2TQ1ZQ1[Q1\f:f8f9Q2RQ2OQ1]Q2SQ1BQ1DO1O2Q1^Q11Q11Q1_Q19f8O1Q1:f9Q1`Q15Q1BQ1DO1Q2NQ1aO4Q1;O5O3S2UQ1>Q11Q12f:Q1cO2S2VQ1eQ1>Q11Q12f:Q1fO2S2WQ1hQ2Un0100000020000n0100000020001Q1>Q11Q2VQ1iQ1>Q11Q2WQ1jQ2Un0100000020000n0100000020001Q1>Q10Q2VQ1lQ1>Q10Q2WQ1:Q1mn0100000020000n0100000020000O:S2XQ1oQ1:Q1:Q2QQ1:Q2RQ1:Q1pQ2SQ2QQ2NQ1qO;S2YO2n0100000020001S2Zn0100000020001Q1On10112000021112100Q1wQ1wQ1wQ2BQ2EQ2BQ2GQ26f7Q2Hf2O1Q2Hf0O1O3O2O2n01120000400101220020126127n01120000401111280121123124f0Q10Q1zQ1>Q1>Q1?p-0Q1>Q1?f0Q1OQ1>Q1?Q2TQ1ZQ1[Q2XQ1oQ1:Q1:Q2QQ1:Q2RQ1:Q1pQ2SQ2QQ2Nf6O;S2[O2n0100000020001n0100000020001Q1?p-0Q1>Q1?f0Q1OQ2Zn0100000020001S2\Q1vQ1wQ1wQ1wn01120000400101220020123124Q1?p-0Q1>Q1?f1Q1OQ1>Q1?Q1Pf;Q1QQ1BQ1DO1Q1>Q10Q1RQ1>Q10Q1RQ13Q16Q17Q18Q19f9O1Q1:f:Q1;O4S2]O3S2^f8O2Q2^f8n0100000020000S2_Q1TQ1UQ1BQ1DO1Q2^Q2]O4S2`O2Q2`Q2_n0100000020101S2aO2S2bO2Q1ZQ1[Q1\f;f9f:Q2aQ2^Q1]Q2bQ1BQ1DO1O2Q1^Q11Q11Q1_Q19f9O1Q1:f:Q1`Q15Q1BQ1DO1Q2]Q1aO4Q1;O5O3S2cQ1>Q11Q12f;Q1cO2S2dQ1eQ1>Q11Q12f;Q1fO2S2eQ1hQ2cn0100000020000n0100000020001Q1>Q11Q2dQ1iQ1>Q11Q2eQ1jQ2cn0100000020000n0100000020001Q1>Q10Q2dQ1lQ1>Q10Q2eQ1:Q1mn0100000020000n0100000020000O:S2fQ1oQ1:Q1:Q2`Q1:Q2aQ1:Q1pQ2bQ2`Q2]Q1qO;S2gO2S2hn0100000020001n0100000020001Q1wQ26f8f1f0O3Q1wQ1wn01120000400101250020123124Q1?p-0Q2\Q1wQ1wQ1vQ1wn01120000400101220020123124Q1?p-0Q1>Q1?f2Q1OQ1>Q1?Q1Pf<Q1QQ1BQ1DO1Q1>Q10Q1RQ1>Q10Q1RQ13Q16Q17Q18Q19f:O1Q1:f;Q1;O4S2iO3S2jf9O2Q2jf9n0100000020000S2kQ1TQ1UQ1BQ1DO1Q2jQ2iO4S2lO2Q2lQ2kn0100000020101S2mO2S2nO2Q1ZQ1[Q1\f<f:f;Q2mQ2jQ1]Q2nQ1BQ1DO1O2Q1^Q11Q11Q1_Q19f:O1Q1:f;Q1`Q15Q1BQ1DO1Q2iQ1aO4Q1;O5O3S2oQ1>Q11Q12f<Q1cO2S2pQ1eQ1>Q11Q12f<Q1fO2S2qQ1hQ2on0100000020000n0100000020001Q1>Q11Q2pQ1iQ1>Q11Q2qQ1jQ2on0100000020000n0100000020001Q1>Q10Q2pQ1lQ1>Q10Q2qQ1:Q1mn0100000020000n0100000020000O:Q1oQ1:Q1:Q2lQ1:Q2mQ1:Q1pQ2nQ2lQ2iQ1qO;O2S2rn0100000020001n0100000020001Q1wQ1wQ1wQ2BQ2EQ2BQ2GQ26f:Q2Hf2O1Q2Hf0O1O3O2O2n01120000400101220020126127n01120000401111280121123124f0g00lXS2sQ2=Q1>Q1>Q1?p-0Q1>Q1?f0Q1ZQ1[Q2fQ1oQ1:Q1:Q2`Q1:Q2aQ1:Q1pQ2bQ2`Q2]f7O;S2tO2n0100000020001Q1?p-0Q1>Q1?f0Q1ZQ2hn0100000020001S2uQ1vQ1wQ1wQ1wn01120000400101220020123124Q1?p-0Q1>Q1?f1Q1ZQ2rn0100000020001Q1wQ26f9f1f0O3Q1wQ1wn01120000400101250020123124Q1?p-0Q2uQ1wQ1wQ1vQ1wn01120000400101220020123124Q1?p-0Q1>Q1?f2Q1ZQ1[Q1\f=f;f<Q1>Q10Q1RQ1>Q10Q1RQ13Q16Q17Q18Q19f;O1Q1:f<Q1;O4S2vO3S2wf:O2Q2wf:n0100000020000S2xQ1TQ1UQ1BQ1DO1Q2wQ2vO4S2yO2Q2yQ2xn0100000020101S2zQ2wQ1]Q1QQ1BQ1DO1Q2zO2S2{Q1BQ1DO1O2Q1^Q11Q11Q1_Q19f;O1Q1:f<Q1`Q15Q1BQ1DO1Q2vQ1aO4Q1;O5O3S2|Q1>Q11Q12f=Q1cO2S2}Q1eQ1>Q11Q12f=Q1fO2S2~Q1hQ2|n0100000020000n0100000020001Q1>Q11Q2}Q1iQ1>Q11Q2~Q1jQ2|n0100000020000n0100000020001Q1>Q10Q2}Q1lQ1>Q10Q2~Q1:Q1mn0100000020000n0100000020000O:Q1oQ1:Q1:Q2yQ1:Q2zQ1:Q1pQ2{Q2yQ2vQ1qO;O2n0100000020001Q1wQ1wQ1wQ2BQ2EQ2BQ2GQ26f;Q2Hf2O1Q2Hf0O1O3O2O2n01120000400101220020126127n01120000401111280121123124f0Q2sg00m4S30Q2CQ2DQ2XQ2XO3Q2BQ2FQ2[Q2YO2S31Q26f6Q2HQ2[O1Q2HQ2YO1O3S32O2g00mOS33Q2DQ2XO2Q30Q31Q32Q30Q2CQ10Q1:Q1:O3S34Q2BQ34Q2BQ2CQ10Q2QQ2QO3S35Q2BQ34Q2BQ2CQ10Q2RQ2RO3S36Q2BQ34Q2BQ2CQ10Q1pQ1pO3S37Q2BQ2CQ10Q2SQ2SO3S38Q2BQ35Q10Q2CQ10Q18Q19f9O1Q1:f:Q1;f0O5S39Q39O3i291ipB1129S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2Q33Q10Q1:O2S3BQ30Q34Q3AQ3BQ30Q35Q3@Q33Q10Q2QO2S3CQ30Q34Q3?Q3BQ30Q36Q3>Q33Q10Q2RO2Q30Q34Q3=Q3BQ30Q37Q3<Q33Q10Q1pO2Q30Q38Q3;Q33Q10Q2SO2Q30Q35Q3:Q3CQ10Q33Q10Q39O2pB0129O4O4O4O4O4O4O4O4O4Q2BQ2CQ10g00miS3DQ2[O1Q3DQ2YO1O3Q2BQ2CQ10g00oGS3EQ2[O1Q3EQ2YO1O3Q2BQ2CQ10g010dS3FQ2[O1Q3FQ2YO1O3Q2BQ2CQ10g012AS3GQ2[O1Q3GQ2YO1O3Q2BQ2CQ10g013_S3HQ2[O1Q3HQ2YO1O3Q2BQ2CQ10g015=S3IQ2[O1Q3IQ2YO1O3Q2BQ2CQ10g016[S3JQ2[O1Q3JQ2YO1O3Q2BQ2CQ10g0188S3KQ2[O1Q3KQ2YO1O3Q2BQ2CQ10g019VS3LQ2[O1Q3LQ2YO1O3Q10Q2CQ10g01;3S3MQ2tf0O2Q3MQ2gf0O2O3pB1129O2O2O2O2O2O2O2O2O2eQ31eQ2Jf6O1Q32eO4O4n0112501020001pB2125n0112501020001pB2125pB0121f0O1Q2si2:1oi2;1zn10112:01021112;00pB212:n0112501020101pB2125Q1?p-0Q1>Q1?Q1=Q1@Q1AQ1Af0Q1:Q1FO3Q1BQ1DO1Q1FO3O1Q1GQ10Q1?Q1HQ16Q1BQ1DO1Q1BQ1DO1Q1<O4S3NQ1>Q1?Q1Kf5f0Q13Q16Q17Q2KO3S3OO3S3PQ1OQ1>Q1?Q1Pf5Q1QQ1BQ1DO1Q1>Q10Q1RQ1>Q10Q1RQ3Of2O2Q3Of2n0100000020000S3QQ1TQ1UQ1BQ1DO1Q3OQ2KO4S3RO2Q3RQ3Qn0100000020101S3SO2S3TO2S3UQ1ZQ1[Q1\f5f3f4Q3SQ3OQ1]Q3TQ1BQ1DO1O2Q1^Q11Q11Q1_Q19f3O1Q1:f4Q1`Q15Q1BQ1DO1Q2KQ1aO4Q1;O5O3S3VQ1>Q11Q12f5Q1cO2S3WQ1eQ1>Q11Q12f5Q1fO2S3XQ1hQ3Vn0100000020000n0100000020001Q1>Q11Q3WQ1iQ1>Q11Q3XQ1jQ3Vn0100000020000n0100000020001Q1>Q10Q3WQ1lQ1>Q10Q3XQ1:Q1mn0100000020000n0100000020000O:S3YQ1oQ1:Q1:Q3RQ1:Q3SQ1:Q1pQ3TQ3RQ2Kf1O;O2n0100000020001n0100000020001Q1On10112000021112100n0100000020001Q1?p-0Q1>Q1?Q1=Q1sQ1GQ10Q1?Q3NQ1>Q1?Q3PQ1OQ1>Q1?Q3UQ1ZQ1[Q3YQ1oQ1:Q1:Q3RQ1:Q3SQ1:Q1pQ3TQ3RQ2KQ1qO;O2n0100000020001n0100000020001Q1On10112000021112100n0100000020001S3ZQ1vQ1wQ1wQ1wn01120000400101220020123124Q1?p-0Q1>Q1?Q12Q3OQ1:O2Q1sQ1GQ10Q1?Q2LQ1>Q1?Q1Kf6f0Q13Q16Q17Q1IO3S3[O3Q1OQ1>Q1?Q1Pf6Q1QQ1BQ1DO1Q1>Q10Q1RQ1>Q10Q1RQ3[f3O2Q3[f3n0100000020000S3\Q1TQ1UQ1BQ1DO1Q3[Q1IO4S3]O2Q3]Q3\n0100000020101S3^O2S3_O2Q1ZQ1[Q1\f6f4f5Q3^Q3[Q1]Q3_Q1BQ1DO1O2Q1^Q11Q11Q1_Q19f4O1Q1:f5Q1`Q15Q1BQ1DO1Q1IQ1aO4Q1;O5O3S3`Q1>Q11Q12f6Q1cO2S3aQ1eQ1>Q11Q12f6Q1fO2S3bQ1hQ3`n0100000020000n0100000020001Q1>Q11Q3aQ1iQ1>Q11Q3bQ1jQ3`n0100000020000n0100000020001Q1>Q10Q3aQ1lQ1>Q10Q3bQ1:Q1mn0100000020000n0100000020000O:Q1oQ1:Q1:Q3]Q1:Q3^Q1:Q1pQ3_Q3]Q1IQ1qO;O2n0100000020001n0100000020001Q1On10112000021112100n0100000020001Q1wQ26f2f1f0O3S3cQ1wQ1wn01120000400101250020123124Q1?p-0Q3ZQ1wQ1wQ1vQ1wn01120000400101220020123124Q1?p-0Q1>Q1?Q12Q3[Q1:O2Q1sQ1tn0100000020001Q1wQ1wQ1wQ2BQ2EQ2BQ2GQ26f4Q2Hf2O1Q2Hf0O1O3O2O2S3dn01120000400101220020126127n01120000401111280121123124eQ1?p-0g01<RS3ef4f3f2f1f0O5Q1?p-0Q3ef4f3f2f1Q1qO5S3fQ1vQ1wQ1wQ1wn01120000400101220020123124Q1?p-0Q3ef5f4f3f2Q1qO5Q1wQ3cQ1wQ1wn01120000400101250020123124Q1?p-0Q3fQ1wQ1wQ1vQ1wn01120000400101220020123124Q1?p-0Q3ef6f5f4f3Q1qO5Q1wQ1wQ1wQ3dn01120000400101220020126127n01120000400101280020123124ei2<2t0pB012<i2=5root0pB012=i2>5codespB012>i2?4lenspB012?i2@2typB012@o").
Qed.

(** ** 7.  (3b) COMPLETE: it_model's output is t0-generic

    The composite this leg exists for.  All three scalar outputs are EQUAL — the
    return code, [*bits] and the [*table] advance do not depend on [t0] at all —
    and the tables are related by [AgreeOrInit], i.e. they agree wherever either
    run wrote and each otherwise holds its own initial entry.

    The error returns are the degenerate case and they come out right for the
    right reason: both leave the caller's table untouched, so nothing was written
    and [AgreeOrInit] holds by its second disjunct everywhere.

    [P] carries the fill's side condition, and the caller supplies it about the
    ACTUAL prologue state rather than about a state this file has to produce. *)
Theorem it_model_t0_generic :
  forall (P : ItSt -> Prop) ty lens codes root0 t0 o o',
  (forall u, P u -> 0 <= s_len u - s_drop u) ->
  (forall c u u', P u -> it_step c u = ItCont u' -> P u') ->
  (forall c st, it_pre ty lens codes root0 t0 = PreGo c st -> P st) ->
  it_model ty lens codes root0 t0 = Some o ->
  it_model ty lens codes root0 tnone = Some o' ->
  o_ret o = o_ret o' /\ o_bits o = o_bits o' /\ o_used o = o_used o'
  /\ AgreeOrInit t0 (o_tbl o) (o_tbl o').
Proof.
  intros P ty lens codes root0 t0 o o' Hside Hpres HP H1 H2.
  pose proof (it_pre_t0_generic ty lens codes root0 t0) as HPre.
  unfold it_model in H1, H2.
  (* ItPre is PreErr | PreEmpty t | PreOver | PreGo c st -- four constructors with
     arities 0,1,0,2, so the pattern has an EMPTY third slot *)
  destruct (it_pre ty lens codes root0 t0) as [ | a | | c st ] eqn:E1;
    destruct (it_pre ty lens codes root0 tnone) as [ | b | | c' st' ] eqn:E2;
    cbn in HPre; try contradiction.
  - (* PreErr / PreErr *)
    injection H1 as <-. injection H2 as <-. cbn.
    repeat split; try reflexivity. exact (agreeorinit_refl_init t0).
  - (* PreEmpty / PreEmpty *)
    injection H1 as <-. injection H2 as <-. cbn.
    repeat split; try reflexivity. exact HPre.
  - (* PreOver / PreOver *)
    injection H1 as <-. injection H2 as <-. cbn.
    repeat split; try reflexivity. exact (agreeorinit_refl_init t0).
  - (* PreGo / PreGo -- the loop *)
    destruct HPre as (Ec & HS & HT). subst c'.
    destruct (it_loop (S (Z.to_nat codes)) c st) as [r|] eqn:L1; [|discriminate].
    destruct (it_loop (S (Z.to_nat codes)) c st') as [r'|] eqn:L2; [|discriminate].
    pose proof (it_loop_t0_generic P (S (Z.to_nat codes)) c t0 st st' r r'
                  Hside (fun u u' => Hpres c u u') (HP c st eq_refl) HS HT L1 L2)
      as HL.
    destruct r as [u|u|t]; destruct r' as [u'|u'|t'];
      cbn in HL, H1, H2; try contradiction; try discriminate.
    + (* both ItBreak *)
      destruct HL as [HS1 HT1].
      injection H1 as <-. injection H2 as <-. cbn.
      (* extract without destroying: HS1 is still needed by it_finish_t0_generic *)
      assert (Hused : s_used u = s_used u')
        by (destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & H & _); exact H).
      (* count-INDEPENDENT closer: goal counts are fragile, so dispatch per goal
         instead of positionally *)
      repeat split; try reflexivity; try exact Hused;
        try exact (it_finish_t0_generic t0 u u' HS1 HT1).
    + (* both ItOverflow *)
      injection H1 as <-. injection H2 as <-. cbn.
      repeat split; try reflexivity. exact HL.
Qed.

Print Assumptions it_pre_t0_generic.
Print Assumptions it_model_t0_generic.

Print Assumptions agreeorinit_refl_init.
Print Assumptions agreeorinit_tset.
Print Assumptions agreeorinit_fill.
Print Assumptions it_here_ext.
Print Assumptions it_subsz_ext.
Print Assumptions zset_ext.
