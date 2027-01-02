(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/PlacementSearch.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PlacementSearch () := "I47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64K47Corelib4Init5Logic3and01I47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common?PlacementSearch<higher_fit_bK47Corelib4Init9Datatypes4bool02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common?PlacementSearch=no_higher_fitC56Stdlib6ZArith6BinInt1Z3addC4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4bool01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common?PlacementSearchEhigher_fit_b_completeC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega7EnvRing3Pol03K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Common?PlacementSearchBhigher_fit_b_soundI47Corelib4Init5Logic2ex00".
Open Scope bv_scope.

(** No free region of [nZ] bytes lies wholly above [aZ + nZ] and at or
    below [baseZ].  Quantified over [Z] with the range conditions
    keeping [g] inside [word]; the page-alignment premise matches the
    kernel, which only ever considers page-aligned placements. *)
Definition no_higher_fit (maps : list (word * word)) (aZ nZ baseZ : Z)
    : Prop :=
  forall g : Z,
    (g mod page_size = 0)%Z ->
    (aZ + nZ <= g)%Z ->
    (g + nZ <= baseZ)%Z ->
    region_free maps (Z_to_bv 64 g) (Z_to_bv 64 nZ) = false.

(** The candidate list: one entry per ledger interval, plus the
    interval's own floor. *)
Definition fit_candidates (maps : list (word * word)) (aZ nZ : Z)
    : list Z :=
  (aZ + nZ)%Z
    :: map (fun p => page_round_up_Z (bv_unsigned (fst p)
                                      + bv_unsigned (snd p))%Z)
           maps.

Definition higher_fit_b (maps : list (word * word)) (aZ nZ baseZ : Z)
    : bool :=
  existsb (fun g => (g mod page_size =? 0)%Z
                    && (aZ + nZ <=? g)%Z && (g + nZ <=? baseZ)%Z
                    && region_free maps (Z_to_bv 64 g) (Z_to_bv 64 nZ))
          (fit_candidates maps aZ nZ).

Lemma page_round_up_Z_aligned : forall z,
  (page_round_up_Z z mod page_size = 0)%Z.
Proof. intro z. unfold page_round_up_Z. apply Z_mod_mult. Qed.

Lemma page_round_up_Z_ge : forall z, (z <= page_round_up_Z z)%Z.
Proof.
  intro z. unfold page_round_up_Z, page_size.
  pose proof (Z.div_mod (z + 4096 - 1) 4096 ltac:(lia)) as H.
  pose proof (Z.mod_pos_bound (z + 4096 - 1) 4096 ltac:(lia)).
  lia.
Qed.

(** The round-up is the LEAST page multiple at or above its argument. *)
Lemma page_round_up_Z_le : forall z b,
  (z <= b)%Z -> (b mod page_size = 0)%Z -> (page_round_up_Z z <= b)%Z.
Proof.
  intros z b Hzb Hb. unfold page_round_up_Z, page_size in *.
  pose proof (Z.div_mod b 4096 ltac:(lia)) as Hbm.
  assert (Hq : ((z + 4096 - 1) / 4096 < b / 4096 + 1)%Z)
    by (apply Z.div_lt_upper_bound; lia).
  apply Z.le_trans with (m := (b / 4096 * 4096)%Z); [|lia].
  apply Z.mul_le_mono_nonneg_r; lia.
Qed.

Lemma fold_max_ge_seed : forall l s, (s <= fold_left Z.max l s)%Z.
Proof.
  induction l as [|x l IH]; intro s; cbn; [lia|].
  pose proof (IH (Z.max s x)). lia.
Qed.

Lemma fold_max_ge_in : forall l s x,
  In x l -> (x <= fold_left Z.max l s)%Z.
Proof.
  induction l as [|y l IH]; intros s x Hin; [contradiction|].
  destruct Hin as [->|Hin]; cbn.
  - pose proof (fold_max_ge_seed l (Z.max s x)). lia.
  - apply IH; assumption.
Qed.

Lemma fold_max_le : forall l s b,
  (s <= b)%Z -> (forall x, In x l -> (x <= b)%Z) ->
  (fold_left Z.max l s <= b)%Z.
Proof.
  induction l as [|y l IH]; intros s b Hs Hl; cbn; [exact Hs|].
  apply IH.
  - pose proof (Hl y ltac:(now left)). lia.
  - intros x Hx. apply Hl. now right.
Qed.

Lemma fold_max_in_or_seed : forall l s,
  fold_left Z.max l s = s \/ In (fold_left Z.max l s) l.
Proof.
  induction l as [|y l IH]; intro s; cbn; [now left|].
  destruct (IH (Z.max s y)) as [Heq|Hin].
  - rewrite Heq. destruct (Z.max_spec s y) as [[_ ->]|[_ ->]];
      [right; now left | now left].
  - right. now right.
Qed.

(** COMPLETENESS of the candidate scan: any page-aligned fitting free
    gap yields a candidate that is free and fitting.  This is the
    sliding argument: take the largest candidate at or below the given
    gap's base; every ledger entry ending at or below the given base has
    its page-rounded end among the candidates (so cannot reach past the
    chosen one), and every entry ending above it starts at or above the
    given gap's end (else it would have overlapped the given free gap).
    So the chosen candidate's window is free, and it inherits both
    bounds. *)

(** THE FLOOR HYPOTHESIS IS [0 <= aZ + nZ], NOT [0 <= aZ], and the
    difference is load-bearing rather than cosmetic — leave it weak.

    [aZ] enters this lemma only through [aZ + nZ]: it is the floor of the
    search expressed as a grant's END, and the proof below never needs
    the floor's own sign.  Strengthening it back to [0 <= aZ] costs a
    caller that reduces to this lemma at [aZ := loZ - nZ] the side
    condition [nZ <= loZ], which at a floor of [page_size] silently
    forces [nZ = 4096] — turning a general completeness claim into one
    about single-page requests while still typechecking.  That is how
    [place_complete] below was first written, and it is the reason this
    hypothesis is stated in the form the proof actually uses. *)
Lemma higher_fit_b_complete : forall maps aZ nZ baseZ g,
  (0 <= aZ + nZ)%Z -> (0 < nZ)%Z ->
  (aZ mod page_size = 0)%Z -> (nZ mod page_size = 0)%Z ->
  (baseZ < two_pow_64)%Z ->
  (g mod page_size = 0)%Z ->
  (aZ + nZ <= g)%Z ->
  (g + nZ <= baseZ)%Z ->
  region_free maps (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true ->
  higher_fit_b maps aZ nZ baseZ = true.
Proof.
  (* The three [<=] steps over [g'] below are spelled as explicit
     transitivity terms rather than [lia].  The context carries four
     [_ mod page_size = 0] hypotheses; [page_size] is an opaque constant
     to micromega, so its div/mod preprocessing turns each one into a
     product [page_size * q] and the certificate search goes nonlinear.
     Blind [lia] took 231 s, 100 s and 90 s on those three goals — 97% of
     this file's compile time — where each is one application of
     [Z.le_trans].  Do not put [lia] back without clearing HaAl, HnAl,
     HgAl and Hg'Al first. *)
  intros maps aZ nZ baseZ g HaPos HnPos HaAl HnAl Hbase HgAl Hglo Hghi
    Hgfree.
  assert (Hmod : two_pow_64 = bv_modulus 64) by reflexivity.
  assert (HgW : bv_unsigned (Z_to_bv 64 g) = g)
    by (rewrite Z_to_bv_unsigned; apply bv_wrap_small; lia).
  assert (HnW : bv_unsigned (Z_to_bv 64 nZ) = nZ)
    by (rewrite Z_to_bv_unsigned; apply bv_wrap_small; lia).
  set (cs := List.filter (fun c => (c <=? g)%Z) (fit_candidates maps aZ nZ)).
  set (g' := fold_left Z.max cs (aZ + nZ)%Z).
  assert (Hcs : forall x, In x cs <->
            In x (fit_candidates maps aZ nZ) /\ (x <=? g)%Z = true)
    by (intro x0; unfold cs; exact (filter_In _ x0 _)).
  assert (Hlo : (aZ + nZ <= g')%Z) by (unfold g'; apply fold_max_ge_seed).
  assert (Hhi : (g' <= g)%Z).
  { unfold g'. apply fold_max_le; [lia|]. intros x Hx.
    apply Hcs in Hx. destruct Hx as [_ Hx]. now apply Z.leb_le. }
  assert (Hcand : In g' (fit_candidates maps aZ nZ)).
  { destruct (fold_max_in_or_seed cs (aZ + nZ)%Z) as [Heq|Hin].
    - assert (Heq' : g' = (aZ + nZ)%Z) by exact Heq.
      rewrite Heq'. now left.
    - apply Hcs in Hin. exact (proj1 Hin). }
  assert (Hg'W : bv_unsigned (Z_to_bv 64 g') = g')
    by (rewrite Z_to_bv_unsigned; apply bv_wrap_small; lia).
  assert (Hg'Al : (g' mod page_size = 0)%Z).
  { destruct Hcand as [Heq|Hin].
    - rewrite <- Heq.
      rewrite Z.add_mod, HaAl, HnAl by (unfold page_size; lia).
      reflexivity.
    - apply in_map_iff in Hin. destruct Hin as (p & Heq & _).
      rewrite <- Heq. apply page_round_up_Z_aligned. }
  assert (Hg'free : region_free maps (Z_to_bv 64 g') (Z_to_bv 64 nZ)
                    = true).
  { apply region_free_intro. intros b s Hin.
    pose proof (region_free_In _ _ _ _ _ Hgfree Hin) as Hno.
    unfold iv_overlap in *. rewrite HgW, HnW in Hno.
    rewrite Hg'W, HnW.
    apply andb_false_iff in Hno.
    set (B := bv_unsigned b) in *. set (S := bv_unsigned s) in *.
    destruct (Z.le_gt_cases (B + S) g) as [Hend|Hend].
    - (* entry ends at or below g: its rounded end is a candidate <= g *)
      assert (Hc : In (page_round_up_Z (B + S)) (fit_candidates maps aZ nZ)).
      { right. apply in_map_iff. exists (b, s).
        split; [reflexivity|assumption]. }
      assert (Hcle : (page_round_up_Z (B + S) <= g)%Z)
        by (apply page_round_up_Z_le; assumption).
      assert (Hcg' : (page_round_up_Z (B + S) <= g')%Z).
      { unfold g'. apply fold_max_ge_in. apply Hcs. split; [assumption|].
        now apply Z.leb_le. }
      pose proof (page_round_up_Z_ge (B + S)) as Hround.
      apply andb_false_iff. left. apply Z.ltb_ge.
      exact (Z.le_trans _ _ _ Hround Hcg').
    - (* entry ends above g: it must start at or above g + nZ *)
      destruct Hno as [Hno|Hno].
      + apply Z.ltb_ge in Hno. lia.
      + apply Z.ltb_ge in Hno.
        apply andb_false_iff. right. apply Z.ltb_ge.
        exact (Z.le_trans _ _ _
                 (Z.add_le_mono _ _ _ _ Hhi (Z.le_refl nZ)) Hno). }
  unfold higher_fit_b. apply existsb_exists. exists g'.
  split; [exact Hcand|].
  assert (Hg'base : (g' + nZ <= baseZ)%Z)
    by exact (Z.le_trans _ _ _
                (Z.add_le_mono _ _ _ _ Hhi (Z.le_refl nZ)) Hghi).
  rewrite Hg'free.
  rewrite (proj2 (Z.eqb_eq _ _) Hg'Al).
  rewrite (proj2 (Z.leb_le _ _) Hlo).
  rewrite (proj2 (Z.leb_le _ _) Hg'base).
  reflexivity.
Qed.

(** The easy direction, stated so this file proves an [iff] rather than
    half of one: a candidate the decision procedure accepts really is a
    page-aligned free gap inside the interval. *)
Lemma higher_fit_b_sound : forall maps aZ nZ baseZ,
  higher_fit_b maps aZ nZ baseZ = true ->
  exists g, (g mod page_size = 0)%Z /\ (aZ + nZ <= g)%Z
            /\ (g + nZ <= baseZ)%Z
            /\ region_free maps (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
Proof.
  intros maps aZ nZ baseZ H.
  unfold higher_fit_b in H. apply existsb_exists in H as (g & _ & Hg).
  apply andb_true_iff in Hg as [Hg Hfree].
  apply andb_true_iff in Hg as [Hg Hhi].
  apply andb_true_iff in Hg as [Hal Hlo].
  exists g. repeat split.
  - now apply Z.eqb_eq.
  - now apply Z.leb_le.
  - now apply Z.leb_le.
  - exact Hfree.
Qed.

(** …and the two together: [higher_fit_b] decides [no_higher_fit]. *)
Lemma no_higher_fit_iff : forall maps aZ nZ baseZ,
  (0 <= aZ)%Z -> (0 < nZ)%Z ->
  (aZ mod page_size = 0)%Z -> (nZ mod page_size = 0)%Z ->
  (baseZ < two_pow_64)%Z ->
  (higher_fit_b maps aZ nZ baseZ = false <-> no_higher_fit maps aZ nZ baseZ).
Proof.
  ltac2:(KReplay.run1 (kr_t_PlacementSearch ()) [] "p%1p%2p%3p'2g0000S10g000Pg0010g001Sg0021S11Q11Q11Q11Q11Q11g002VS12O1O1S13O1S14O1O1O1O1S15O1S16Q16O2O1g003;S17Q17Q17g003YS18g0045S19f2O2g004SS1:Q19f2O2g004oS1;Q17g005IS1<f4g005iS1=O2Q19O3S1>Q1>Q1:f4g006aO2g007ZQ1;g0085S1?g008US1@f8f7f6f5O4g00:?S1AO3S1Bg00:_S1Cf9f8f7f6O4S1DpB1000Q1Cf8f7f6f5O4S1EQ1;Q1?Q1@f9f8f7f6O4S1FQ1AO3pB1000Q1BQ17Q1;Q17Q1<f0Q1=O2Q19O3S1GQ18g00<JS1Hf:f9O2f1O2Q18Q1Hf2f:O2f9O2g00<gS1If=g00=aS1JQ15f3O2Q1JQ15f;O2S1KO3Q1?g00>GS1LQ1?f0O2S1MQ1;Q1?Q1If>Q1JQ15f4O2S1NQ1JQ15f<O2S1OO3f0O3Q1?Q1;Q1?Q1If@Q1JQ15f6O2Q1JQ15f>O2S1PO3f0O3Q1;Q1?f1Q1AO3S1Qi205HfreepB1120f1Q1;Q1?Q1If?Q1JQ15f5O2S1RQ1JQ15f=O2S1SO3S1Tg00>aS1UO3g00?AS1VQ1;Q1?Q1UQ1AO3S1Wg00?`S1XQ1?Q1@f@f?f>f=O4Q1?Q1;Q1?f0Q1AO3i211bpB0121f7Q1Ug00@<f@f?f>f=f6g00AoS1Yf>Q1=O2Q18Q19f>O2Q18Q19Q1=O2S1ZQ18Q19Q1<f@Q1=O2O2pB1000pB1000Q1Yf@Q1=f=O3Q1ZQ18Q19Q1<fAQ1=O2O2pB1000Q1Yf8Q1=O2Q18Q19f8O2S1[Q1ZQ18Q19Q1<f:Q1=O2S1\O2pB1000pB1000g00B`S1]f9Q1=O2g00CAQ1;Q17Q1=Q19O3S1^O1S1_Q1;Q17f:Q1Hg00CZS1`Q1=g00D7S1af:Q1=O2O2Q1\O2O3pB1000g00DTS1bf:Q1=O2Q1:Q19Q1=O2S1cg00E;S1dQ18Q19Q1<f;Q1=O2S1eO2Q1:Q1eQ1=O2O2pB1000g00EVS1ff;Q1=O2Q1:Q1=Q19O2S1gQ1dQ1:Q1=Q1<f<Q1=O2S1hO2Q18Q1hQ19O2O2pB1000g00F=S1if<Q1=O2Q1^Q1;Q17Q1af=Q1=O2Q19O3pB1000g00FcS1jf=Q1=O2Q1^Q1;Q17Q1<f>Q1=O2f>O3pB1000Q1af>Q1=O2Q17Q1<f?Q1=O2Q17Q1]fIQ1=O2Q1_Q1;Q17fJQ1HQ1`Q1=Q1afJQ1=O2O2Q1<fJQ1=O2O2O3pB1000Q1bfJQ1=O2Q1cQ1dQ18Q19Q1<fKQ1=O2S1kO2Q1:Q1kQ1=O2O2pB1000Q1ffKQ1=O2Q1gQ1dQ1:Q1=Q1<fLQ1=O2S1lO2Q18Q1lQ19O2O2pB1000Q1ifLQ1=O2Q1^Q1;Q17Q1afMQ1=O2Q19O3pB1000Q1jfMQ1=O2Q1^Q1;Q17Q1<fNQ1=O2fNO3pB1000Q1afNQ1=O2Q17Q1<fOQ1=O2Q17Q1]fOQ1=O2Q1_Q1;Q17fPQ1HQ1`Q1=Q1afPQ1=O2O2Q1<fPQ1=O2O2O3pB1000Q1bfPQ1=O2Q1cQ1dQ18Q19Q1<fQQ1=O2S1mO2Q1:Q1mQ1=O2O2pB1000Q1ffQQ1=O2Q1gQ1dQ1:Q1=Q1<fRQ1=O2S1nO2Q18Q1nQ19O2O2pB1000Q1ifRQ1=O2Q1^Q1;Q17Q1afSQ1=O2Q19O3pB1000Q1jfSQ1=O2Q1^Q1;Q17Q1<fTQ1=O2fTO3pB1000Q1afTQ1=O2Q17Q1<fUQ1=O2Q17p-0p-0p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17g00GIS1og00GiS1pg00HUS1qg00IAS1rQ17g00IjS1sQ17g00JSS1tQ1tQ1tQ1tQ1tQ1tQ1tQ1tQ1tg00K2S1uO1O1S1vO1S1wO1O1O1S1xO1O1O1S1yO2S1zg00KQS1{Q17g00L:S1|Q17g00L[Q12O1O2S1}Q1sQ17Q1xO2O3S1~O3g00M9S20O2S21Q1oQ1pQ1qQ1rQ17Q1zQ1{Q17Q1}Q1sQ17Q1tQ1tQ1yO1S22O1S23O2O3S24O3Q20O2S25Q1oQ1pQ1qQ1rQ17Q1sQ17Q22O2S26Q24O3Q20O2S27Q1oQ1pQ1qQ1rQ17Q26Q1~O3Q20O2S28Q1oQ1pQ1qQ1rQ17Q1sQ17Q1tQ1tQ1tQ23O1O1O1S29O2S2:Q1~O3Q20O2S2;Q1oQ1pQ1qQ1rQ17Q2:Q24O3Q20O2S2<Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ1qQ1rQ17Q1zQ1{Q17Q1}Q1sQ17Q1tQ1tQ29O1S2=O1S2>O2O3S2?O3Q20O2S2@Q1oQ1pQ1qQ1rQ17Q2:Q2?O3Q20O2S2AQ1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ1qQ1rQ17Q26Q2?O3Q20O2S2BQ1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2@Q1oQ1pQ2BQ1oQ1pQ28Q1oQ1pQ1qQ1rQ17Q1sQ17Q2=O2S2CQ1~O3Q20O2S2DQ1oQ1pQ1qQ1rQ17Q2CQ2?O3Q20O2S2EQ1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ1qQ1rQ17Q2CQ24O3Q20O2S2FQ1oQ1pQ2DQ1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ27Q1oQ1pQ28Q1oQ1pQ1qQ1rQ17Q1sQ17Q1tQ1tQ1tQ2>O1O1O1S2GO2S2HQ1~O3Q20O2S2IQ1oQ1pQ1qQ1rQ17Q2HQ24O3Q20O2S2JQ1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2@Q1oQ1pQ1qQ1rQ17Q2HQ2?O3Q20O2Q1oQ1pQ2IQ1oQ1pQ28Q1oQ1pQ2BQ1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2@Q1oQ1pQ2BQ1oQ1pQ28Q1oQ1pQ2;Q1oQ1pQ2AQ1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ2<Q1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ27Q1oQ1pQ28Q1oQ1pQ2;Q1oQ1pQ2<Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ1qQ1rQ17Q2CQ1rQ17Q1{Q17Q1}Q1sQ17Q1wO2O3Q1rQ17Q1sQ17Q1vO2S2KQ1sQ17Q1uO2S2LO3O3S2MO3Q20O2S2NQ1oQ1pQ2NQ1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ28Q1oQ1pQ2IQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ2JQ1oQ1pQ2IQ1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ27Q1oQ1pQ28Q1oQ1pQ2DQ1oQ1pQ2FQ1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ1qQ1rQ17Q1{Q17g00MeQ17Q14g00NFQ17Q1}Q12Q1|Q17Q19O2O4O3Q2:O3Q1rQ17Q24Q2MO3O3Q20O2S2OQ1oQ1pQ2OQ1oQ1pQ2DQ1oQ1pQ28Q1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ1qQ1rQ17Q2KQ1rQ17Q1sQ17Q1tQ1uO1O2Q2LO3O3Q20O2S2PQ1oQ1pQ2PQ1oQ1pQ28Q1oQ1pQ2;Q1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ2<Q1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ27Q1oQ1pQ28Q1oQ1pQ2;Q1oQ1pQ2<Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ28Q1oQ1pQ2DQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ2FQ1oQ1pQ2DQ1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ27Q1oQ1pQ28Q1oQ1pQ1qQ1rQ17Q1sQ17Q1tQ2GO1O2S2QQ1~O3Q20O2S2RQ1oQ1pQ1qQ1rQ17Q2QQ24O3Q20O2S2SQ1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2RQ1oQ1pQ28Q1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ28Q1oQ1pQ2;Q1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ2<Q1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ27Q1oQ1pQ28Q1oQ1pQ2;Q1oQ1pQ2<Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2@Q1oQ1pQ2AQ1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ2BQ1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2@Q1oQ1pQ2BQ1oQ1pQ28Q1oQ1pQ2RQ1oQ1pQ1qQ1rQ17Q2QQ2?O3Q20O2Q1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ2SQ1oQ1pQ2RQ1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ27Q1oQ1pQ28Q1oQ1pQ2DQ1oQ1pQ2FQ1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2@Q1oQ1pQ2EQ1oQ1pQ2DQ1oQ1pQ28Q1oQ1pQ2BQ1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ2@Q1oQ1pQ2BQ1oQ1pQ28Q1oQ1pQ2;Q1oQ1pQ2AQ1oQ1pQ2@Q1oQ1pQ21Q1oQ1pQ21Q1oQ1pQ25Q1oQ1pQ2<Q1oQ1pQ2;Q1oQ1pQ28Q1oQ1pQ27Q1oQ1pQ25Q1oQ1pQ21Q1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2OQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2PQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2NQ1oQ1pQ2Ng00NgQ1pO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q10Q1pO1g00OGS2TQ17Q2TQ17Q2TQ17g00OeS2UQ17f6O2f4Q2UQ17f:O2O4f2Q2TQ17Q2UQ17f8O2f:g00PCS2VQ17O1O4O4f1Q2TQ17Q2TQ17Q2UQ17f7O2f:Q2VQ17O1O4f3Q2TQ17Q2UQ17f9O2f5Q2VQ17O1O4O4O4g00PaQ17O1g00Q?S2Wg00QcS2XQ17O1g00RNS2Yg00RmS2ZQ2Zg00SMS2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[g00SmS2\Q2XQ17O1Q2YQ2ZQ2ZQ2[g00TQS2]Q17g00U<S2^Q17g00U_S2_Q13O1O2S2`g00VDS2ag00VkQ17Q19O2S2bO4g00WNS2cO7S2dg00WnS2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2^Q17Q13O2S2fQ2aQ2^Q17Q11Q12O1O2S2gO4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2dQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2^Q17Q11Q11Q2_Q12O1O1O1O2S2hQ2aQ2bO4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2`g00XPS2iQ2bO4Q2cO7S2jQ2eQ2ZO1g00Y7S2kQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2`Q2iQ2fO4Q2cO7g00Y[S2lQ2XQ17O1Q2YQ2ZQ2ZQ2[f<O6O7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2bQ2iQ2`O4Q2cO7S2mQ2eQ2ZO1Q2kQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2lQ2XQ17O1Q2YQ2ZQ2ZQ2[f=O6Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2fQ2iQ2`O4Q2cO7O7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[g00Z?Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2dO6S2nQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2gQ2ag00ZcS2oQ17g00[FS2pQ17Q2`Q2hO3Q2fO3O4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2dQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2^Q17Q2_Q12O1O2S2qQ2aQ2^Q17Q12O2S2rO4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2dQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2^Q17Q2_Q2_Q11Q12O1O1S2sO1O2S2tQ2aQ2bO4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2jQ2eQ2ZO1Q2kQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2`Q2iQ2qO4Q2cO7Q2lQ2XQ17O1Q2YQ2ZQ2ZQ2[f>O6O7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2mQ2eQ2ZO1Q2kQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2lQ2XQ17O1Q2YQ2ZQ2ZQ2[f?O6Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2qQ2iQ2`O4Q2cO7O7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2nQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2rQ2aQ2oQ17Q2pQ17Q2`Q2tO3Q2qO3O4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2dQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2^Q17Q2_Q2_Q12O1O1O2S2uQ2aQ2^Q17Q14O2S2vO4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2dQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2^Q17Q11Q2sO1O2S2wQ2aQ2bO4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2jQ2eQ2ZO1Q2kQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2`Q2iQ2uO4Q2cO7Q2lQ2XQ17O1Q2YQ2ZQ2ZQ2[f@O6O7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2mQ2eQ2ZO1Q2kQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2lQ2XQ17O1Q2YQ2ZQ2ZQ2[fAO6Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2uQ2iQ2`O4Q2cO7O7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2nQ2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2vQ2aQ2oQ17Q2pQ17Q2`Q2wO3Q2uO3O4Q2cO7O8Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2uQ2aQ2bO4Q2cO7Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2fQ2aQ2bO4Q2cO7Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2qQ2aQ2bO4Q2cO7Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2bQ2iQ2gO4Q2cO7Q2eQ2ZO1Q2WQ2XQ17O1Q2YQ2ZQ2ZQ2[Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2bg00[iS2xQ2rO4Q2cO7Q2eQ2ZO1Q2\Q2XQ17O1Q2YQ2ZQ2ZQ2[Q2]Q17Q2bQ2xQ2oQ17Q2rQ2gO3O4Q2cO7O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8g00\PQ2XQ17O1Q2[O2g00]2f0f2Q1LQ1?Q1UO2g00]dQ17Q19f1O3O4i224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125i264__x2pB0126i274__x3pB0127i284__x4pB0128i294__x5pB0129i2:4__x6pB012:i2;4__x7pB012;i2<4__x8pB012<i2=4__x9pB012=i2>5__x10pB012>i2?4__p1pB012?i2@4__p2pB012@i2A4__p3pB012Ai2B4__p4pB012Bi2C4__p5pB012Ci2D4__p6pB012Dp-0p-0p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q1;Q17f6Q19O3Q1;Q17f4f2O3pB1000Q1;Q17f7Q19O3Q1;Q17f;Q19O3S2ypB1000Q1:f8Q19O2Q1dQ1:f9f6O2f=O2pB1000Q1:Q19f9O2Q1df?Q1:f7f:O2O2pB1000Q1;Q17f:Q19O3g00^CS2zpB1000Q1;Q17f6Q1HQ1`f;f>O2f8O2O3pB1000Q2yQ1;Q17f8f6O3pB1000Q1;Q17f<Q19O3Q1;Q17f?Q19O3S2{pB1000Q1:f=Q19O2Q1dQ1:f>f:O2fDO2pB1000Q1:Q19f>O2Q1dfFQ1:f;f?O2O2pB1000Q2{Q2zpB1000Q1;Q17f:Q1HQ1`f@fBO2f<O2O3pB1000Q1;Q17f@Q19O3Q1;Q17f?f@O3pB1000Q1;Q17fAQ19O3Q1;Q17fCQ19O3S2|pB1000Q1:fBQ19O2Q1dQ1:fCfAO2fKO2pB1000Q1:Q19fCO2S2}Q1dfMQ1:fBfDO2O2pB1000Q1;Q17fDQ19O3Q2zpB1000Q1;Q17fDQ1HQ1`fEfFO2fCO2O3pB1000Q2|Q2|Q2|Q2}Q18Q19fCO2Q18Q19Q1HfDfEO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Df0Q18Q19f?O2Q18f?Q19O2Q1[Q18f8Q19O2Q18Q19f1O2Q18f1Q19O2f2f9f@Q1=fOf?f1f8fWfXf3f4f5f6f7f:f;f<f=f>fAfBfCfDfEfNfRfSfTfUOTi2E7__arithpB212Ei2F2r1pB212Fi2G2q1pB212Gi2H3H13pB212Hi2I3H12pB212Ii2J3H11pB212Ji2K3H10pB212Ki2L2H9pB212Li2M2r0pB212Mi2N2q0pB212Ni2O2H8pB212Oi2P2H7pB212Pi2Q2H6pB212Qi2R2H5pB212Ri2S2H4pB212Si2T1rpB212Ti2U1qpB212Ui2V2H3pB212Vi2W2H2pB212Wi2X2H1pB212Xi2Y2H0pB212Yi2Z1HpB212Zi2[6__sat0pB212[i2\6__sat1pB212\i2]6__sat2pB212]f;f:f9f8f5f4f3f0O>O6Q1WQ1XQ1?Q1UQ1?Q1?p-0f0g00^`S2~Q2zn0112100020000i2^1epB012^g00_<S30Q1Af0O6Q2zQ1VQ2zf0O2S31pB212Zi2_2HfpB212_O2pB0120Q1;Q1?Q1TQ1AO3Q1LQ1?Q1AO2S32pB0120n0112100020100f0O1pB2120pB2121i2`4HghipB012`i2a4HglopB012ai2b4HgAlpB012bi2c1gpB012cQ1DepB012_Q1EQ1FQ1?Q1MQ1;Q1?Q1@f:f9f8f7O4f0O3Q1?Q1;Q1?Q1@f<f;f:f9O4f0O3Q1QpB112_f1Q1;Q1?Q1@f;f:f9f8O4S33Q1UO3Q1VQ1Wg00_Xf<f;f:f9f0O5g00aHS34Q17Q17Q1dQ1GQ1dQ18Q1Hf<f;O2f0O2Q1dQ18Q1Hf0f;O2f:O2Q1;Q1?Q1If=Q1JQ15f0O2S35Q1KO3Q1UO3O2O2O2pB012cO2Q34Q17Q17Q1dQ1GQ1dQ18Q1Hf=f<O2f0O2Q1dQ18Q1Hf0f<O2f;O2Q1;Q1?Q1If>Q35Q1OO3Q1UO3O2O2O2pB012cQ2zf0Q17Q1dQ1GQ1dQ18Q1Hf?f>O2f0O2Q1dQ18Q1Hf0f>O2f=O2Q1;Q1?Q1If@Q35Q1PO3Q1UO3O2O2O2Q1dQ1;Q17Q1<f1Q1=O2Q19O3Q1dQ18Q1Hf@f?O2f1O2Q1dQ18Q1Hf1f?O2f>O2Q1;Q1?Q1IfAQ1JQ15f1O2Q1JQ15f?O2O3Q1UO3O2O2Q2zf0Q1;Q17Q1<f3Q1=O2Q19O3Q1dQ18Q1HfCfBO2f4O2Q1dQ18Q1Hf4fBO2fAO2Q1;Q1?Q1IfDQ1NQ1JQ15fBO2O3Q1UO3O2O2Q1dQ18Q1HfDfCO2f5O2Q1dQ18Q1Hf5fCO2fBO2Q1;Q1?Q1IfEQ1RQ1JQ15fCO2O3Q1UO3O2Q2zf0Q18Q1HfFfEO2f7O2Q1dQ18Q1Hf8fFO2fEO2Q1;Q1?Q1IfHQ1JQ15f8O2Q1JQ15fFO2O3Q1UO3O2Q1dQ18Q1Hf9fGO2fFO2Q1;Q1?Q1IfIQ1JQ15f9O2Q1JQ15fGO2O3Q1UO3Q2zf0Q18Q1Hf;fIO2fHO2Q1;Q1?Q1IfLQ1OQ1JQ15fJO2O3Q1UO3Q1XQ1?Q1IfMQ1SQ1JQ15fKO2O3Q1?Q1;Q1?f0Q1UO3pB0121f0Q1AfDf=f9f5f1O4O6Q1;Q1?Q1AQ1UO3Q1XQ1?Q1AQ1?Q1?p-0f0Q2zQ2~n0112100020000pB012^Q30Q1Uf0O6Q2zQ31pB212YpB2120pB0120pB012`f1f0O2n2001000000121000000pB012YpB012af1f0O2n2001000000121000000pB012YpB012bf1f0O2n2001000000121000000pB012YpB012cf1f0O2i2d1xn201100000012112d000pB212_O2pB012_Q1;Q1?Q33Q1AO3Q32pB012_n0112100020100f0O1pB212_pB2121pB012ZO4i2e5HbasepB012ei2f4HnAlpB012fi2g4HaAlpB012gi2h5HnPospB012hi2i5HaPospB012ii2j5baseZpB012ji2k2nZpB012ki2l2aZpB012li2m4mapspB012mo").
Qed.

(* =========================================================================
   THE PLACEMENT WITNESS — one concrete address, for proofs that want one

   [Mmap.mmap_spec] places a mapping with [Mmap.linux_place], which is a
   Prop and has at most one solution
   ([Checks.Placement.linux_place_unique]); a proof that wants to compute
   an address needs an executable search.  This file gives one: an
   executable search, a soundness lemma against admissibility conditions,
   and a completeness lemma saying the search finds an address whenever
   one exists.

   IT IS KERNEL-*LIKE*, NOT KERNEL-PINNED, and the difference is the whole
   reason it lives here rather than in the spec.  Linux's answer is a
   function of the ledger, the run's [mm->mmap_base] and the kernel build,
   and [Mmap.linux_place] is that function (its executable twin is
   [Checks.Placement.linux_place_b]).  The search here is a different
   function: every address it returns is admissible, which is all a
   witness has to be, but it need not be Linux's address.

   Determinism IS claimed here, and may be: [find] returns the first
   fitting candidate in the candidate list's order, so [place] is a
   function of its arguments.  That claim is about this function, not
   about any kernel.
   ========================================================================= *)

(** The candidate list for a search from a floor, rather than from a
    grant's end.  Same shape as [fit_candidates] — the floor itself, plus
    the page-rounded end of every ledger entry — and
    [higher_fit_b_as_place] below records that it IS the same list, so the
    completeness argument transfers instead of being redone. *)
Definition search_candidates (maps : list (word * word)) (loZ : Z)
    : list Z :=
  loZ :: map (fun p => page_round_up_Z (bv_unsigned (fst p)
                                        + bv_unsigned (snd p))%Z)
             maps.

(** Is [g] a placement this search may return?  These are exactly
    [Mmap.mmap_spec]'s conditions, with the user range given as an
    interval: page-aligned, at or above [loZ], ending at or below [hiZ],
    and disjoint from every recorded mapping. *)
Definition place_fits (maps : list (word * word)) (loZ hiZ nZ : Z) (g : Z)
    : bool :=
  (g mod page_size =? 0)%Z && (loZ <=? g)%Z && (g + nZ <=? hiZ)%Z
  && region_free maps (Z_to_bv 64 g) (Z_to_bv 64 nZ).

Definition place (maps : list (word * word)) (loZ hiZ nZ : Z)
    : option Z :=
  find (place_fits maps loZ hiZ nZ) (search_candidates maps loZ).

(** ---- soundness: what comes out satisfies the spec's conditions ---- *)

Lemma place_sound : forall maps loZ hiZ nZ a,
  place maps loZ hiZ nZ = Some a ->
  (a mod page_size = 0)%Z /\ (loZ <= a)%Z /\ (a + nZ <= hiZ)%Z
  /\ region_free maps (Z_to_bv 64 a) (Z_to_bv 64 nZ) = true.
Proof.
  intros maps loZ hiZ nZ a H.
  unfold place in H. apply find_some in H as [_ Hf].
  unfold place_fits in Hf.
  apply andb_true_iff in Hf as [Hf Hfree].
  apply andb_true_iff in Hf as [Hf Hhi].
  apply andb_true_iff in Hf as [Hal Hlo].
  repeat split.
  - now apply Z.eqb_eq.
  - now apply Z.leb_le.
  - now apply Z.leb_le.
  - exact Hfree.
Qed.

(** ---- completeness: if any address fits, the search returns one ---- *)

Lemma existsb_find : forall {A} (f : A -> bool) l,
  existsb f l = true -> exists x, find f l = Some x.
Proof.
  intros A f l. induction l as [|y l IH]; cbn; [discriminate|].
  destruct (f y) eqn:Hy; [intros _; now exists y|].
  cbn. exact IH.
Qed.

(** The candidate list a search from [loZ] walks is the one
    [fit_candidates] builds for a grant ending at [loZ], and the two
    fitting tests agree on it.  Stated so [higher_fit_b_complete]'s
    sliding argument carries over rather than being proved twice. *)
Lemma higher_fit_b_as_place : forall maps loZ hiZ nZ,
  higher_fit_b maps (loZ - nZ) nZ hiZ
  = existsb (place_fits maps loZ hiZ nZ) (search_candidates maps loZ).
Proof.
  intros maps loZ hiZ nZ.
  unfold higher_fit_b, place_fits, search_candidates, fit_candidates.
  replace (loZ - nZ + nZ)%Z with loZ by lia.
  reflexivity.
Qed.

(** THE NONEMPTINESS OBLIGATION, and it is stated where it cannot compute
    away: quantified over the ledger and over a witness address, so no
    instance of it reduces to a triviality.  It says the search FINDS
    something whenever something is there — not that some particular
    concrete call happens to succeed, which a computation could discharge
    without the search being any good.

    IT IS CONDITIONAL, and the unconditional form is not available.  "The
    admissible set is nonempty" is FALSE for an arbitrary ledger: a full
    one has no gap, which is what [place_finds_nothing_when_full] below
    exhibits.  The honest unconditional statement would be a COUNTING
    argument — the occupied extent plus [nZ] fitting inside the range
    implies a gap exists — and that is not proved here.

    Nobody currently needs it, which is why.  A computational proof
    strategy arrives with a CONCRETE ledger and can exhibit a gap, so
    this is the shape it uses; and the spec's own anti-vacuity does not
    rest on this file at all, since [Mmap.mmap_spec]'s
    [alt (errno_from mmap_errnos) (choose ...)] collapses onto the errno
    arm when no address satisfies the guard, which makes an exhausted
    address space a modeled behaviour rather than a gap.  The counting
    argument is the stronger statement, and it is still open. *)
Lemma place_complete : forall maps loZ hiZ nZ g,
  (0 <= loZ)%Z -> (0 < nZ)%Z ->
  (loZ mod page_size = 0)%Z -> (nZ mod page_size = 0)%Z ->
  (hiZ < two_pow_64)%Z ->
  (g mod page_size = 0)%Z -> (loZ <= g)%Z -> (g + nZ <= hiZ)%Z ->
  region_free maps (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true ->
  exists a, place maps loZ hiZ nZ = Some a.
Proof.
  intros maps loZ hiZ nZ g Hlo0 Hn Hloal Hnal Hhi HgAl Hglo Hghi Hfree.
  apply existsb_find. rewrite <- higher_fit_b_as_place.
  apply (higher_fit_b_complete maps (loZ - nZ) nZ hiZ g).
  - lia.
  - exact Hn.
  - rewrite Zminus_mod, Hloal, Hnal. reflexivity.
  - exact Hnal.
  - exact Hhi.
  - exact HgAl.
  - lia.
  - exact Hghi.
  - exact Hfree.
Qed.

(** ---- the two together, at the spec's own interval ---- *)

(** The search a caller actually wants: over the whole user address space
    the model describes, against the ledger the spec checks.  [page_size]
    as the floor is what gives the spec's [0 < a]; a caller that wants a
    kernel-like bottom-up base passes it instead, and everything above
    still applies. *)
Definition place_in_model (h : VmMaps) (nZ : Z) : option Z :=
  place (vm_reserved h ++ vm_maps h) page_size (alloc_top h) nZ.

(** SOUNDNESS AGAINST THE SPEC'S GUARD, and the conclusion is stated at
    [bv_unsigned (Z_to_bv 64 a)] rather than at [a] ON PURPOSE.

    The guard's conditions are about a [word]: [mmap_spec] quantifies
    over [a : word] and constrains [bv_unsigned a].  This search works in
    [Z], so a conclusion phrased about [a : Z] is the guard's conditions
    TRANSPORTED, not the guard's conditions — they coincide only where
    [bv_unsigned (Z_to_bv 64 a) = a], which needs [0 <= a < 2 ^ 64] and
    does not follow from [place_sound] alone.  Saying "conjunct for
    conjunct" of the [Z] form would overstate by exactly that coercion
    step.

    [0 <= nZ] is what closes it, and every caller has it for free:
    [nZ] is [page_round_up_Z (bv_unsigned len)] at each use site.  The
    round-trip is stated as the first conjunct rather than assumed, so a
    caller gets the bridge along with the conditions.

    Below [0 <= nZ] the search is not wrong, merely unconstrained by this
    lemma — no divergence is reachable, since a negative length makes the
    ceiling test pass on candidates the [region_free] test then rejects —
    but an unreachable gap in a statement is still a gap in the
    statement.

    Still minus the budget, which is the caller's to discharge because it
    depends on the model rather than on the ledger. *)
Lemma place_in_model_admissible : forall h nZ a,
  (0 <= nZ)%Z ->
  place_in_model h nZ = Some a ->
  bv_unsigned (Z_to_bv 64 a) = a
  /\ (bv_unsigned (Z_to_bv 64 a) mod page_size = 0)%Z
  /\ (0 < bv_unsigned (Z_to_bv 64 a))%Z
  /\ (bv_unsigned (Z_to_bv 64 a) + nZ <= alloc_top h)%Z
  /\ region_free (vm_reserved h ++ vm_maps h)
       (Z_to_bv 64 a) (Z_to_bv 64 nZ) = true.
Proof.
  intros h nZ a Hn H. unfold place_in_model in H.
  destruct (place_sound _ _ _ _ _ H) as (Hal & Hlo & Hhi & Hfree).
  pose proof (alloc_top_lt h) as Htop. unfold two_pow_64 in Htop.
  assert (Hrt : bv_unsigned (Z_to_bv 64 a) = a).
  { rewrite Z_to_bv_unsigned. apply bv_wrap_small.
    unfold bv_modulus. unfold page_size in Hlo. cbn. lia. }
  rewrite Hrt. repeat split; try assumption.
  unfold page_size in Hlo. lia.
Qed.

Example place_accepts_a_negative_length :
  place_in_model (mkVmMaps [] [] 0 0 0) (-4096) = Some 4096%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma place_in_model_complete : forall h nZ g,
  (0 < nZ)%Z -> (nZ mod page_size = 0)%Z ->
  (g mod page_size = 0)%Z -> (page_size <= g)%Z ->
  (g + nZ <= alloc_top h)%Z ->
  region_free (vm_reserved h ++ vm_maps h)
    (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true ->
  exists a, place_in_model h nZ = Some a.
Proof.
  intros h nZ g Hn Hnal HgAl Hglo Hghi Hfree.
  unfold place_in_model.
  apply (place_complete _ _ _ _ g); try assumption.
  - unfold page_size. lia.
  - unfold page_size. reflexivity.
  - exact (alloc_top_lt h).
Qed.

(* ---- the bridge to Linux's rule ---- *)

(** The same search over the window Linux FALLS BACK to
    ([[TASK_UNMAPPED_BASE, alloc_top h)], mm/mmap.c,
    [generic_get_unmapped_area_topdown], Linux v6.18.46 commit
    ).  Its floor is the only difference from
    [place_in_model], and the floor is what makes the answer a witness
    Linux's rule accepts. *)
Definition place_in_model_linux (h : VmMaps) (nZ : Z) : option Z :=
  place (vm_reserved h ++ vm_maps h) task_unmapped_base (alloc_top h) nZ.

(** THE WITNESS A BUILDER NEEDS.  A free gap in Linux's fallback window
    means the rule has an answer — for every kernel build and every
    hint.  The answer is [Placement.linux_place_b]'s, NOT [g]: the
    search here only shows the admissible set is non-empty. *)
Lemma place_in_model_linux_grants : forall h thp hint nZ g,
  (0 < nZ)%Z -> (nZ mod page_size = 0)%Z ->
  place_in_model_linux h nZ = Some g ->
  exists a, linux_place h thp hint nZ a.
Proof.
  intros h thp hint nZ g HnPos HnAl H. unfold place_in_model_linux in H.
  destruct (place_sound _ _ _ _ _ H) as (Hal & Hlo & Hhi & Hfree).
  apply (linux_place_exists h thp hint nZ HnPos HnAl).
  exists g. right. unfold gap_fits. repeat split; assumption.
Qed.

(** …and the search finds one whenever a free aligned range sits in
    that window, so the bridge is not vacuous. *)
Lemma place_in_model_linux_complete : forall h nZ g,
  (0 < nZ)%Z -> (nZ mod page_size = 0)%Z ->
  (g mod page_size = 0)%Z -> (task_unmapped_base <= g)%Z ->
  (g + nZ <= alloc_top h)%Z ->
  region_free (vm_reserved h ++ vm_maps h)
    (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true ->
  exists a, place_in_model_linux h nZ = Some a.
Proof.
  intros h nZ g Hn Hnal HgAl Hglo Hghi Hfree.
  unfold place_in_model_linux.
  apply (place_complete _ _ _ _ g); try assumption.
  - unfold task_unmapped_base. lia.
  - unfold task_unmapped_base, page_size. reflexivity.
  - exact (alloc_top_lt h).
Qed.

(* ---- that the completeness lemma is not vacuous ---- *)

(** [place_complete] concludes [exists a, place … = Some a], which cannot
    hold for a reason other than the search returning something — the
    only way it could be hollow is if its HYPOTHESES were unsatisfiable,
    which no reader can see by inspection.  These three instances settle
    that, and they are computations rather than assumptions: the first
    two exhibit ledgers meeting every premise, and the third exhibits one
    that does not, so the function is visibly partial rather than
    trivially total. *)

Definition witness_ledger : list (word * word) :=
  [(Z_to_bv 64 4096, Z_to_bv 64 8192)].

(** The top a hand-built ledger stands under ([State.mkVmMaps] seeds the
    stack pointer at the bottom of the SP window), so the instances
    below are stated at the same bound every other concrete case in the
    tree uses. *)
Definition demo_top : Z := alloc_top (mkVmMaps [] [] 0 0 0).

(** The search SKIPS an occupied candidate.  [page_size] is a candidate
    and is inside the entry, so the answer is the entry's page-rounded
    end — not the first thing in the list. *)
Example place_skips_the_occupied_floor :
  place witness_ledger page_size demo_top 4096 = Some 12288%Z.
Proof. vm_compute. reflexivity. Qed.

(** …and the premises of [place_complete] are met at that instance, by a
    witness the search did not have to be told about: the address it
    returns is itself one. *)
Example place_complete_premises_are_satisfiable :
  (0 <= page_size)%Z /\ (0 < 4096)%Z
  /\ (page_size mod page_size = 0)%Z /\ (4096 mod page_size = 0)%Z
  /\ (demo_top < two_pow_64)%Z
  /\ (12288 mod page_size = 0)%Z /\ (page_size <= 12288)%Z
  /\ (12288 + 4096 <= demo_top)%Z
  /\ region_free witness_ledger (Z_to_bv 64 12288) (Z_to_bv 64 4096) = true.
Proof.
  unfold page_size, demo_top, two_pow_64. rewrite alloc_top_mkVmMaps.
  repeat split; try (vm_compute; reflexivity); try lia.
Qed.

(** THE PARTIALITY: a ledger with nothing left returns [None].  A search
    that always succeeded would make [place_complete] true and useless,
    which is what this rules out.

    It says nothing about the SPEC's errno arm.  [Mmap.mmap_spec]'s
    [alt (errno_from mmap_errnos) (choose ...)] makes -ENOMEM available
    unconditionally, whatever this file does — see [place_complete]'s
    note above.  What is partial here is the WITNESS, not the spec. *)
Definition full_ledger : list (word * word) :=
  [(Z_to_bv 64 4096, Z_to_bv 64 (demo_top - 4096))].

Example place_finds_nothing_when_full :
  place full_ledger page_size demo_top 4096 = None.
Proof. vm_compute. reflexivity. Qed.
