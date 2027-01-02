(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees BtWin BtCensus1 BtCensus2
  BtCensus3 BtCensus4 BtCensus5 BtAccount BtAccount2 BtItem6b BtExports
  BtSized BtTerm.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ZReproL0 ZReproG6A
  ZReproG6C.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ZReproG6E () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5BtWin4wsumC47Corelib4Init3Nat3addC56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z6of_natC46Stdlib9micromega;ZifyClasses;rew_iff_revK47Corelib4Init9Datatypes3nat01K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic8iff_reflK47Corelib4Init5Logic2eq01C46Stdlib9micromega;ZifyClasses6mkapp2C46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega8ZifyInst7Inj_Z_ZC46Stdlib9micromega;ZifyClasses5mkappK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula04I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init5Logic6eq_indI47Corelib4Init9Datatypes4prod00I46Stdlib;setoid_ring<Ring_polynom5PExpr00K47Corelib4Init9Datatypes4list02C46Stdlib;setoid_ring:ZArithRing>Zr_ring_lemma1C46Stdlib;setoid_ring8Ring_tac@ring_subst_niterK46Stdlib;setoid_ring<Ring_polynom5PExpr04K46Stdlib;setoid_ring<Ring_polynom5PExpr05K46Stdlib;setoid_ring<Ring_polynom5PExpr03K47Corelib4Init5Logic4True01C46Stdlib;setoid_ring<Ring_polynom>mk_monpol_listK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3subC56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z7quotremI46Stdlib;setoid_ring<Ring_polynom3Mon00I46Stdlib;setoid_ring<Ring_polynom3Pol00C46Stdlib;setoid_ring<Ring_polynom3PeqC46Stdlib;setoid_ring<Ring_polynom:norm_substC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes3nat02C56Stdlib6ZArith4Znat5Nat2Z8inj_succC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegC56Stdlib6ZArith6BinInt1Z2leK46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   1.  wsum glue.
   ========================================================================== *)

Lemma g6_wsum_split : forall (f : Z -> Z) lo m n,
  wsum f lo (m + n)%nat = wsum f lo m + wsum f (lo + Z.of_nat m) n.
Proof.
  ltac2:(KReplay.run1 (kr_t_ZReproG6E ()) [] "p%1p%2p'2g0000S10Q10pB1000Q10g000NS11g000mQ11Q10Q11g001NS12Q10g001hS13f5f1g003GS14f2f0O2O3g003^S15Q13f5f1f2O3Q13f5Q15f1g004;S16f2O1O2f0O3O2O3i201npB1120i212lopB1121S17i221mpB0122Q10Q11g004[S18Q12Q10f1Q15f1Q16g005FS19O1O2S1:O3S1;Q12Q10f1Q15f1g005eS1<O2S1=O3g006CS1>Q10Q10Q12Q10O1Q10f0i231xpB0123Q12Q10O1Q10Q10g006hQ12Q10f1f0O3O1i241ypB0124pB0123S1?f1f1g007FS1@Q10f1O2S1AQ1:Q1=g007`S1BQ10Q10Q10Q10Q10Q10Q15Q10f0pB0123Q10f0pB0123Q10f0pB0123Q15Q10Q10Q1@Q10g008FQ10Q10g008iQ15f1f0O2O4O2pB0122pB0120S1Cf1f1Q1AQ16Q19O1Q1<g009MS1DQ11Q10Q10Q10Q16Q16Q10f0pB0123Q10f0pB0123Q11Q1@Q10Q16f0O1O2pB0123S1EQ19Q1<Q1@Q10Q1<O2O<OBO<f4f1O1Q10Q10g00:2S1Fg00:RS1GO1g00;>S1HQ1GO1g00;^S1IQ10f1O2g00<<S1JQ10O1g00<ZS1Kg00=>S1LQ10O1g00=iS1Mg00>HS1NQ1Ng00>hS1Og00?HS1PQ10g00@3S1QQ10g00@VS1RO2S1Sg00A;S1Tg00AbS1UQ10Q1Sg00BES1VQ10Q1<O2O3O4g00BhS1WO7g00CHQ1LQ10O1Q1OO2S1Xg00Cjf0f2Q1@g00D\S1Yg00E<S1ZO2S1[Q12Q1Yg00E\f0f2O2Q1ZO3dg00FHQ10Q1<f1O3O4S1\i254__ffpB2125i268__varmappB2126i275__witpB2127i284__x1pB0128Q10Q12Q10f0Q15f0Q1<O2O3pB1128f0f3O1i297__arithpB2129i2:1fpB212:O4Q1;g00FgS1]Q10f2Q10Q12Q10Q13f6f3f2O3S1^Q15Q1<Q13f6f0f2O3O2O3i2;1zpB012;Q1Fg00GCS1_g00GcS1`Q10O1Q1`Q10O1O2S1aO1S1bQ1HQ1aO1S1cg00HMS1dQ10Q1^Q1FQ10O1O3Q1HQ10O1g00HmS1eg00I\S1ff0f1g00JKS1gQ10Q1RO2S1hg00K5S1iQ10g00K_Q10Q1<O2Q1hO3S1jg00LIS1kQ1[Q12Q1Yg00LeQ10Q1<g00MVS1lQ1RO1Q15g00N4S1mg00NQS1ng00NnS1og00OKS1pg00OhS1qf1O:S1rQ1HQ1_Q1_Q10g00PIO2g00Q1Q10O1O2O1S1sg00QYS1tQ10Q1pg00R?S1uQ10Q1<Q1lQ1RO1Q15Q1mQ1nQ1oQ1pQ1qQ1ff0Q1hO<Q1uQ10Q1<Q1lQ1RO1Q15Q1mQ1nQ1oQ1pQ1qQ1ff0Q1jO<O4i2<3lmppB212<Q1ZO3dO7i2=7fv_listpB212=i2>8hyp_listpB212>Q12Q10Q13f5f2f1O3S1vQ15Q1<Q1vO2O3eQ15f2Q16Q19O1O2f0O6i2?1HpB212?Q12Q10Q13f4f1Q14Q19f0O2O3Q15Q13f4f1Q19O3Q13f4Q1:f0O3O2O3epB0120pB0121Q11Q17Q10Q11g00RlQ10Q15Q13f6Q15f1Q1lQ1RO1O2S1wf3O3Q13f6Q15Q1wQ16f3O1O2S1xf0O3O2Q10Q12Q10Q15f7f2O1f0O2Q15Q15f7f2O1Q13f7Q15f2Q1lQ1RO1O2S1yf4O3S1zO2Q13f7Q15f2Q16g00SJS1{f4O1O1O2S1|f1O3S1}O2S1~O3pB012;Q18Q12Q10Q15f1Q16Q1{f3O1O1S20O2S21Q1xO3S22Q12Q10Q15f1Q15Q16f3O1Q1lQ1RO1O2S23O2S24Q1xO3Q1>Q10Q10Q12Q10O1Q10f0pB0123Q12Q10O1Q1?Q21Q24Q1BQ10Q10Q10Q10Q10Q10Q15Q10f0pB0123Q10f0pB0123Q10f0pB0123Q15Q1Cf1f1Q1AQ20Q23Q1DQ11Q10Q10Q10Q16Q16Q10f0pB0123Q10f0pB0123Q1EQ1{f3O1Q23Q1DQ11Q11Q10Q10Q1{Q16Q16Q10Q15f0Q1lQ1RO1O2S25pB0123g00Sif3Q16f3O1Q1@Q10Q16f3O1O2O<O<OBQ1xQ1xQ1@Q10Q1xO2O<g00TMf3O1g00U2Q1<Q16f3O1O2Q10Q10Q1FQ1GO1Q1HQ1GO1g00UNQ10Q1IQ10f2O2f1g00UlQ10O1O4Q1JQ10O1Q1KQ1LQ10O1Q1MQ1NQ1NQ1OQ1PQ10Q1UQ10Q1SQ1UQ10Q1QQ10g00VJS26Q1RO1O2S27Q1VQ10Q1lQ1RO1O2S28O3O3Q1TQ1UQ10Q1UQ10Q1SQ28O3Q27O3O4Q1WO7Q1XQ1\pB2125pB2126pB2127pB0128i2@4__x2pB012@Q10Q10Q12Q10Q15f0Q1wO2Q15Q25f1O2O3pB1128pB112@f0Q16f5O1f3O2pB2129i2A4cstrpB212AO4Q22Q1]Q10Q1|Q10Q12Q10Q15f8f3O1Q15Q13f8Q15f3Q1lQ1RO1O2f5O3S29Q13f8f0f2O3O2O2Q15Q15f8f3O1Q29O2Q13f8Q15f3Q16Q1{f5O1O1O2f2O3S2:O2O3pB012;Q1bQ1cQ1dQ10f8f3O1Q1dQ10Q29Q1dQ10Q2:Q1FQ10O1O3O3O3Q1HQ10O1Q1eQ1ff0f1Q1iQ10Q1hQ1iQ10Q1gQ10Q26Q1RO1O2S2;Q1gQ10g00VoQ1RO1O2S2<O3O3S2=Q1iQ10Q1iQ10Q1hQ2;O3Q2<O3S2>Q1kQ1[Q12Q1YQ1rQ1sQ1tQ10Q1pQ1uQ10Q1<Q1lQ1RO1Q15Q1mQ1nQ1oQ1pQ1qQ1ff0Q2=O<Q1uQ10Q1<Q1lQ1RO1Q15Q1mQ1nQ1oQ1pQ1qQ1ff0Q2>O<O4pB212<Q1ZO3dO7pB212=pB212>Q12Q10Q15f7f2O1Q15Q1zQ1}O2O2Q1~O3eQ15Q1yQ16f4O1O2f0O6pB212?Q13f6Q1wQ14f3f0O2O3f2Q1wf0O2O6Q12Q10Q13f6f1Q14Q1{f3O1f0O2O3Q15Q13f6f1Q1{f3O1O3Q13f6Q21f0O3O2O3epB0120pB0121i2B2IHpB012BpB0122f0f1O5pB0122pB0121pB012:o").
Qed.

Lemma g6_wsum_const : forall (c : Z) lo n,
  wsum (fun _ => c) lo n = Z.of_nat n * c.
Proof.
  intros c lo n; revert lo; induction n as [|n IH]; intro lo;
    cbn [wsum]; [ring|].
  rewrite IH. rewrite Nat2Z.inj_succ. ring.
Qed.

(** The position-sum / value-sum exchange. *)
Lemma wsum_by_value : forall n (hp : zarr) (F : Z -> Z) lo V,
  0 <= V ->
  (forall p, lo <= p < lo + Z.of_nat n -> 0 <= hp p < V) ->
  wsum (fun p => F (hp p)) lo n
  = wsum (fun v => wcount hp lo n v * F v) 0 (Z.to_nat V).
Proof.
  induction n as [|n IH]; intros hp F lo V HV Hr.
  - cbn [wsum].
    symmetry. apply g6_wsum_zero.
    intros v _. unfold wcount. cbn [wsum]. ring.
  - rewrite (wsum_split_first (fun p => F (hp p)) lo n).
    rewrite (IH hp F (lo + 1) V HV
               ltac:(intros p Hp; apply Hr; lia)).
    rewrite (wsum_ext (fun v => wcount hp lo (S n) v * F v)
               (fun v => (if Z.eqb (hp lo) v then 1 else 0) * F v
                         + wcount hp (lo + 1) n v * F v)
               0 (Z.to_nat V)).
    2:{ intros v _.
        unfold wcount at 1.
        rewrite (wsum_split_first (fun i => ind (Z.eqb (hp i) v)) lo n).
        unfold ind at 1. unfold wcount. ring. }
    rewrite wsum_plus.
    rewrite (wsum_delta F (hp lo) 0 (Z.to_nat V))
      by (rewrite Z2Nat.id by lia;
          pose proof (Hr lo ltac:(lia)); lia).
    ring.
Qed.

(* ==========================================================================
   2.  bt_force2, in full.
   ========================================================================== *)

Lemma g6_t_freq_setfreq_same : forall t i v, t_freq (t_setfreq t i v) i = u16 v.
Proof.
  intros t i v. unfold t_setfreq, t_freq. cbn [tr_fc]. apply zset_same.
Qed.

Lemma g6_t_freq_setfreq_other : forall t i v j,
  j <> i -> t_freq (t_setfreq t i v) j = t_freq t j.
Proof.
  intros t i v j Hne. unfold t_setfreq, t_freq. cbn [tr_fc].
  apply zset_other. exact Hne.
Qed.

Lemma g6_t_len_setfreq : forall t i v j, t_len (t_setfreq t i v) j = t_len t j.
Proof. intros t i v j. reflexivity. Qed.

(** The full spec of the force loop at real fuel: which node(s) it invents,
    that their entry frequency is zero, and the counter deltas. *)
Lemma bt_force2_full : forall stree elems t hp dep hlen maxc ol sl
                              t1 hp1 dep1 hlen1 maxc1 ol1 sl1,
  bt_force2 3%nat stree t hp dep hlen maxc ol sl
    = (t1, hp1, dep1, hlen1, maxc1, ol1, sl1) ->
  3 <= elems ->
  InitOut elems t hp hlen maxc ->
  maxc <= maxc1
  /\ ( (2 <= hlen /\ t1 = t /\ maxc1 = maxc /\ ol1 = ol /\ sl1 = sl)
     \/ (exists v1,
           hlen = 1 /\ t1 = t_setfreq t v1 1
           /\ t_freq t v1 = 0 /\ 0 <= v1 <= maxc1 /\ v1 < elems
           /\ ol1 = u64 (ol - 1)
           /\ sl1 = match stree with
                    | None => sl
                    | Some st => u64 (sl - t_len st v1)
                    end)
     \/ (hlen = 0 /\ t1 = t_setfreq (t_setfreq t 0 1) 1 1
         /\ t_freq t 0 = 0 /\ t_freq t 1 = 0 /\ maxc1 = 1
         /\ ol1 = u64 (ol - 2)
         /\ sl1 = match stree with
                  | None => sl
                  | Some st => u64 (sl - t_len st 0 - t_len st 1)
                  end) ).
Proof.
  intros stree elems t hp dep hlen maxc ol sl
         t1 hp1 dep1 hlen1 maxc1 ol1 sl1 E Hel Hout.
  pose proof (io_hlen _ _ _ _ _ Hout) as Hh0.
  pose proof (io_maxc _ _ _ _ _ Hout) as Hmc0.
  cbn [bt_force2] in E.
  cbv zeta in E.
  destruct (Z.leb 2 hlen) eqn:E2.
  { apply Z.leb_le in E2. inversion E; subst.
    split; [lia|]. left. tauto. }
  apply Z.leb_gt in E2.
  (* the first manufactured node, and its dead entry frequency *)
  set (node := if Z.ltb maxc 2 then maxc + 1 else 0) in *.
  set (mc' := if Z.ltb maxc 2 then maxc + 1 else maxc) in *.
  assert (Hdead : t_freq t node = 0).
  { unfold node. destruct (Z.ltb_spec maxc 2) as [Hm|Hm].
    - apply (io_gapz _ _ _ _ _ Hout). lia.
    - (* node 0: were 0 live, the live total would be >= 2 > hlen *)
      destruct (Z.eq_dec (t_freq t 0) 0) as [?|Hne]; [assumption|exfalso].
      assert (Hlvm : t_freq t maxc <> 0)
        by (destruct (io_live _ _ _ _ _ Hout); [lia | assumption]).
      assert (H0 : ind (live_b t maxc 0) = 1)
        by (rewrite (live_b_true t maxc 0) by lia; reflexivity).
      assert (HM : ind (live_b t maxc maxc) = 1)
        by (rewrite (live_b_true t maxc maxc) by lia; reflexivity).
      assert (Hge2 : 2 <= live_total t maxc elems).
      { unfold live_total.
        assert (Hnn : forall i, 0 <= i < 0 + Z.of_nat (Z.to_nat elems) ->
                      0 <= (fun s => ind (live_b t maxc s)) i)
          by (intros i _; apply ind_0_1).
        assert (Hp0 : 0 <= 0 < 0 + Z.of_nat (Z.to_nat elems))
          by (rewrite Z2Nat.id by lia; lia).
        assert (Hq0 : 0 <= maxc < 0 + Z.of_nat (Z.to_nat elems))
          by (rewrite Z2Nat.id by lia; lia).
        pose proof (wsum_two_points (fun s => ind (live_b t maxc s))
                      0 (Z.to_nat elems) 0 maxc Hnn Hp0 Hq0
                      ltac:(lia)) as HW.
        cbn beta in HW.
        lia. }
      rewrite <- (io_total _ _ _ _ _ Hout) in Hge2. lia. }
  destruct (Z.leb 2 (hlen + 1)) eqn:E3.
  { (* one trip: hlen = 1 *)
    apply Z.leb_le in E3.
    inversion E; subst.
    assert (Hh1 : hlen = 1) by lia.
    split.
    { unfold mc'. destruct (Z.ltb_spec maxc 2); lia. }
    right. left.
    exists node.
    split; [exact Hh1|].
    split; [reflexivity|].
    split; [exact Hdead|].
    split.
    { unfold node, mc'. destruct (Z.ltb_spec maxc 2); lia. }
    split.
    { unfold node. destruct (Z.ltb_spec maxc 2); lia. }
    split; [reflexivity|].
    destruct stree as [st|]; reflexivity. }
  apply Z.leb_gt in E3.
  assert (Hh0' : hlen = 0) by lia.
  subst hlen.
  (* the entry state has NO live symbol: maxc = -1 *)
  assert (Hmm1 : maxc = -1).
  { destruct (Z.eq_dec maxc (-1)) as [->|Hne]; [reflexivity|exfalso].
    assert (Hlv : t_freq t maxc <> 0)
      by (destruct (io_live _ _ _ _ _ Hout); [lia | assumption]).
    assert (HM : ind (live_b t maxc maxc) = 1)
      by (rewrite (live_b_true t maxc maxc) by lia; reflexivity).
    assert (Hge1 : 1 <= live_total t maxc elems).
    { unfold live_total.
      assert (Hnn : forall i, 0 <= i < 0 + Z.of_nat (Z.to_nat elems) ->
                    0 <= (fun s => ind (live_b t maxc s)) i)
        by (intros i _; apply ind_0_1).
      assert (Hq0 : 0 <= maxc < 0 + Z.of_nat (Z.to_nat elems))
        by (rewrite Z2Nat.id by lia; lia).
      pose proof (wsum_one_point (fun s => ind (live_b t maxc s))
                    0 (Z.to_nat elems) maxc Hnn Hq0) as HW.
      cbn beta in HW.
      lia. }
    rewrite <- (io_total _ _ _ _ _ Hout) in Hge1. lia. }
  subst maxc.
  assert (En : node = 0) by reflexivity.
  assert (Emc : mc' = 0) by reflexivity.
  rewrite En, Emc in E.
  (* second trip: the remaining test is closed *)
  destruct (Z.leb 2 (0 + 1 + 1)) eqn:E4; [|discriminate E4].
  inversion E; subst.
  split; [lia|].
  right. right.
  assert (Hd1 : t_freq t 1 = 0)
    by (apply (io_gapz _ _ _ _ _ Hout); lia).
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact Hdead|].
  split; [exact Hd1|].
  split; [reflexivity|].
  split.
  { rewrite u64_sub_l. f_equal. ring. }
  destruct stree as [st|]; [|reflexivity].
  rewrite u64_sub_l. reflexivity.
Qed.

Set Printing All.
Set Printing Fully Qualified.
Set Printing Depth 10000000000.
Set Printing Width 2000.
Print Assumptions wsum_by_value.
Print Assumptions bt_force2_full.
Unset Printing All.
