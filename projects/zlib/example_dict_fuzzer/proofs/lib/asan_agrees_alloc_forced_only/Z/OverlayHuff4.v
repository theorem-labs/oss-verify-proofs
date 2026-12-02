(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import Wf_nat.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma fib_nat_step n : fib_nat (S (S n)) = fib_nat (S n) + fib_nat n.
Proof. reflexivity. Qed.
Lemma fib_nat_nonneg n : 0 <= fib_nat n.
Proof. induction n as [n IH] using lt_wf_ind. destruct n as [|[|n]]; [cbn; lia|cbn; lia|]. rewrite fib_nat_step. pose proof (IH n ltac:(lia)). pose proof (IH (S n) ltac:(lia)). lia. Qed.
Lemma fib_step d : 0 <= d -> fib (d + 2) = fib (d + 1) + fib d.
Proof. intros. unfold fib. replace (Z.to_nat (d + 2)) with (S (S (Z.to_nat d))) by lia. replace (Z.to_nat (d + 1)) with (S (Z.to_nat d)) by lia. apply fib_nat_step. Qed.
Lemma fib_nonneg d : 0 <= fib d. Proof. unfold fib. apply fib_nat_nonneg. Qed.

Lemma fib_1 : fib 1 = 1. Proof. reflexivity. Qed.
Lemma fib_2 : fib 2 = 1. Proof. reflexivity. Qed.

Section GTree.
Variable g : gtree.
Hypothesis G : gtree_ok g.

Notation lo := (g_lo g).
Notation hi := (g_hi g).
Notation par := (g_par g).
Notation leaf := (g_leaf g).
Notation wt := (g_wt g).
Notation ext := (g_ext g).
Notation depth := (g_depth g).
Notation leaves := (leaves g).
Let allpos_in := allpos_in g G. Let nonroot_in := nonroot_in g G. Let leaves_in := leaves_in g G.
Let depth_step := depth_step g G. Let wt_nonneg := wt_nonneg g G.
Let depth_nonneg := depth_nonneg g G. Let depth_root := depth_root g G. Let lohi := lohi g G.
Let root_internal := root_internal g G. Let ext_mono := ext_mono g G. Let leaves_nodup := leaves_nodup g.

Lemma leaf_below x : lo <= x <= hi -> exists l, lo <= l <= hi /\ leaf l = true /\ depth x <= depth l.
Proof.
  intros Hx. remember (Z.to_nat (hi - x)) as n eqn:E. revert x Hx E.
  induction n as [n IH] using lt_wf_ind; intros x Hx E.
  destruct (leaf x) eqn:L; [exists x; repeat split; auto; lia|].
  destruct (go_two g G x Hx L) as (a & b & NE & Ha & Hb & Pa & Pb & _).
  pose proof (go_par_lt g G a Ha). pose proof (depth_step a Ha). rewrite Pa in H0.
  destruct (IH (Z.to_nat (hi - a)) ltac:(lia) a ltac:(lia) eq_refl) as (l & Hl & Ll & Dl).
  exists l. repeat split; auto; lia.
Qed.

Definition Dmax : Z := lmax (fun i => depth i) leaves.

Lemma Dmax_ge i : lo <= i <= hi -> leaf i = true -> depth i <= Dmax.
Proof. intros. unfold Dmax. apply (lmax_ge (fun i => depth i)). apply leaves_in. auto. Qed.
Lemma Dmax_nonneg : 0 <= Dmax.
Proof. unfold Dmax. apply lmax_nonneg. intros x Hx. apply leaves_in in Hx. apply depth_nonneg. tauto. Qed.

Lemma depth_code_ok : code_ok Dmax (fun i => depth i) leaves.
Proof.
  split.
  - intros x Hx. apply leaves_in in Hx. split; [apply depth_nonneg; tauto|apply Dmax_ge; tauto].
  - unfold ksum. rewrite (kraft_eq g G Dmax); [lia|]. intros; apply Dmax_ge; auto.
Qed.

Theorem mono a b : lo <= a <= hi -> leaf a = true -> lo <= b <= hi -> leaf b = true ->
  wt a < wt b -> depth b <= depth a.
Proof.
  intros Ha La Hb Lb W. destruct (Z_le_gt_dec (depth b) (depth a)) as [|GT]; [assumption|exfalso].
  assert (NE : a <> b) by (intros ->; lia).
  assert (Ia : In a leaves) by (apply leaves_in; auto). assert (Ib : In b leaves) by (apply leaves_in; auto).
  pose proof depth_code_ok as [R KS].
  set (sg := upd (upd (fun i => depth i) a (depth b)) b (depth a)).
  pose proof (optimal g G Dmax Dmax_nonneg sg) as OPT.
  assert (OK : code_ok Dmax sg leaves).
  { split.
    - intros x Hx. unfold sg, upd. destruct (x =? b); [apply R; auto|]. destruct (x =? a); [apply R; auto|]. apply R; auto.
    - unfold sg. rewrite ksum_upd; [|apply leaves_nodup|exact Ib]. rewrite ksum_upd; [|apply leaves_nodup|exact Ia].
      unfold upd. replace (b =? a) with false by (symmetry; apply Z.eqb_neq; auto). lia. }
  specialize (OPT OK). unfold sg in OPT.
  rewrite csum_upd in OPT; [|apply leaves_nodup|exact Ib]. rewrite csum_upd in OPT; [|apply leaves_nodup|exact Ia].
  unfold upd in OPT. replace (b =? a) with false in OPT by (symmetry; apply Z.eqb_neq; auto).
  unfold csum in OPT. nia.
Qed.

Theorem depth_spread m c : lo <= m <= hi -> leaf m = true ->
  (forall x, lo <= x <= hi -> leaf x = true -> wt m <= wt x) ->
  lo <= c <= hi -> leaf c = true -> depth c <= depth m + 1.
Proof.
  intros Hm Lm MIN Hc Lc.
  destruct (Z_le_gt_dec (depth c) (depth m + 1)) as [|GT]; [assumption|exfalso].

  assert (NN : leaves <> []) by (intros E; assert (I : In c leaves) by (apply leaves_in; auto); rewrite E in I; exact I).
  destruct (lmax_in (fun i => depth i) leaves NN ltac:(intros x Hx; apply leaves_in in Hx; apply depth_nonneg; tauto)) as (cs & Ics & Dcs).
  apply leaves_in in Ics. destruct Ics as [Hcs Lcs]. fold Dmax in Dcs.
  pose proof (Dmax_ge c Hc Lc). pose proof (Dmax_ge m Hm Lm).
  assert (Hcs' : lo < cs <= hi) by (destruct (Z.eq_dec cs lo) as [->|]; [rewrite root_internal in Lcs; discriminate|lia]).
  destruct (sibling g G cs Hcs') as (ss & Hss & NEs & Pss & ONLY & _ & Wp).
  assert (Dss : depth ss = Dmax) by (rewrite depth_step, Pss, <- depth_step, Dcs by auto; reflexivity).
  assert (Lss : leaf ss = true).
  { destruct (leaf ss) eqn:L; [reflexivity|exfalso].
    destruct (go_two g G ss ltac:(unfold g_pos; lia) L) as (u & v & _ & Hu & _ & Pu & _ & _).
    pose proof (depth_step u Hu). rewrite Pu, Dss in H1.
    pose proof (go_par_lt g G u Hu).
    destruct (leaf_below u ltac:(lia)) as (l & Hl & Ll & Dl). pose proof (Dmax_ge l Hl Ll). lia. }
  assert (NEm1 : m <> cs) by (intros ->; lia). assert (NEm2 : m <> ss) by (intros ->; lia).
  assert (Im : In m leaves) by (apply leaves_in; auto).
  assert (Ics : In cs leaves) by (apply leaves_in; auto). assert (Iss : In ss leaves) by (apply leaves_in; split; [lia|exact Lss]).
  pose proof depth_code_ok as [R KS].
  set (sg := upd (upd (upd (fun i => depth i) cs (depth m + 1)) m (depth m + 1)) ss (Dmax - 1)).
  pose proof (optimal g G Dmax Dmax_nonneg sg) as OPT.
  pose proof (depth_nonneg m Hm) as Dm0.
  assert (OK : code_ok Dmax sg leaves).
  { split.
    - intros x Hx. unfold sg, upd. destruct (x =? ss); [lia|]. destruct (x =? m); [lia|]. destruct (x =? cs); [lia|]. apply R; auto.
    - unfold sg. rewrite ksum_upd; [|apply leaves_nodup|exact Iss]. rewrite ksum_upd; [|apply leaves_nodup|exact Im]. rewrite ksum_upd; [|apply leaves_nodup|exact Ics].
      unfold upd.
      replace (m =? cs) with false by (symmetry; apply Z.eqb_neq; auto).
      replace (ss =? m) with false by (symmetry; apply Z.eqb_neq; auto).
      replace (ss =? cs) with false by (symmetry; apply Z.eqb_neq; auto).
      rewrite Dcs, Dss.
      replace (Dmax - (Dmax - 1)) with (Z.succ (Dmax - Dmax)) by lia. rewrite Z.pow_succ_r by lia.
      replace (Dmax - depth m) with (Z.succ (Dmax - (depth m + 1))) by lia. rewrite Z.pow_succ_r by lia.
      lia. }
  specialize (OPT OK). unfold sg in OPT.
  rewrite csum_upd in OPT; [|apply leaves_nodup|exact Iss]. rewrite csum_upd in OPT; [|apply leaves_nodup|exact Im]. rewrite csum_upd in OPT; [|apply leaves_nodup|exact Ics].
  unfold upd in OPT.
  replace (m =? cs) with false in OPT by (symmetry; apply Z.eqb_neq; auto).
  replace (ss =? m) with false in OPT by (symmetry; apply Z.eqb_neq; auto).
  replace (ss =? cs) with false in OPT by (symmetry; apply Z.eqb_neq; auto).
  rewrite Dcs, Dss in OPT. unfold csum in OPT.
  pose proof (MIN cs Hcs Lcs). pose proof (go_wt_leaf g G ss ltac:(unfold g_pos; lia) Lss). pose proof (wt_nonneg m Hm).
  nia.
Qed.

Lemma sib_ge_children a s c : lo < a <= hi -> lo < s <= hi -> s <> a -> par s = par a ->
  lo < c <= hi -> par c = a -> wt c <= wt s.
Proof.
  intros Ha Hs NE Ps Hc Pc.
  assert (c <> s) by (intros ->; pose proof (go_par_lt g G a Ha); rewrite Pc in Ps; lia).
  pose proof (go_ext_par g G c Hc ltac:(rewrite Pc; lia)) as E1. rewrite Pc in E1.
  assert (ext c <> ext s) by (intros E; apply H; apply (go_ext_inj g G); auto).
  destruct (go_ext_sib g G a s Ha Hs ltac:(auto) ltac:(auto)) as [E|E]; apply ext_mono; auto; lia.
Qed.

Lemma fib_inv x s : lo < x <= hi -> lo < s <= hi -> s <> x -> par s = par x ->
  fib (depth x + 1) * wt x + fib (depth x) * wt s <= g_W g.
Proof.
  intros Hx. remember (Z.to_nat (x - lo)) as n eqn:E. revert x Hx E s.
  induction n as [n IH] using lt_wf_ind; intros x Hx E s Hs NE Ps.
  pose proof (go_par_lt g G x Hx) as P. rewrite (depth_step x Hx).
  destruct (sibling g G x Hx) as (s' & Hs' & NEs' & Ps' & ONLY & _ & Wp).
  assert (s' = s) by (destruct (ONLY s Hs Ps) as [->| ->]; [congruence|reflexivity]). subst s'.
  destruct (Z.eq_dec (par x) lo) as [R|NR].
  -
    rewrite R in Wp. rewrite R. rewrite depth_root. replace (1 + 0 + 1) with 2 by lia. replace (1 + 0) with 1 by lia.
    rewrite fib_1, fib_2. unfold g_W. lia.
  -
    destruct (sibling g G (par x) ltac:(lia)) as (t & Ht & NEt & Pt & _ & _ & _).
    pose proof (IH (Z.to_nat (par x - lo)) ltac:(lia) (par x) ltac:(lia) eq_refl t Ht NEt Pt) as IHp.
    pose proof (sib_ge_children (par x) t x ltac:(lia) Ht NEt Pt Hx eq_refl) as TX.
    pose proof (depth_nonneg (par x) ltac:(lia)) as D0.
    rewrite Wp in IHp.
    replace (1 + depth (par x) + 1) with (depth (par x) + 2) by lia. replace (1 + depth (par x)) with (depth (par x) + 1) by lia.
    rewrite fib_step by lia.
    pose proof (fib_nonneg (depth (par x))). pose proof (fib_nonneg (depth (par x) + 1)).
    pose proof (wt_nonneg x ltac:(lia)). pose proof (wt_nonneg s ltac:(lia)). nia.
Qed.

Theorem fib_bound x : lo <= x <= hi -> fib (depth x + 1) * wt x <= g_W g.
Proof.
  intros Hx. destruct (Z.eq_dec x lo) as [->|NE].
  - rewrite depth_root. replace (0 + 1) with 1 by lia. rewrite fib_1. unfold g_W. lia.
  - destruct (sibling g G x ltac:(lia)) as (s & Hs & NEs & Ps & _).
    pose proof (fib_inv x s ltac:(lia) Hs NEs Ps). pose proof (fib_nonneg (depth x)). pose proof (wt_nonneg s ltac:(lia)). nia.
Qed.

End GTree.
