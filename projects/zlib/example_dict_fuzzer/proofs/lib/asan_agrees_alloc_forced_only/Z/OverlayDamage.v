(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff4.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayTF.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayTrees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma lsum_zsum_swap : forall (F : Z -> Z -> Z) (L : list Z) lo n,
  lsum (fun i => zsum (F i) lo n) L = zsum (fun t => lsum (fun i => F i t) L) lo n.
Proof.
  intros F L lo n. induction L as [|x L IH]; cbn [lsum].
  - symmetry. apply zsum_0. intros; reflexivity.
  - rewrite IH, <- zsum_add. reflexivity.
Qed.

Lemma zsum_thresh : forall a T, 0 <= a <= T -> zsum (fun t => zind (t <=? a)) 1 (Z.to_nat T) = a.
Proof.
  intros a T Ha. replace (Z.to_nat T) with (Z.to_nat a + Z.to_nat (T - a))%nat by lia.
  rewrite zsum_split. rewrite (zsum_ext _ (fun _ => 1)), zsum_const1 by (intros t Ht; replace (t <=? a) with true by (symmetry; apply Z.leb_le; lia); reflexivity).
  rewrite zsum_0 by (intros t Ht; replace (t <=? a) with false by (symmetry; apply Z.leb_gt; lia); reflexivity). lia.
Qed.

Lemma zsum_above : forall c m, 0 <= c -> 0 <= m -> zsum (fun r => zind (c <? r)) 1 (Z.to_nat m) = m - Z.min m c.
Proof.
  intros c m Hc Hm. destruct (Z_lt_le_dec c m) as [A|A].
  - replace (Z.to_nat m) with (Z.to_nat c + Z.to_nat (m - c))%nat by lia. rewrite zsum_split.
    rewrite zsum_0 by (intros r Hr; replace (c <? r) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite (zsum_ext _ (fun _ => 1)), zsum_const1 by (intros r Hr; replace (c <? r) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity). lia.
  - rewrite zsum_0 by (intros r Hr; replace (c <? r) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity). lia.
Qed.

Definition cnt (P : Z -> bool) (L : list Z) : Z := lsum (fun i => zind (P i)) L.

Lemma cnt_nonneg : forall P L, 0 <= cnt P L.
Proof. intros. unfold cnt. apply lsum_nonneg. intros; apply (proj1 (zind_le1 _)). Qed.

Lemma cnt_le_length : forall P L, cnt P L <= Z.of_nat (length L).
Proof. intros P L. unfold cnt. induction L; cbn [lsum length]; [lia|]. pose proof (zind_le1 (P a)). lia. Qed.

Lemma cnt_mono : forall (P Q : Z -> bool) L, (forall i, In i L -> P i = true -> Q i = true) -> cnt P L <= cnt Q L.
Proof.
  intros P Q L H. unfold cnt. apply lsum_le. intros i Hi. destruct (P i) eqn:E; [rewrite (H i Hi E); cbn; lia | pose proof (zind_le1 (Q i)); cbn; lia].
Qed.

Lemma cnt_ext : forall (P Q : Z -> bool) L, (forall i, In i L -> P i = Q i) -> cnt P L = cnt Q L.
Proof. intros. unfold cnt. apply lsum_ext. intros. rewrite H by assumption. reflexivity. Qed.

Lemma cnt_split : forall (P Q : Z -> bool) L, cnt P L = cnt (fun i => P i && Q i) L + cnt (fun i => P i && negb (Q i)) L.
Proof. intros. unfold cnt. rewrite <- lsum_add. apply lsum_ext. intros. destruct (P x), (Q x); reflexivity. Qed.

Lemma cnt_true : forall L, cnt (fun _ => true) L = Z.of_nat (length L).
Proof. intros. unfold cnt. cbn [zind]. induction L; cbn [lsum length]; lia. Qed.

Lemma cnt_pigeon : forall (P Q : Z -> bool) L, cnt Q L < cnt P L -> exists i, In i L /\ P i = true /\ Q i = false.
Proof.
  intros P Q L. unfold cnt. induction L as [|x L IH]; cbn [lsum]; [lia|]. intros H.
  destruct (P x) eqn:Px; destruct (Q x) eqn:Qx; cbn [zind] in H.
  - destruct (IH ltac:(lia)) as (i & Hi & A & B). exists i. split; [right; exact Hi | auto].
  - exists x. split; [left; reflexivity | auto].
  - destruct (IH ltac:(lia)) as (i & Hi & A & B). exists i. split; [right; exact Hi | auto].
  - destruct (IH ltac:(lia)) as (i & Hi & A & B). exists i. split; [right; exact Hi | auto].
Qed.

Lemma cnt_nested : forall (P Q : Z -> bool) L,
  (forall i j, In i L -> In j L -> P i = true -> Q i = false -> Q j = true -> P j = true) ->
  cnt (fun i => P i && Q i) L = Z.min (cnt P L) (cnt Q L).
Proof.
  intros P Q L H.
  destruct (forallb (fun i => implb (P i) (Q i)) L) eqn:FA.
  -
    assert (PQ : forall i, In i L -> P i = true -> Q i = true).
    { intros i Hi Pi. rewrite forallb_forall in FA. specialize (FA i Hi). rewrite Pi in FA. exact FA. }
    rewrite (cnt_ext (fun i => P i && Q i) P) by (intros i Hi; destruct (P i) eqn:E; [rewrite (PQ i Hi E); reflexivity | reflexivity]).
    pose proof (cnt_mono P Q L PQ). lia.
  -
    assert (EX : exists i0, In i0 L /\ P i0 = true /\ Q i0 = false).
    { clear - FA. induction L as [|x L IH]; cbn [forallb] in FA; [discriminate|].
      destruct (P x) eqn:Px; destruct (Q x) eqn:Qx; cbn [implb andb] in FA.
      - destruct (IH FA) as (i & Hi & A & B). exists i. split; [right; exact Hi | auto].
      - exists x. split; [left; reflexivity | auto].
      - destruct (IH FA) as (i & Hi & A & B). exists i. split; [right; exact Hi | auto].
      - destruct (IH FA) as (i & Hi & A & B). exists i. split; [right; exact Hi | auto]. }
    destruct EX as (i0 & Hi0 & P0 & Q0).
    assert (QP : forall j, In j L -> Q j = true -> P j = true) by (intros j Hj Qj; exact (H i0 j Hi0 Hj P0 Q0 Qj)).
    rewrite (cnt_ext (fun i => P i && Q i) Q) by (intros i Hi; destruct (Q i) eqn:E; [rewrite (QP i Hi E); reflexivity | destruct (P i); reflexivity]).
    pose proof (cnt_mono Q P L QP). lia.
Qed.

Lemma zsum_prefix : forall (p : Z -> bool) T, 0 <= T ->
  (forall t t', 1 <= t -> t <= t' -> t' <= T -> p t' = true -> p t = true) ->
  let c := zsum (fun t => zind (p t)) 1 (Z.to_nat T) in
  0 <= c <= T /\ (1 <= c -> p c = true) /\ (1 <= T -> p 1 = true -> 1 <= c).
Proof.
  intros p T HT. remember (Z.to_nat T) as m eqn:Em.
  assert (ET : T = Z.of_nat m) by lia. subst T. clear HT Em.
  induction m as [|m IH]; intros Hanti; cbv zeta.
  - cbn [zsum]. lia.
  - rewrite zsum_snoc.
    specialize (IH ltac:(intros t t' A B C D; apply (Hanti t t'); lia || assumption)). cbv zeta in IH.
    destruct IH as (A & B & C).
    replace (1 + Z.of_nat m) with (Z.of_nat (S m)) by lia.
    destruct (p (Z.of_nat (S m))) eqn:PT; cbn [zind].
    + assert (ALL : forall t, 1 <= t <= Z.of_nat (S m) -> p t = true) by (intros t Ht; apply (Hanti t (Z.of_nat (S m))); lia || exact PT).
      assert (E : zsum (fun t => zind (p t)) 1 m = Z.of_nat m).
      { rewrite (zsum_ext _ (fun _ => 1)), zsum_const1; [reflexivity|]. intros t Ht. rewrite ALL by lia. reflexivity. }
      rewrite E. split; [lia|]. split; [intros _; replace (Z.of_nat m + 1) with (Z.of_nat (S m)) by lia; exact PT | intros; lia].
    + rewrite Z.add_0_r. split; [lia|]. split; [exact B|]. intros H1 P1.
      destruct m as [|m']; [change (Z.of_nat 1) with 1 in PT; congruence|]. apply C; [lia | exact P1].
Qed.

Lemma zsum_sub : forall f g lo n, zsum f lo n - zsum g lo n = zsum (fun i => f i - g i) lo n.
Proof. intros. induction n; cbn [zsum]; lia. Qed.

Lemma zsum_scale_r : forall c f lo n, zsum (fun i => f i * c) lo n = zsum f lo n * c.
Proof. intros. rewrite (zsum_ext _ (fun i => c * f i)) by (intros; lia). rewrite zsum_scale. lia. Qed.

Lemma zsum_extend : forall f m n, 0 <= m <= n ->
  zsum f 1 (Z.to_nat m) = zsum (fun r => zind (r <=? m) * f r) 1 (Z.to_nat n).
Proof.
  intros f m n H. replace (Z.to_nat n) with (Z.to_nat m + Z.to_nat (n - m))%nat by lia. rewrite zsum_split.
  rewrite (zsum_0 _ (1 + Z.of_nat (Z.to_nat m))) by (intros r Hr; replace (r <=? m) with false by (symmetry; apply Z.leb_gt; lia); reflexivity).
  rewrite (zsum_ext f (fun r => zind (r <=? m) * f r) 1 (Z.to_nat m)) by (intros r Hr; replace (r <=? m) with true by (symmetry; apply Z.leb_le; lia); cbn [zind]; lia). lia.
Qed.

Definition Lc : Z := 254074700880.
Definition qtab (x : Z) : Z :=
  nth (Z.to_nat x) [254074700880; 254074700880; 127037350440; 84691566960; 50814940176; 31759337610; 19544207760;
                   12098795280; 7472785320; 4619540016; 2854771920; 1764407645; 1090449360] 0.

Lemma qtab_ok : forall x, 1 <= x <= 12 -> fib (x + 1) * qtab x = Lc /\ 0 <= qtab x.
Proof.
  intros x Hx.
  assert (H : forallb (fun x => (fib (x + 1) * qtab x =? Lc) && (0 <=? qtab x)) (map Z.of_nat (seq 1 12)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H x ltac:(apply in_map_iff; exists (Z.to_nat x); split; [lia | apply in_seq; lia])).
  apply Bool.andb_true_iff in H. destruct H as [A B]. apply Z.eqb_eq in A. apply Z.leb_le in B. auto.
Qed.

Lemma Lc_pos : 0 < Lc. Proof. reflexivity. Qed.

Definition hget (h : list Z) (b : Z) : Z := if (1 <=? b) && (b <=? 12) then nth (Z.to_nat (b - 1)) h 0 else 0.

Definition capf (hf : Z -> Z) : hist :=
  fun b => if b <? 1 then 0 else if b <? 7 then hf b else if b =? 7 then zsum hf 7 6 else 0.

Definition cumf (hf : Z -> Z) (u : Z) : Z := zsum hf 1 (Z.to_nat (u - 1)).
Definition rk (c : Z -> Z) (r : Z) : Z := zsum (fun u => zind (c u <? r)) 1 12.

Definition pval (hf : Z -> Z) : Z :=
  let n := zsum hf 1 12 in
  let cd := cumf hf in
  let cl := cumf (repair 7 (capf hf)) in
  zsum (fun r => Z.max 0 (rk cl r - rk cd r) * qtab (rk cd r)) 1 (Z.to_nat n).

Definition pval_fast (h : list Z) : Z :=
  let hf := hget h in
  let n := zsum hf 1 12 in
  let lam := map (repair 7 (capf hf)) (map Z.of_nat (seq 1 12)) in
  let cdl := map (cumf hf) (map Z.of_nat (seq 1 12)) in
  let cll := map (cumf (hget lam)) (map Z.of_nat (seq 1 12)) in
  let rkd := map (rk (hget cdl)) (map Z.of_nat (seq 1 (Z.to_nat n))) in
  let rkl := map (rk (hget cll)) (map Z.of_nat (seq 1 (Z.to_nat n))) in
  zsum (fun r => let dd := nth (Z.to_nat (r - 1)) rkd 0 in Z.max 0 (nth (Z.to_nat (r - 1)) rkl 0 - dd) * qtab dd) 1 (Z.to_nat n).
Definition ptest (rnum rden : Z) (h : list Z) : bool := rden * pval_fast h <=? rnum * Lc.

Fixpoint penum (lev : nat) (b krem nrem : Z) (acc : list Z) (test : list Z -> bool) : bool :=
  match lev with
  | O => if krem =? 0 then test (rev acc) else true
  | S lev' => let unit := 2 ^ (12 - b) in
      if nrem * unit <? krem then true
      else forallb (fun hb => penum lev' (b + 1) (krem - hb * unit) (nrem - hb) (hb :: acc) test)
                   (map Z.of_nat (seq 0 (S (Z.to_nat (Z.min nrem (krem / unit))))))
  end.

Definition dmg_cert (K rnum rden : Z) : bool :=
  (0 <=? rnum) && (1 <=? rden) && penum 12 1 4096 K [] (ptest rnum rden).

Lemma dmg_cert_pos K rnum rden : dmg_cert K rnum rden = true -> 0 <= rnum /\ 1 <= rden.
Proof. unfold dmg_cert. rewrite !Bool.andb_true_iff, Z.leb_le, Z.leb_le. tauto. Qed.

Fixpoint kr (b : Z) (hs : list Z) : Z :=
  match hs with [] => 0 | x :: r => x * 2 ^ (12 - b) + kr (b + 1) r end.

Lemma kr_nonneg : forall hs b, Forall (fun x => 0 <= x) hs -> 0 <= kr b hs.
Proof.
  induction hs as [|x hs IH]; intros b F; cbn [kr]; [lia|]. inversion F; subst.
  pose proof (IH (b + 1) ltac:(assumption)). pose proof (Z.pow_nonneg 2 (12 - b) ltac:(lia)). nia.
Qed.

Lemma kr_le : forall hs b, Forall (fun x => 0 <= x) hs -> b + Z.of_nat (length hs) <= 13 -> kr b hs <= lsum (fun x => x) hs * 2 ^ (12 - b).
Proof.
  induction hs as [|x hs IH]; intros b F Hb; cbn [kr lsum length] in *; [lia|]. inversion F; subst.
  specialize (IH (b + 1) ltac:(assumption) ltac:(lia)).
  assert (P : 2 ^ (12 - (b + 1)) <= 2 ^ (12 - b)) by (apply Z.pow_le_mono_r; lia).
  pose proof (lsum_nonneg (fun x => x) hs ltac:(intros y Hy; cbv beta; eapply (Forall_forall (fun x => 0 <= x) hs); eassumption)).
  pose proof (Z.pow_nonneg 2 (12 - (b + 1)) ltac:(lia)). nia.
Qed.

Lemma penum_sound : forall hs lev b krem nrem acc test,
  penum lev b krem nrem acc test = true -> length hs = lev -> Forall (fun x => 0 <= x) hs -> 1 <= b -> b + Z.of_nat lev <= 13 ->
  kr b hs = krem -> lsum (fun x => x) hs <= nrem -> test (rev acc ++ hs) = true.
Proof.
  induction hs as [|x hs IH]; intros lev b krem nrem acc test E Hlen F Hb Hlev K S; cbn [length] in Hlen; subst lev.
  - cbn [penum kr] in E, K. subst krem. rewrite Z.eqb_refl in E. rewrite app_nil_r. exact E.
  - cbn [penum] in E. cbn [kr] in K. cbn [lsum] in S. apply Forall_cons_iff in F. destruct F as [Fx Fhs].
    pose proof (kr_nonneg hs (b + 1) ltac:(assumption)) as K0.
    pose proof (lsum_nonneg (fun x => x) hs ltac:(intros y Hy; cbv beta; eapply (Forall_forall (fun x => 0 <= x) hs); eassumption)) as S0.
    pose proof (kr_le hs (b + 1) ltac:(assumption) ltac:(lia)) as KL.
    assert (U : 0 < 2 ^ (12 - b)) by (apply Z.pow_pos_nonneg; lia).
    assert (P : 2 ^ (12 - (b + 1)) <= 2 ^ (12 - b)) by (apply Z.pow_le_mono_r; lia).
    replace (nrem * 2 ^ (12 - b) <? krem) with false in E by (symmetry; apply Z.ltb_ge; nia).
    rewrite forallb_forall in E.
    assert (Xle : x <= krem / 2 ^ (12 - b)) by (apply Z.div_le_lower_bound; [lia | nia]).
    specialize (E x ltac:(apply in_map_iff; exists (Z.to_nat x); split; [lia|]; apply in_seq; lia)).
    replace (rev acc ++ x :: hs) with (rev (x :: acc) ++ hs) by (cbn [rev]; rewrite <- app_assoc; reflexivity).
    apply (IH (length hs) (b + 1) (krem - x * 2 ^ (12 - b)) (nrem - x) (x :: acc) test E eq_refl ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

Lemma dmg_cert_sound : forall K rnum rden h, dmg_cert K rnum rden = true ->
  length h = 12%nat -> Forall (fun x => 0 <= x) h -> kr 1 h = 4096 -> lsum (fun x => x) h <= K ->
  rden * pval_fast h <= rnum * Lc.
Proof.
  intros K rnum rden h C Hl F HK HS. unfold dmg_cert in C. rewrite !Bool.andb_true_iff in C. destruct C as [[_ _] C].
  pose proof (penum_sound h 12 1 4096 K [] (ptest rnum rden) C Hl F ltac:(lia) ltac:(lia) HK HS) as T.
  cbn [rev app] in T. unfold ptest in T. apply Z.leb_le in T. exact T.
Qed.

Lemma hget_map : forall (f : Z -> Z) n b, 1 <= b <= Z.of_nat n -> (n <= 12)%nat -> hget (map f (map Z.of_nat (seq 1 n))) b = f b.
Proof.
  intros f n b Hb Hn. unfold hget. replace ((1 <=? b) && (b <=? 12)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.leb_le]; lia).
  rewrite map_map. apply nth_error_nth.
  rewrite nth_error_map, (nth_error_seq 1 n (Z.to_nat (b - 1))). replace (Z.to_nat (b - 1) <? n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. f_equal. f_equal. lia.
Qed.

Lemma cumf_ext : forall f f' u, 1 <= u <= 13 -> (forall b, 1 <= b <= 12 -> f b = f' b) -> cumf f u = cumf f' u.
Proof. intros. unfold cumf. apply zsum_ext. intros. apply H0. lia. Qed.

Lemma rk_ext : forall c c' r, (forall u, 1 <= u <= 12 -> c u = c' u) -> rk c r = rk c' r.
Proof. intros. unfold rk. apply zsum_ext. intros. rewrite H by lia. reflexivity. Qed.

Lemma capf_ext : forall f f' b, (forall x, 1 <= x <= 12 -> f x = f' x) -> capf f b = capf f' b.
Proof.
  intros f f' b H. unfold capf. destruct (Z.ltb_spec b 1); [reflexivity|]. destruct (Z.ltb_spec b 7); [apply H; lia|].
  destruct (Z.eqb_spec b 7); [|reflexivity]. apply zsum_ext. intros; apply H; lia.
Qed.

Lemma d_rep_find_ext : forall n (h h' : hist) b, (forall x, h x = h' x) -> rep_find n h b = rep_find n h' b.
Proof. induction n as [|n IH]; intros h h' b E; cbn [rep_find]; [reflexivity|]. rewrite E. destruct (h' b =? 0); [apply IH; exact E | reflexivity]. Qed.

Lemma d_rep_iter_ext : forall n ML (h h' : hist), (forall x, h x = h' x) -> forall x, rep_iter n ML h x = rep_iter n ML h' x.
Proof.
  induction n as [|n IH]; intros ML h h' E x; cbn [rep_iter]; [apply E|].
  apply IH. intros y. unfold rep_step. rewrite (d_rep_find_ext _ h h') by exact E. rewrite !E. reflexivity.
Qed.

Lemma d_repair_ext : forall ML (h h' : hist), (forall x, h x = h' x) -> forall x, repair ML h x = repair ML h' x.
Proof.
  intros ML h h' E x. unfold repair, kraftZ. rewrite (zsum_ext (fun b => h b * 2 ^ (ML - b)) (fun b => h' b * 2 ^ (ML - b))) by (intros; rewrite E; reflexivity).
  apply d_rep_iter_ext. exact E.
Qed.

Lemma pval_ext : forall f f', (forall b, 1 <= b <= 12 -> f b = f' b) -> pval f = pval f'.
Proof.
  intros f f' E. unfold pval.
  rewrite (zsum_ext f f' 1 12) by (intros; apply E; lia).
  apply zsum_ext. intros r Hr.
  assert (RD : rk (cumf f) r = rk (cumf f') r) by (apply rk_ext; intros; apply cumf_ext; [lia | exact E]).
  assert (RL : rk (cumf (repair 7 (capf f))) r = rk (cumf (repair 7 (capf f'))) r).
  { apply rk_ext. intros u Hu. apply cumf_ext; [lia|]. intros b Hb. apply d_repair_ext. intros x. apply capf_ext. exact E. }
  rewrite RD, RL. reflexivity.
Qed.

Lemma hget_nonneg_sum : forall h, Forall (fun x => 0 <= x) h -> forall b, 0 <= hget h b.
Proof.
  intros h F b. unfold hget. destruct (_ && _); [|lia]. destruct (nth_in_or_default (Z.to_nat (b - 1)) h 0) as [I| ->]; [|lia].
  eapply (Forall_forall (fun x => 0 <= x) h); eassumption.
Qed.

Lemma pval_fast_eq : forall h, Forall (fun x => 0 <= x) h -> pval_fast h = pval (hget h).
Proof.
  intros h F. unfold pval_fast, pval.
  set (hf := hget h). set (n := zsum hf 1 12).
  assert (N0 : 0 <= n) by (subst n; apply zsum_nonneg; intros; apply hget_nonneg_sum; exact F).
  set (lam := map (repair 7 (capf hf)) (map Z.of_nat (seq 1 12))).
  set (cdl := map (cumf hf) (map Z.of_nat (seq 1 12))). set (cll := map (cumf (hget lam)) (map Z.of_nat (seq 1 12))).
  assert (CD : forall r, rk (hget cdl) r = rk (cumf hf) r).
  { intros r. apply rk_ext. intros u Hu. subst cdl. apply hget_map; lia. }
  assert (CL : forall r, rk (hget cll) r = rk (cumf (repair 7 (capf hf))) r).
  { intros r. apply rk_ext. intros u Hu. subst cll. rewrite hget_map by lia. apply cumf_ext; [lia|]. intros b Hb. subst lam. apply hget_map; lia. }
  apply zsum_ext. intros r Hr. cbv zeta.
  assert (NTH : forall (g : Z -> Z), nth (Z.to_nat (r - 1)) (map g (map Z.of_nat (seq 1 (Z.to_nat n)))) 0 = g r).
  { intros g. rewrite map_map. apply nth_error_nth.
    rewrite nth_error_map, (nth_error_seq 1 (Z.to_nat n) (Z.to_nat (r - 1))). replace (Z.to_nat (r - 1) <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. f_equal. f_equal. lia. }
  rewrite !NTH, CD, CL. reflexivity.
Qed.

Lemma lsum_seq : forall f n s, lsum f (map Z.of_nat (seq s n)) = zsum f (Z.of_nat s) n.
Proof.
  intros f. induction n as [|n IH]; intros s; [reflexivity|]. cbn [seq map lsum]. rewrite zsum_shift, IH. f_equal. f_equal. lia.
Qed.

Lemma kr_zsum : forall f n s, kr (Z.of_nat s) (map f (map Z.of_nat (seq s n))) = zsum (fun b => f b * 2 ^ (12 - b)) (Z.of_nat s) n.
Proof.
  intros f. induction n as [|n IH]; intros s; [reflexivity|]. cbn [seq map kr]. rewrite zsum_shift. f_equal.
  replace (Z.of_nat s + 1) with (Z.of_nat (S s)) by lia. apply IH.
Qed.

Lemma rep_find_le : forall n (h : hist) b, rep_find n h b <= b.
Proof. induction n as [|n IH]; intros h b; cbn [rep_find]; [lia|]. destruct (h b =? 0); [pose proof (IH h (b - 1)); lia | lia]. Qed.

Lemma d_rep_iter_above : forall n ML (h : hist) b, ML < b -> rep_iter n ML h b = h b.
Proof.
  induction n as [|n IH]; intros ML h b Hb; cbn [rep_iter]; [reflexivity|].
  rewrite IH by exact Hb. unfold rep_step. pose proof (rep_find_le (Z.to_nat ML) h (ML - 1)).
  replace (b =? rep_find (Z.to_nat ML) h (ML - 1)) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (b =? rep_find (Z.to_nat ML) h (ML - 1) + 1) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (b =? ML) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma d_repair_above : forall ML (h : hist) b, ML < b -> repair ML h b = h b.
Proof. intros. unfold repair. apply d_rep_iter_above. assumption. Qed.

Section Damage.
Variable L : list Z.
Variable w : Z -> Z.
Variable d : Z -> Z.
Variable l : Z -> Z.

Definition Wt : Z := lsum w L.
Definition nL : Z := Z.of_nat (length L).
Hypothesis Hw : forall i, In i L -> 1 <= w i.
Hypothesis Hd : forall i, In i L -> 1 <= d i <= 12.
Hypothesis Hl : forall i, In i L -> 1 <= l i <= 12.

Hypothesis Md : forall i j, In i L -> In j L -> w i < w j -> d j <= d i.
Hypothesis Ml : forall i j, In i L -> In j L -> w i < w j -> l j <= l i.

Hypothesis FIB : forall i, In i L -> w i * fib (d i + 1) <= Wt.

Definition mt (t : Z) : Z := cnt (fun i => t <=? w i) L.
Definition cv (v : Z -> Z) (u : Z) : Z := cnt (fun i => v i <? u) L.
Definition dv (v : Z -> Z) (r : Z) : Z := zsum (fun u => zind (cv v u <? r)) 1 12.
Definition Tr (r : Z) : Z := zsum (fun t => zind (r <=? mt t)) 1 (Z.to_nat Wt).

Lemma Wt_ge : forall i, In i L -> w i <= Wt.
Proof. intros i Hi. unfold Wt. apply lsum_ge_member; [| exact Hi]. intros j Hj. pose proof (Hw j Hj). lia. Qed.

Lemma Wt_nonneg : 0 <= Wt.
Proof. unfold Wt. apply lsum_nonneg. intros j Hj. pose proof (Hw j Hj). lia. Qed.

Lemma mt_range : forall t, 0 <= mt t <= nL.
Proof. intros. unfold mt, nL. split; [apply cnt_nonneg | apply cnt_le_length]. Qed.

Lemma cv_nonneg : forall v u, 0 <= cv v u.
Proof. intros. unfold cv. apply cnt_nonneg. Qed.

Lemma weighted_layers : forall v : Z -> Z,
  (forall i, In i L -> 1 <= v i <= 12) -> (forall i j, In i L -> In j L -> w i < w j -> v j <= v i) ->
  lsum (fun i => w i * v i) L = zsum (fun t => zsum (fun r => dv v r) 1 (Z.to_nat (mt t))) 1 (Z.to_nat Wt).
Proof.
  intros v Hv Mv.

  rewrite (lsum_ext (fun i => w i * v i) (fun i => zsum (fun t => zind (t <=? w i) * v i) 1 (Z.to_nat Wt)) L)
    by (intros i Hi; rewrite zsum_scale_r, zsum_thresh by (pose proof (Hw i Hi); pose proof (Wt_ge i Hi); lia); reflexivity).
  rewrite lsum_zsum_swap. apply zsum_ext. intros t Ht.

  rewrite (lsum_ext (fun i => zind (t <=? w i) * v i) (fun i => zsum (fun u => zind ((t <=? w i) && (u <=? v i))) 1 12) L).
  2:{ intros i Hi. rewrite <- (zsum_thresh (v i) 12) at 1 by (pose proof (Hv i Hi); lia). rewrite <- zsum_scale.
      apply zsum_ext. intros u Hu. destruct (t <=? w i), (u <=? v i); reflexivity. }
  rewrite lsum_zsum_swap.
  transitivity (zsum (fun u => mt t - Z.min (mt t) (cv v u)) 1 12).
  - apply zsum_ext. intros u Hu. change (lsum (fun i : Z => zind ((t <=? w i) && (u <=? v i))) L) with (cnt (fun i => (t <=? w i) && (u <=? v i)) L).
    unfold mt, cv. rewrite <- (cnt_nested (fun i => t <=? w i) (fun i => v i <? u) L).
    + rewrite (cnt_split (fun i => t <=? w i) (fun i => v i <? u) L).
      rewrite (cnt_ext (fun i => (t <=? w i) && negb (v i <? u)) (fun i => (t <=? w i) && (u <=? v i))); [lia|].
      intros i Hi. f_equal. destruct (Z.ltb_spec (v i) u); destruct (Z.leb_spec u (v i)); cbn; lia.
    +
      intros i j Hi Hj Pi Qi Qj. apply Z.leb_le in Pi. apply Z.ltb_ge in Qi. apply Z.ltb_lt in Qj. apply Z.leb_le.
      destruct (Z_lt_le_dec (w j) t) as [A|A]; [|exact A]. exfalso. pose proof (Mv j i Hj Hi ltac:(lia)). lia.
  - rewrite (zsum_ext (fun u => mt t - Z.min (mt t) (cv v u)) (fun u => zsum (fun r => zind (cv v u <? r)) 1 (Z.to_nat (mt t)))) by (intros u Hu; rewrite zsum_above by (pose proof (cv_nonneg v u); pose proof (mt_range t); lia); reflexivity).
    unfold dv. apply zsum_swap.
Qed.

Definition er (r : Z) : Z := dv l r - dv d r.

Lemma damage_ranks :
  lsum (fun i => w i * l i) L - lsum (fun i => w i * d i) L = zsum (fun r => er r * Tr r) 1 (Z.to_nat nL).
Proof.
  rewrite (weighted_layers l Hl Ml), (weighted_layers d Hd Md). rewrite zsum_sub.
  rewrite (zsum_ext _ (fun t => zsum (fun r => zind (r <=? mt t) * er r) 1 (Z.to_nat nL))).
  2:{ intros t Ht. rewrite zsum_sub. rewrite (zsum_ext (fun i => dv l i - dv d i) er) by (intros; unfold er; reflexivity). apply zsum_extend. apply mt_range. }
  rewrite zsum_swap. apply zsum_ext. intros r Hr. unfold Tr. rewrite zsum_scale_r. lia.
Qed.

Lemma dv_range : forall v r, 1 <= r -> (forall i, In i L -> 1 <= v i <= 12) -> 1 <= dv v r <= 12.
Proof.
  intros v r Hr Hv. unfold dv.
  assert (C1 : cv v 1 = 0).
  { unfold cv, cnt. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros i Hi. replace (v i <? 1) with false by (symmetry; apply Z.ltb_ge; pose proof (Hv i Hi); lia). reflexivity. }
  change 12%nat with (S 11). rewrite zsum_shift, C1. replace (0 <? r) with true by (symmetry; apply Z.ltb_lt; lia). cbn [zind].
  pose proof (zsum_nonneg (fun u => zind (cv v u <? r)) (1 + 1) 11 ltac:(intros; apply (proj1 (zind_le1 _)))).
  pose proof (zsum_mono (fun u => zind (cv v u <? r)) (fun _ => 1) (1 + 1) 11 ltac:(intros; apply (proj2 (zind_le1 _)))). rewrite zsum_const1 in H0. lia.
Qed.

Lemma Tr_nonneg : forall r, 0 <= Tr r.
Proof. intros. unfold Tr. apply zsum_nonneg. intros; apply (proj1 (zind_le1 _)). Qed.

Lemma Tr_fib : forall r, 1 <= r <= nL -> Tr r * fib (dv d r + 1) <= Wt.
Proof.
  intros r Hr. pose proof Wt_nonneg as W0.

  destruct (zsum_prefix (fun t => r <=? mt t) Wt W0) as (A & B & C).
  { intros t t' H1 H2 H3 P. apply Z.leb_le in P. apply Z.leb_le. pose proof (cnt_mono (fun i => t' <=? w i) (fun i => t <=? w i) L ltac:(intros i Hi X; apply Z.leb_le in X; apply Z.leb_le; lia)). unfold mt in *. lia. }
  fold (Tr r) in A, B, C.
  destruct (Z.eq_dec (Tr r) 0) as [Z0|NZ]; [rewrite Z0; lia|].
  specialize (B ltac:(lia)). apply Z.leb_le in B.

  destruct (zsum_prefix (fun u => cv d u <? r) 12 ltac:(lia)) as (A' & B' & C').
  { intros u u' H1 H2 H3 P. apply Z.ltb_lt in P. apply Z.ltb_lt. pose proof (cnt_mono (fun i => d i <? u) (fun i => d i <? u') L ltac:(intros i Hi X; apply Z.ltb_lt in X; apply Z.ltb_lt; lia)). unfold cv in *. lia. }
  replace (zsum (fun t : Z => zind (cv d t <? r)) 1 (Z.to_nat 12)) with (dv d r) in A', B', C' by reflexivity.
  pose proof (dv_range d r ltac:(lia) Hd) as DR. specialize (B' ltac:(lia)). apply Z.ltb_lt in B'.

  destruct (cnt_pigeon (fun i => Tr r <=? w i) (fun i => d i <? dv d r) L ltac:(unfold mt, cv in *; lia)) as (i & Hi & P & Q).
  apply Z.leb_le in P. apply Z.ltb_ge in Q.
  pose proof (FIB i Hi). pose proof (fib_mono (dv d r + 1) (d i + 1) ltac:(lia)). pose proof (fib_nonneg (dv d r + 1)). nia.
Qed.

Lemma step_rank : forall (q : Z -> Z) (Lc : Z) r, 1 <= r <= nL ->
  (forall x, 1 <= x <= 12 -> fib (x + 1) * q x = Lc /\ 0 <= q x) ->
  Lc * (er r * Tr r) <= Wt * (Z.max 0 (er r) * q (dv d r)).
Proof.
  intros q Lc r Hr Hq.
  pose proof (Tr_nonneg r) as T0. pose proof (Tr_fib r Hr) as TF.
  destruct (Hq (dv d r) (dv_range d r ltac:(lia) Hd)) as [E Q0]. rewrite <- E.
  assert (M0 : 0 <= Z.max 0 (er r) /\ er r <= Z.max 0 (er r)) by lia.
  pose proof (fib_nonneg (dv d r + 1)) as F0.
  generalize dependent TF. generalize dependent T0. generalize dependent Q0. generalize dependent M0. generalize dependent F0.
  generalize (Z.max 0 (er r)) as M. generalize (er r) as e. generalize (Tr r) as t1. generalize (fib (dv d r + 1)) as f1. generalize (q (dv d r)) as q1. generalize Wt as Wv.
  intros Wv q1 f1 t1 e M F0 M0 Q0 T0 TF.
  assert (H1 : e * t1 <= M * t1) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (FQ : 0 <= f1 * q1) by (apply Z.mul_nonneg_nonneg; lia).
  assert (H2 : f1 * q1 * (e * t1) <= f1 * q1 * (M * t1)) by (apply Z.mul_le_mono_nonneg_l; [exact FQ | exact H1]).
  assert (H3 : f1 * q1 * (M * t1) = (t1 * f1) * (M * q1)) by ring.
  assert (MQ : 0 <= M * q1) by (apply Z.mul_nonneg_nonneg; lia).
  assert (H4 : (t1 * f1) * (M * q1) <= Wv * (M * q1)) by (apply Z.mul_le_mono_nonneg_r; [exact MQ | exact TF]).
  lia.
Qed.

Theorem damage_bound : forall (q : Z -> Z) (Lc rnum rden : Z),
  0 < Lc -> (forall x, 1 <= x <= 12 -> fib (x + 1) * q x = Lc /\ 0 <= q x) -> 0 <= rnum -> 1 <= rden ->
  rden * zsum (fun r => Z.max 0 (er r) * q (dv d r)) 1 (Z.to_nat nL) <= rnum * Lc ->
  rden * lsum (fun i => w i * l i) L <= rden * lsum (fun i => w i * d i) L + rnum * Wt.
Proof.
  intros q Lc rnum rden HLc Hq Hrn Hrd CERT. pose proof Wt_nonneg as W0.
  pose proof damage_ranks as DR.
  assert (STEP : Lc * zsum (fun r => er r * Tr r) 1 (Z.to_nat nL) <= Wt * zsum (fun r => Z.max 0 (er r) * q (dv d r)) 1 (Z.to_nat nL)).
  { rewrite <- !zsum_scale. apply zsum_mono. intros r Hr. apply (step_rank q Lc r ltac:(lia) Hq). }
  revert DR STEP CERT W0 HLc Hrd Hrn.
  generalize (zsum (fun r => er r * Tr r) 1 (Z.to_nat nL)) as S1. generalize (zsum (fun r => Z.max 0 (er r) * q (dv d r)) 1 (Z.to_nat nL)) as S2.
  generalize (lsum (fun i => w i * l i) L) as A. generalize (lsum (fun i => w i * d i) L) as B. generalize Wt as Wv.
  intros Wv B A S2 S1 DR STEP CERT W0 HLc Hrd Hrn.
  assert (K1 : rden * (Lc * S1) <= rden * (Wv * S2)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (K2 : Wv * (rden * S2) <= Wv * (rnum * Lc)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (K3 : Lc * (rden * (A - B)) <= Lc * (rnum * Wv)).
  { rewrite DR. replace (Lc * (rden * S1)) with (rden * (Lc * S1)) by ring. replace (Lc * (rnum * Wv)) with (Wv * (rnum * Lc)) by ring.
    replace (rden * (Wv * S2)) with (Wv * (rden * S2)) in K1 by ring. lia. }
  apply Z.mul_le_mono_pos_l in K3; [lia | exact HLc].
Qed.

Definition hd (b : Z) : Z := cnt (fun i => d i =? b) L.

Lemma cv_cum : forall v u, (forall i, In i L -> 1 <= v i <= 12) -> 1 <= u <= 13 ->
  cv v u = zsum (fun b => cnt (fun i => v i =? b) L) 1 (Z.to_nat (u - 1)).
Proof.
  intros v u Hv Hu. unfold cv, cnt. rewrite <- lsum_zsum_swap. apply lsum_ext. intros i Hi. pose proof (Hv i Hi).
  destruct (Z.ltb_spec (v i) u).
  - rewrite (zsum_single (fun b => zind (v i =? b)) 1 (Z.to_nat (u - 1)) (v i)); [rewrite Z.eqb_refl; reflexivity | lia |].
    intros b Hb Nb. replace (v i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - symmetry. apply zsum_0. intros b Hb. replace (v i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma nL_hd : zsum hd 1 12 = nL.
Proof.
  pose proof (cv_cum d 13 Hd ltac:(lia)) as E. change (Z.to_nat (13 - 1)) with 12%nat in E. unfold hd. rewrite <- E.
  unfold cv, nL. rewrite <- cnt_true. apply cnt_ext. intros i Hi. apply Z.ltb_lt. pose proof (Hd i Hi). lia.
Qed.

Theorem damage_cert : forall K rnum rden, dmg_cert K rnum rden = true ->
  (forall i, In i L -> l i <= 7) ->
  (forall b, 1 <= b <= 7 -> cnt (fun i => l i =? b) L = repair 7 (capf hd) b) ->
  lsum (fun i => 2 ^ (12 - d i)) L = 2 ^ 12 -> nL <= K ->
  rden * lsum (fun i => w i * l i) L <= rden * lsum (fun i => w i * d i) L + rnum * Wt.
Proof.
  intros K rnum rden C Hl7 HIST KR HK. pose proof (dmg_cert_pos K rnum rden C) as [R0 R1].
  set (h := map hd (map Z.of_nat (seq 1 12))).
  assert (HH : forall b, 1 <= b <= 12 -> hget h b = hd b) by (intros b Hb; subst h; apply hget_map; lia).
  assert (F : Forall (fun x => 0 <= x) h).
  { subst h. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _). unfold hd. apply cnt_nonneg. }
  assert (KRh : kr 1 h = 4096).
  { subst h. change 1 with (Z.of_nat 1) at 1. rewrite kr_zsum. change (Z.of_nat 1) with 1.
    transitivity (lsum (fun i => 2 ^ (12 - d i)) L); [| rewrite KR; reflexivity].
    unfold hd, cnt. rewrite (zsum_ext _ (fun b => lsum (fun i => zind (d i =? b) * 2 ^ (12 - b)) L)) by (intros; rewrite Z.mul_comm, <- lsum_scale; apply lsum_ext; intros; lia).
    rewrite <- lsum_zsum_swap. apply lsum_ext. intros i Hi. pose proof (Hd i Hi).
    rewrite (zsum_single (fun b => zind (d i =? b) * 2 ^ (12 - b)) 1 12 (d i)); [rewrite Z.eqb_refl; cbn [zind]; lia | lia |].
    intros b Hb Nb. replace (d i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  assert (SUMh : lsum (fun x => x) h <= K).
  { subst h. rewrite lsum_map, lsum_seq. change (Z.of_nat 1) with 1. change (zsum (fun x : Z => hd x) 1 12) with (zsum hd 1 12). rewrite nL_hd. exact HK. }
  pose proof (dmg_cert_sound K rnum rden h C ltac:(subst h; rewrite !length_map, length_seq; reflexivity) F KRh SUMh) as CERT.
  rewrite (pval_fast_eq h F), (pval_ext (hget h) hd HH) in CERT.
  apply (damage_bound qtab Lc rnum rden Lc_pos qtab_ok R0 R1).

  unfold pval in CERT. rewrite nL_hd in CERT.
  rewrite (zsum_ext (fun r => Z.max 0 (rk (cumf (repair 7 (capf hd))) r - rk (cumf hd) r) * qtab (rk (cumf hd) r))
                    (fun r => Z.max 0 (er r) * qtab (dv d r))) in CERT; [exact CERT|].
  intros r Hr.
  assert (ED : rk (cumf hd) r = dv d r).
  { unfold rk, dv. apply zsum_ext. intros u Hu. unfold cumf, hd. rewrite <- (cv_cum d u Hd) by lia. reflexivity. }
  assert (EL : rk (cumf (repair 7 (capf hd))) r = dv l r).
  { unfold rk, dv. apply zsum_ext. intros u Hu. f_equal. f_equal. unfold cumf. rewrite (cv_cum l u Hl) by lia.
    apply zsum_ext. intros b Hb. destruct (Z_lt_le_dec 7 b) as [B7|B7].
    - rewrite d_repair_above by lia. unfold capf. replace (b <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (b <? 7) with false by (symmetry; apply Z.ltb_ge; lia). replace (b =? 7) with false by (symmetry; apply Z.eqb_neq; lia).
      unfold cnt. symmetry. etransitivity; [apply lsum_ext; intros i Hi; replace (l i =? b) with false by (symmetry; apply Z.eqb_neq; pose proof (Hl7 i Hi); lia); reflexivity | apply lsum_zero].
    - symmetry. apply HIST. lia. }
  rewrite ED, EL. unfold er. reflexivity.
Qed.

End Damage.

Section Tree.
Variable z : ztree.
Variable F : Z -> Z.
Variable Fl : list Z.
Hypothesis TF : tree_facts z 19 7 F Fl.
Local Notation g := (zt_g z).
Let GG : gtree_ok g := G z 19 7 F Fl TF.
Let ZOK : ztree_ok z := tf_ok z 19 7 F Fl TF.
Local Notation W := (ffreq F Fl).
Local Notation Lv := (leaves g).
Local Notation wt := (g_wt g).
Local Notation dp := (g_depth g).
Definition ln : Z -> Z := fun i => zt_len z (g_code g i).

Lemma ML7 : zt_ML z = 7. Proof. exact (tf_ML z 19 7 F Fl TF). Qed.

Lemma Lv_in : forall i, In i Lv <-> (g_lo g <= i <= g_hi g /\ g_leaf g i = true).
Proof. intros i. exact (leaves_in g GG i). Qed.

Lemma g_hist_cnt : forall (f : Z -> Z) b, g_hist g f b = cnt (fun i => f i =? b) Lv.
Proof.
  intros f b. unfold g_hist, cnt, leaves, allpos, npos. rewrite lsum_filter, lsum_zsum.
  apply zsum_ext. intros i Hi. destruct (g_leaf g i); reflexivity.
Qed.

Lemma code_sum : forall h : Z -> Z, zsum (fun x => W x * h x) 0 19 = lsum (fun i => wt i * h (g_code g i)) Lv.
Proof.
  intros h. transitivity (zsum (fun c => if W c =? 0 then 0 else W c * h c) 0 (Z.to_nat 19)).
  - apply zsum_ext. intros c Hc. destruct (Z.eqb_spec (W c) 0) as [E|N]; [rewrite E; lia | reflexivity].
  - rewrite (reindex z 19 7 F Fl TF (fun c => W c * h c)). apply lsum_ext. intros i Hi. apply Lv_in in Hi. destruct Hi as [P L].
    destruct (leaf_W z 19 7 F Fl TF i P L) as [_ E]. rewrite E. reflexivity.
Qed.

Theorem bl_damage_tree : forall K rnum rden, dmg_cert K rnum rden = true -> g_W g < fib 14 ->
  zsum (fun x => if W x =? 0 then 0 else 1) 0 19 <= K ->
  rden * zsum (fun x => W x * zt_len z x) 0 19 <= rden * zsum (fun x => W x * tdepth z x) 0 19 + rnum * g_W g.
Proof.
  intros K rnum rden C HW HK. pose proof (dmg_cert_pos K rnum rden C) as [R0 R1].
  rewrite (code_sum (zt_len z)), (code_sum (tdepth z)).
  rewrite (lsum_ext (fun i => wt i * tdepth z (g_code g i)) (fun i => wt i * dp i))
    by (intros i Hi; apply Lv_in in Hi; destruct Hi as [P L]; unfold tdepth; rewrite (tpos_of_leaf z 19 7 F Fl TF i P L); reflexivity).
  change (fun i : Z => wt i * zt_len z (g_code g i)) with (fun i => wt i * ln i).
  assert (WL : g_W g = Wt Lv wt) by (unfold Wt; apply (W_leaves g GG)). rewrite WL.
  assert (NK : nL Lv <= K).
  { unfold nL. rewrite <- HK. change 19%nat with (Z.to_nat 19). rewrite (reindex z 19 7 F Fl TF (fun _ => 1)). clear. induction (leaves g); cbn [lsum length]; lia. }

  assert (Hw : forall i, In i Lv -> 1 <= wt i) by (intros i Hi; apply Lv_in in Hi; destruct Hi as [P L]; exact (go_wt_leaf g GG i P L)).
  assert (D12 : forall i, In i Lv -> 1 <= dp i <= 12).
  { intros i Hi. apply Lv_in in Hi. destruct Hi as [P L]. split.
    - apply (depth_pos g GG). destruct (Z.eq_dec i (g_lo g)) as [->|N]; [rewrite (root_internal g GG) in L; discriminate | lia].
    - apply (depth_le_of_W z 19 7 F Fl TF 12); [exact HW | lia | exact P | exact L]. }
  assert (L7 : forall i, In i Lv -> 1 <= ln i <= 7).
  { intros i Hi. apply Lv_in in Hi. destruct Hi as [P L]. rewrite <- ML7. apply (zo_len_used z ZOK (g_code g i) i). split; [exact P | split; [exact L | reflexivity]]. }
  destruct (existsb (fun i => 7 <? dp i) Lv) eqn:OVF.
  -
    apply existsb_exists in OVF. destruct OVF as (i0 & Hi0 & D0). apply Z.ltb_lt in D0. apply Lv_in in Hi0. destruct Hi0 as [P0 L0].
    assert (OV : exists i, g_pos (zt_g z) i /\ g_leaf (zt_g z) i = true /\ zt_ML z < g_depth (zt_g z) i) by (exists i0; rewrite ML7; auto).
    refine (damage_cert Lv wt dp ln Hw D12 ltac:(intros i Hi; pose proof (L7 i Hi); lia) _ _ _ K rnum rden C _ _ _ NK).
    + intros i j Hi Hj Hij. apply Lv_in in Hi. apply Lv_in in Hj. destruct Hi as [Pi Li], Hj as [Pj Lj]. exact (mono g GG i j Pi Li Pj Lj Hij).
    + intros i j Hi Hj Hij. apply Lv_in in Hi. apply Lv_in in Hj. destruct Hi as [Pi Li], Hj as [Pj Lj]. exact (zo_len_rank z ZOK OV i j Pi Pj Li Lj Hij).
    + intros i Hi. apply Lv_in in Hi. destruct Hi as [Pi Li]. unfold Wt. rewrite <- (W_leaves g GG). pose proof (fib_bound g GG i Pi). lia.
    + intros i Hi. pose proof (L7 i Hi). lia.
    +
      intros b Hb. rewrite <- (g_hist_cnt ln b). unfold ln. rewrite (zo_len_hist z ZOK b) by (rewrite ML7; exact Hb). rewrite ML7.
      apply d_repair_ext. intros x. rewrite (g_hist_cnt (fun i => Z.min (g_depth g i) 7) x). unfold capf, hd.
      destruct (Z.ltb_spec x 1).
      { unfold cnt. etransitivity; [apply lsum_ext; intros i Hi; replace (Z.min (g_depth g i) 7 =? x) with false by (symmetry; apply Z.eqb_neq; pose proof (D12 i Hi); lia); reflexivity | apply lsum_zero]. }
      destruct (Z.ltb_spec x 7).
      { apply cnt_ext. intros i Hi. pose proof (D12 i Hi). destruct (Z.eqb_spec (Z.min (g_depth g i) 7) x), (Z.eqb_spec (g_depth g i) x); try reflexivity; lia. }
      destruct (Z.eqb_spec x 7).
      { subst x. pose proof (cv_cum Lv dp 13 D12 ltac:(lia)) as E13. pose proof (cv_cum Lv dp 7 D12 ltac:(lia)) as E7.
        change (Z.to_nat (13 - 1)) with (6 + 6)%nat in E13. rewrite zsum_split in E13. change (Z.to_nat (7 - 1)) with 6%nat in E7. change (1 + Z.of_nat 6) with 7 in E13.
        rewrite <- E7 in E13. unfold cv in E13, E7 |- *.
        assert (A : cnt (fun i => dp i <? 13) Lv = cnt (fun i => dp i <? 7) Lv + cnt (fun i => Z.min (g_depth g i) 7 =? 7) Lv); [| lia].
        rewrite (cnt_split (fun i => dp i <? 13) (fun i => dp i <? 7) Lv). f_equal; apply cnt_ext; intros i Hi; pose proof (D12 i Hi);
          destruct (Z.ltb_spec (g_depth g i) 13), (Z.ltb_spec (g_depth g i) 7); cbn [andb negb]; try lia;
          first [reflexivity | symmetry; apply Z.eqb_neq; lia | symmetry; apply Z.eqb_eq; lia]. }
      unfold cnt. etransitivity; [apply lsum_ext; intros i Hi; replace (Z.min (g_depth g i) 7 =? x) with false by (symmetry; apply Z.eqb_neq; pose proof (D12 i Hi); lia); reflexivity | apply lsum_zero].
    + exact (kraft_eq g GG 12 ltac:(intros i P L; apply (D12 i); apply Lv_in; auto)).
  -
    assert (NOV : forall j, g_pos g j -> g_leaf g j = true -> g_depth g j <= zt_ML z).
    { intros j Pj Lj. rewrite ML7. destruct (Z_lt_le_dec 7 (g_depth (zt_g z) j)) as [D7|D7]; [|exact D7]. exfalso.
      apply Bool.not_true_iff_false in OVF. apply OVF. apply existsb_exists. exists j. split; [apply Lv_in; auto | apply Z.ltb_lt; exact D7]. }
    assert (EQ : lsum (fun i => wt i * ln i) Lv = lsum (fun i => wt i * dp i) Lv).
    { apply lsum_ext. intros i Hi. unfold ln. apply Lv_in in Hi. destruct Hi as [P L].
      rewrite (zo_len_noovf z ZOK NOV (g_code g i) i); [reflexivity | split; [exact P | split; [exact L | reflexivity]]]. }
    rewrite EQ. pose proof (Wt_nonneg Lv wt Hw). nia.
Qed.
End Tree.

Theorem bl_damage (z : ztree) (F : Z -> Z) (Fl : list Z) (K rnum rden : Z) :
  tree_facts z 19 7 F Fl ->
  dmg_cert K rnum rden = true ->
  g_W (zt_g z) < fib 14 ->
  zsum (fun x => if ffreq F Fl x =? 0 then 0 else 1) 0 19 <= K ->
  rden * zsum (fun x => ffreq F Fl x * zt_len z x) 0 19
  <= rden * zsum (fun x => ffreq F Fl x * tdepth z x) 0 19 + rnum * g_W (zt_g z).
Proof. intros TF C HW HK. exact (bl_damage_tree z F Fl TF K rnum rden C HW HK). Qed.

Lemma dmg_cert_13 : dmg_cert 13 3 8 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.

Lemma dmg_cert_19 : dmg_cert 19 1 1 = true.
Proof. vm_cast_no_check (@eq_refl bool true). Qed.
