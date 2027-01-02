(*                         (B2, the rows of S5's overlay LP at lit_bufsize 128..1024): tree facts every row family
   needs, for a code tree with S5's [tree_facts] at max length 15.
   - [hb_wt_pos]: every node weighs at least 1;
   - [hb_leaf_fib]: a leaf at depth d >= 1 has fib (d + 2) <= the total weight (the tight Huffman depth bound,
     from OverlayHuff4.fib_inv with the sibling's weight >= 1);
   - [hb_depth_le]: total weight < fib (LL + 3) puts every leaf at depth <= LL;
   - [hb_len_depth] / [hb_len_le] / [hb_len_cap]: then a used code's length is its leaf's depth, lies in 1..LL, and
     W c * fib (len c + 1) <= the total weight;
   - [hb_kraft_codes]: [zt_kraft] read as a sum over the used codes.
   NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff2
  OverlayHuff3 OverlayHuff4 OverlayTF OverlayTrees.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section GW.
Variable g : gtree.
Hypothesis GO : gtree_ok g.

Lemma hb_wt_pos i : g_lo g <= i <= g_hi g -> 1 <= g_wt g i.
Proof.
  intros Hi. remember (Z.to_nat (g_hi g - i)) as n eqn:E. revert i Hi E.
  induction n as [n IH] using lt_wf_ind; intros i Hi E.
  destruct (g_leaf g i) eqn:L.
  - exact (go_wt_leaf g GO i Hi L).
  - destruct (go_two g GO i Hi L) as (a & b & NE & Ha & Hb & Pa & Pb & _).
    pose proof (go_par_lt g GO a Ha). pose proof (go_par_lt g GO b Hb).
    rewrite (go_wt_sum g GO i a b Hi L Ha Hb NE Pa Pb).
    assert (1 <= g_wt g a) by (apply (IH (Z.to_nat (g_hi g - a))); lia).
    assert (1 <= g_wt g b) by (apply (IH (Z.to_nat (g_hi g - b))); lia). lia.
Qed.

Lemma hb_leaf_fib i : g_lo g < i <= g_hi g -> g_leaf g i = true -> fib (g_depth g i + 2) <= g_W g.
Proof.
  intros Hi L. destruct (sibling g GO i Hi) as (s & Hs & NEs & Ps & _).
  pose proof (fib_inv g GO i s Hi Hs NEs Ps) as F.
  pose proof (go_wt_leaf g GO i ltac:(unfold g_pos; lia) L) as W1.
  pose proof (hb_wt_pos s ltac:(lia)) as W2.
  pose proof (depth_nonneg g GO i ltac:(lia)) as D0.
  rewrite (fib_step (g_depth g i) D0).
  pose proof (fib_nonneg (g_depth g i)). pose proof (fib_nonneg (g_depth g i + 1)). nia.
Qed.

Lemma hb_depth_le LL : 0 <= LL -> g_W g < fib (LL + 3) ->
  forall i, g_pos g i -> g_leaf g i = true -> g_depth g i <= LL.
Proof using g GO.
  intros HL HW i Pi Li. unfold g_pos in Pi.
  destruct (Z.eq_dec i (g_lo g)) as [->|NE].
  - rewrite (depth_root g GO). lia.
  - pose proof (hb_leaf_fib i ltac:(lia) Li) as F.
    destruct (Z_le_gt_dec (g_depth g i) LL); [assumption|exfalso].
    pose proof (fib_mono (LL + 3) (g_depth g i + 2) ltac:(lia)). lia.
Qed.

End GW.

Section TZ.
Variable z : ztree.
Variable E : Z.
Variable F : Z -> Z.
Variable Fl : list Z.
Hypothesis TF : tree_facts z E 15 F Fl.
Variable LL : Z.
Hypothesis HLL : 1 <= LL <= 15.
Hypothesis HW : g_W (zt_g z) < fib (LL + 3).

Let g := zt_g z.
Let W := ffreq F Fl.
Let GO : gtree_ok g := G z E 15 F Fl TF.
Let ZOK : ztree_ok z := tf_ok z E 15 F Fl TF.

Lemma hb_noovf : forall i, g_pos g i -> g_leaf g i = true -> g_depth g i <= zt_ML z.
Proof.
  intros i Pi Li. rewrite (tf_ML z E 15 F Fl TF). pose proof (hb_depth_le g GO LL ltac:(lia) HW i Pi Li). lia.
Qed.

Lemma hb_len_depth c : 0 <= c < E -> W c <> 0 -> zt_len z c = g_depth g (tpos z c).
Proof.
  intros Hc Wc. destruct (tpos_spec z E 15 F Fl TF c Hc Wc) as (P & L & C).
  apply (zo_len_noovf z ZOK hb_noovf c (tpos z c)). unfold zt_is_leaf_of. auto.
Qed.

Lemma hb_len_le c : 0 <= c < E -> W c <> 0 -> 1 <= zt_len z c <= LL.
Proof.
  intros Hc Wc. pose proof (tlen_used z E 15 F Fl TF c Hc Wc) as U.
  destruct (tpos_spec z E 15 F Fl TF c Hc Wc) as (P & L & C).
  rewrite (hb_len_depth c Hc Wc). rewrite (hb_len_depth c Hc Wc) in U.
  pose proof (hb_depth_le g GO LL ltac:(lia) HW (tpos z c) P L). lia.
Qed.

Lemma hb_len_cap c : 0 <= c < E -> W c <> 0 -> W c * fib (zt_len z c + 1) <= g_W g.
Proof.
  intros Hc Wc. destruct (tpos_spec z E 15 F Fl TF c Hc Wc) as (P & L & C).
  pose proof (fib_bound g GO (tpos z c) P) as FB.
  destruct (leaf_W z E 15 F Fl TF (tpos z c) P L) as [_ Wt]. rewrite C in Wt.
  rewrite (hb_len_depth c Hc Wc). unfold W. rewrite <- Wt. fold g. lia.
Qed.

(** Kraft over the used codes *)
Lemma hb_lsum_zsum_swap (H : Z -> Z -> Z) (L : list Z) lo n :
  lsum (fun i => zsum (H i) lo n) L = zsum (fun t => lsum (fun i => H i t) L) lo n.
Proof.
  induction L as [|x L IH]; cbn [lsum].
  - symmetry. apply zsum_0. intros; reflexivity.
  - rewrite IH, <- zsum_add. reflexivity.
Qed.

Lemma hb_hist_leaves (f : Z -> Z) b :
  g_hist g f b = lsum (fun i => if f i =? b then 1 else 0) (leaves g).
Proof.
  unfold g_hist, leaves, allpos, npos. rewrite lsum_filter, lsum_zsum.
  apply zsum_ext. intros i _. unfold zind. destruct (g_leaf g i); cbn; [destruct (f i =? b); reflexivity|reflexivity].
Qed.

Lemma hb_kraft_leaves : zt_kraft z ->
  lsum (fun i => 2 ^ (15 - zt_len z (g_code g i))) (leaves g) = 2 ^ 15.
Proof.
  intros K. unfold zt_kraft, kraftZ in K. rewrite (tf_ML z E 15 F Fl TF) in K. fold g in K.
  rewrite <- K. clear K.
  rewrite (zsum_ext _ (fun b => lsum (fun i => (if zt_len z (g_code g i) =? b then 1 else 0) * 2 ^ (15 - b)) (leaves g))).
  2:{ intros b _. rewrite hb_hist_leaves. rewrite (Z.mul_comm _ (2 ^ (15 - b))), <- lsum_scale.
      apply lsum_ext. intros i _. lia. }
  rewrite <- hb_lsum_zsum_swap. apply lsum_ext. intros i Ii.
  apply (leaves_in g GO) in Ii. destruct Ii as [Pi Li].
  pose proof (zo_len_used z ZOK (g_code g i) i ltac:(unfold zt_is_leaf_of; auto)) as R.
  rewrite (tf_ML z E 15 F Fl TF) in R.
  set (v := zt_len z (g_code g i)) in *. clearbody v.
  rewrite (zsum_single _ 1 (Z.to_nat 15) v) by
    (try lia; intros b _ Nb; replace (v =? b) with false by (symmetry; apply Z.eqb_neq; lia); lia).
  rewrite Z.eqb_refl. lia.
Qed.

End TZ.
