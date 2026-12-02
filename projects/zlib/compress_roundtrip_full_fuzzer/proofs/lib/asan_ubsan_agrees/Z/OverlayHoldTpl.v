(*                         (B2b): the template rows of S5's overlay LP hold at slack rho = p_rnum / p_rden >= 1.
   For the bit-length tree (tree_facts zB 19 7 BC bforced) and any template tau (lengths 1..20, Kraft at 2^20):
     B = sum BC x * BD x  <=  sum BC x * (tau x + 1) + 2 * (tmax tau + 1),
   by Huffman optimality (OverlayHuffOpt) when the tree has no leaf deeper than 7, and by the overflow bound
   (OverlayHuffOvf: repaired cost <= H + W) when it has one.  NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff2
  OverlayTF OverlayLP OverlayBlock OverlayRows OverlayFacts OverlayTrees OverlayRowsOk OverlayHuffOpt OverlayHuffOvf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section BlTpl.
Variable z : ztree.
Variables (F : Z -> Z) (Fl : list Z).
Hypothesis TF : tree_facts z 19 7 F Fl.
Variable tau : Z -> Z.
Variable tm : Z.
Hypothesis Tb : forall x, 0 <= x < 19 -> 1 <= tau x <= 20 /\ tau x <= tm.
Hypothesis Tk : zsum (fun x => 2 ^ (20 - tau x)) 0 19 <= 2 ^ 20.

Lemma ffreq_cases x : 0 <= x < 19 ->
  (In x Fl /\ ffreq F Fl x = 1 /\ F x = 0) \/ (~ In x Fl /\ ffreq F Fl x = F x).
Proof.
  intros Hx. unfold ffreq. destruct (existsb (Z.eqb x) Fl) eqn:X.
  - left. apply existsb_In in X. destruct (tFl z 19 7 F Fl TF) as (_ & _ & C). destruct (C x X) as (_ & _ & F0). auto.
  - right. split; [|reflexivity]. intros I. apply existsb_In in I. congruence.
Qed.

Lemma F_nonneg x : 0 <= x < 19 -> 0 <= F x.
Proof.
  intros Hx. pose proof (W_nonneg z 19 7 F Fl TF x Hx) as W. destruct (ffreq_cases x Hx) as [(_ & _ & E)|(_ & E)]; lia.
Qed.

Lemma reindex19 (h : Z -> Z) :
  zsum (fun c => if ffreq F Fl c =? 0 then 0 else h c) 0 19 = lsum (fun i => h (g_code (zt_g z) i)) (leaves (zt_g z)).
Proof. pose proof (reindex z 19 7 F Fl TF h) as R. change (Z.to_nat 19) with 19%nat in R. exact R. Qed.

Lemma leaf_code i : In i (leaves (zt_g z)) ->
  0 <= g_code (zt_g z) i < 19 /\ g_wt (zt_g z) i = ffreq F Fl (g_code (zt_g z) i).
Proof. intros Ii. apply (leaves_in _ (GOK z F Fl TF)) in Ii. destruct Ii as [Pi Li]. exact (leaf_W z 19 7 F Fl TF i Pi Li). Qed.

Lemma cost_len_le :
  zsum (fun x => F x * zt_len z x) 0 19 <= lsum (fun i => g_wt (zt_g z) i * zt_len z (g_code (zt_g z) i)) (leaves (zt_g z)).
Proof.
  rewrite <- (lsum_ext (fun i => ffreq F Fl (g_code (zt_g z) i) * zt_len z (g_code (zt_g z) i))).
  2:{ intros i Ii. destruct (leaf_code i Ii) as [_ W]. rewrite W. reflexivity. }
  rewrite <- (reindex19 (fun c => ffreq F Fl c * zt_len z c)).
  apply zsum_mono. intros x Hx. cbn [Z.of_nat] in Hx. cbv beta.
  destruct (Z.eqb_spec (ffreq F Fl x) 0) as [E|E]; cbv iota.
  - destruct (ffreq_cases x ltac:(lia)) as [(_ & W & _)|(_ & W)]; [lia|]. rewrite <- W, E. lia.
  - pose proof (tlen_used z 19 7 F Fl TF x ltac:(lia) E).
    destruct (ffreq_cases x ltac:(lia)) as [(_ & W & F0)|(_ & W)]; rewrite W; [rewrite F0|]; nia.
Qed.

Lemma cost_depth1 :
  lsum (fun i => g_wt (zt_g z) i * zt_len z (g_code (zt_g z) i)) (leaves (zt_g z))
  <= lsum (fun i => g_wt (zt_g z) i * (g_depth (zt_g z) i + 1)) (leaves (zt_g z)).
Proof.
  destruct (existsb (fun i => 7 <? g_depth (zt_g z) i) (leaves (zt_g z))) eqn:X.
  - apply existsb_exists in X. destruct X as (i & Ii & Di). apply Z.ltb_lt in Di.
    apply (leaves_in _ (GOK z F Fl TF)) in Ii. destruct Ii as [Pi Li].
    apply (ovf_cost z F Fl TF). exists i. split; [exact Pi|]. split; [exact Li|exact Di].
  - assert (NO : forall i, g_pos (zt_g z) i -> g_leaf (zt_g z) i = true -> g_depth (zt_g z) i <= zt_ML z).
    { intros i Pi Li. rewrite (ML7 z F Fl TF). destruct (Z.leb_spec (g_depth (zt_g z) i) 7) as [D|D]; [exact D|].
      exfalso. apply not_true_iff_false in X. apply X. apply existsb_exists. exists i. split.
      - apply (leaves_in _ (GOK z F Fl TF)). split; [exact Pi|exact Li].
      - apply Z.ltb_lt. exact D. }
    apply lsum_le. intros i Ii. pose proof (WNN z F Fl TF i Ii).
    apply (leaves_in _ (GOK z F Fl TF)) in Ii. destruct Ii as [Pi Li].
    rewrite (zo_len_noovf z (ZOK z F Fl TF) NO (g_code (zt_g z) i) i) by (unfold zt_is_leaf_of; auto). nia.
Qed.

Lemma cost_tau :
  lsum (fun i => g_wt (zt_g z) i * g_depth (zt_g z) i) (leaves (zt_g z))
  <= zsum (fun c => if ffreq F Fl c =? 0 then 0 else ffreq F Fl c * tau c) 0 19.
Proof.
  rewrite (reindex19 (fun c => ffreq F Fl c * tau c)).
  rewrite (lsum_ext (fun i => ffreq F Fl (g_code (zt_g z) i) * tau (g_code (zt_g z) i))
                    (fun i => g_wt (zt_g z) i * tau (g_code (zt_g z) i)))
    by (intros i Ii; destruct (leaf_code i Ii) as [_ W]; rewrite W; reflexivity).
  apply (huff_opt (zt_g z) (GOK z F Fl TF) 20 (fun i => tau (g_code (zt_g z) i))).
  - intros x Ix. destruct (leaf_code x Ix) as [C _]. destruct (Tb _ C). lia.
  - rewrite <- (reindex19 (fun c => 2 ^ (20 - tau c))). eapply Z.le_trans; [|exact Tk].
    apply zsum_mono. intros c Hc. cbv beta. destruct (ffreq F Fl c =? 0); cbv iota; [apply Z.pow_nonneg; lia|lia].
Qed.

Lemma sum_wt : lsum (fun i => g_wt (zt_g z) i) (leaves (zt_g z)) = zsum (ffreq F Fl) 0 19.
Proof.
  pose proof (sumW z 19 7 F Fl TF) as S. change (Z.to_nat 19) with 19%nat in S. rewrite S.
  rewrite (W_leaves _ (GOK z F Fl TF)). apply lsum_ext. intros; reflexivity.
Qed.

Theorem bl_tpl_bound :
  zsum (fun x => F x * zt_len z x) 0 19 <= zsum (fun x => F x * (tau x + 1)) 0 19 + 2 * (tm + 1).
Proof using z F Fl TF tau tm Tb Tk.
  pose proof cost_len_le as A. pose proof cost_depth1 as B. pose proof cost_tau as C. pose proof sum_wt as D.
  rewrite (lsum_ext (fun i => g_wt (zt_g z) i * (g_depth (zt_g z) i + 1))
                    (fun i => g_wt (zt_g z) i * g_depth (zt_g z) i + g_wt (zt_g z) i)) in B by (intros; ring).
  pose proof (lsum_add (fun i => g_wt (zt_g z) i * g_depth (zt_g z) i) (fun i => g_wt (zt_g z) i) (leaves (zt_g z))) as LA.
  cbv beta in LA. rewrite LA in B.
  (* the forced codes: at most 2, each costing tau + 1 <= tm + 1 *)
  assert (E : zsum (fun c => if ffreq F Fl c =? 0 then 0 else ffreq F Fl c * tau c) 0 19 + zsum (ffreq F Fl) 0 19
              = zsum (fun x => F x * (tau x + 1)) 0 19
                + zsum (fun c => if existsb (Z.eqb c) Fl then tau c + 1 else 0) 0 19).
  { rewrite <- !zsum_add. apply zsum_ext. intros c Hc. cbn [Z.of_nat] in Hc. cbv beta.
    destruct (ffreq_cases c ltac:(lia)) as [(I & W & F0)|(NI & W)].
    - rewrite W, F0. replace (existsb (Z.eqb c) Fl) with true by (symmetry; apply existsb_In; exact I).
      cbn [Z.eqb]. lia.
    - rewrite W. replace (existsb (Z.eqb c) Fl) with false.
      + destruct (Z.eqb_spec (F c) 0) as [Z0|Z0]; cbv iota; [rewrite Z0|]; lia.
      + symmetry. apply not_true_iff_false. intros X. apply existsb_In in X. contradiction. }
  destruct (tFl z 19 7 F Fl TF) as (L2 & ND & FF).
  assert (G : zsum (fun c => if existsb (Z.eqb c) Fl then tau c + 1 else 0) 0 19 <= 2 * (tm + 1)).
  { rewrite <- lsum_zsum.
    rewrite (lsum_support (fun c => tau c + 1) (rangeZ 0 19) Fl (rangeZ_nodup 0 19) ND)
      by (intros x Hx; apply rangeZ_in; destruct (FF x Hx); lia).
    assert (lsum (fun c => tau c + 1) Fl <= lsum (fun _ => tm + 1) Fl).
    { apply lsum_le. intros x Hx. destruct (FF x Hx). destruct (Tb x ltac:(lia)). lia. }
    rewrite (lsum_ext (fun _ => tm + 1) (fun _ => (tm + 1) * 1)) in H by (intros; lia).
    rewrite lsum_scale, lsum_const1 in H. destruct (Tb 0 ltac:(lia)). nia. }
  lia.
Qed.

End BlTpl.

(** ** the template rows *)
Lemma nth_le_tmax (tau : list Z) (k : nat) : nth k tau 0 <= tmax tau.
Proof.
  unfold tmax. revert k. induction tau as [|x r IH]; intros k; cbn [fold_right].
  - destruct k; cbn; lia.
  - destruct k as [|k]; cbn [nth]; [lia|]. specialize (IH k). lia.
Qed.

Lemma oeval_OBC (b : oblock) (f : Z -> Z) (L : list Z) :
  oeval b (map (fun x => (OBC x, f x)) L) = lsum (fun x => f x * ob_BC b x) L.
Proof. induction L as [|x r IH]; cbn [map oeval oval lsum]; [reflexivity|]. rewrite IH. unfold vBC. reflexivity. Qed.

Section Tpl.
Variable b : oblock.
Variable lbs : Z.
Hypothesis OK : oblock_ok b lbs.
Variable prm : oprm.
Hypothesis Pr : 1 <= p_rden prm <= p_rnum prm.

Theorem tpl_row_ok (tau : list Z) : tpl_okb tau = true -> oholds b (row_tpl prm tau).
Proof.
  intros T. unfold tpl_okb, KT in T. apply andb_true_iff in T as [T1 T2]. apply Z.leb_le in T2.
  rewrite forallb_forall in T1.
  set (t := fun x => nth (Z.to_nat x) tau 0).
  assert (Tb : forall x, 0 <= x < 19 -> 1 <= t x <= 20 /\ t x <= tmax tau).
  { intros x Hx. specialize (T1 x ltac:(apply zrange_in; lia)). apply andb_true_iff in T1 as [A B].
    apply Z.leb_le in A. apply Z.leb_le in B. unfold t. pose proof (nth_le_tmax tau (Z.to_nat x)). lia. }
  destruct (ok_TB b lbs OK) as (zB & TF & _ & EB).
  pose proof (bl_tpl_bound zB (ob_BC b) (ob_bforced b) TF t (tmax tau) Tb T2) as BB.
  unfold oholds, row_tpl, mk. cbn [oeval oval]. rewrite oeval_OBC, lsum_zrange.
  assert (VB : vB b = zsum (fun x => ob_BC b x * zt_len zB x) 0 19).
  { unfold vB. apply zsum_ext. intros x Hx. cbn [Z.of_nat] in Hx. rewrite EB by lia. reflexivity. }
  rewrite VB.
  rewrite (zsum_ext (fun x => - (p_rden prm * nth (Z.to_nat x) tau 0 + p_rnum prm) * ob_BC b x)
                    (fun x => (- p_rden prm) * (ob_BC b x * t x) + (- p_rnum prm) * ob_BC b x))
    by (intros; unfold t; ring).
  rewrite zsum_add, !zsum_scale.
  rewrite (zsum_ext (fun x => ob_BC b x * (t x + 1)) (fun x => ob_BC b x * t x + ob_BC b x)) in BB by (intros; ring).
  rewrite zsum_add in BB.
  assert (S0 : 0 <= zsum (ob_BC b) 0 19)
    by (apply zsum_nonneg; intros x Hx; cbn [Z.of_nat] in Hx; exact (BC_nonneg b lbs OK x ltac:(lia))).
  assert (TM : 1 <= tmax tau) by (destruct (Tb 0 ltac:(lia)); lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ (p_rden prm) ltac:(lia) BB) as M1.
  pose proof (Z.mul_nonneg_nonneg (p_rnum prm - p_rden prm) (zsum (ob_BC b) 0 19) ltac:(lia) S0) as M2.
  nia.
Qed.

Theorem tpl_rows_ok (T : list (list Z)) : forallb tpl_okb T = true -> Forall (oholds b) (map (row_tpl prm) T).
Proof.
  intros H. rewrite forallb_forall in H. apply Forall_forall. intros r Ir. apply in_map_iff in Ir.
  destruct Ir as (tau & <- & It). exact (tpl_row_ok tau (H tau It)).
Qed.

End Tpl.
