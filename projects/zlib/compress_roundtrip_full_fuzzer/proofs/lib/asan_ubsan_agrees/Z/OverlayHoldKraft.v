(*                         (B2b): rows_kraft of S5's overlay LP holds at every block with [oblock_ok] and a cap
   LL <= 14 with lbs + 1 < fib (LL + 3): the used literal / length codes, and the used distance codes (forced ones
   included), satisfy Kraft with equality at 2 ^ 15.  NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff2
  OverlayHuff4 OverlayTF OverlayLP OverlayBlock OverlayRows OverlayFacts OverlayTrees OverlayRowsOk
  OverlayHoldBase OverlayHoldGen OverlayHoldRows.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** Kraft over the used codes of a tree, as a sum over the code range *)
Lemma kraft_codes (z : ztree) E F Fl : tree_facts z E 15 F Fl -> zt_kraft z ->
  zsum (fun c => if ffreq F Fl c =? 0 then 0 else 2 ^ (15 - zt_len z c)) 0 (Z.to_nat E) = 2 ^ 15.
Proof.
  intros TF K. rewrite (reindex z E 15 F Fl TF (fun c => 2 ^ (15 - zt_len z c))).
  exact (hb_kraft_leaves z E F Fl TF K).
Qed.

Section Kraft.
Variable b : oblock.
Variable lbs : Z.
Hypothesis OK : oblock_ok b lbs.
Variable prm : oprm.
Hypothesis Plbs : p_lbs prm = lbs.
Hypothesis PLL : 1 <= p_LL prm <= 14 /\ lbs + 1 < fib (p_LL prm + 3).

Local Notation Ls := (lens prm).
Local Notation lenL := (ob_lenL b).
Local Notation lenD := (ob_lenD b).

Lemma lit_kraft : lsum (fun c => if usedL b c then 2 ^ (15 - lenL c) else 0) (zrange 0 286) = 2 ^ 15.
Proof.
  destruct (ok_TL b lbs OK) as (zL & TF & K & EL).
  rewrite <- (kraft_codes zL 286 (fL b) [] TF K). rewrite lsum_zrange. change (Z.to_nat 286) with 286%nat.
  apply zsum_ext. intros c Hc. rewrite ffreq_nil. unfold usedL. rewrite (EL c ltac:(lia)).
  pose proof (fL_nonneg b c). destruct (Z.ltb_spec 0 (fL b c)); destruct (Z.eqb_spec (fL b c) 0); lia || reflexivity.
Qed.

Lemma dist_kraft : lsum (fun d => if usedDb b d then 2 ^ (15 - lenD d) else 0) (zrange 0 30) = 2 ^ 15.
Proof.
  destruct (ok_TD b lbs OK) as (zD & TF & K & ED).
  rewrite <- (kraft_codes zD 30 (gD b) (ob_forced b) TF K). rewrite lsum_zrange. change (Z.to_nat 30) with 30%nat.
  apply zsum_ext. intros d Hd. rewrite (ED d ltac:(lia)).
  destruct (usedDb b d) eqn:U.
  - apply (proj2 (usedDb_ffreq b d)) in U. destruct (Z.eqb_spec (ffreq (gD b) (ob_forced b) d) 0); [contradiction|reflexivity].
  - destruct (Z.eqb_spec (ffreq (gD b) (ob_forced b) d) 0) as [E|E]; [reflexivity|].
    apply (proj1 (usedDb_ffreq b d)) in E. congruence.
Qed.

Lemma kraft_ok : Forall (oholds b) (rows_kraft prm).
Proof.
  unfold rows_kraft. cbv zeta. repeat constructor; unfold oholds, mk; rewrite oeval_cat.
  - rewrite (hsum_ext _ (fun k => lsum (fun c => if usedL b c then 2 ^ (15 - lenL c) else 0) (lc_codes (lcl k)))).
    + rewrite lsum_lclasses. exact lit_kraft.
    + intros k Ik. rewrite oeval_cat.
      rewrite (hsum_ext _ (fun l => lsum (fun c => if usedL b c && (lenL c =? l) then 2 ^ (15 - lenL c) else 0) (lc_codes (lcl k)))).
      * apply (lit_collapse b lbs OK prm PLL k (fun c => 2 ^ (15 - lenL c)) Ik).
      * intros l _. rewrite oeval_scale, oeval_uL, U123, <- lsum_scale. apply lsum_ext. intros c _.
        destruct (usedL b c && (lenL c =? l)) eqn:X; [|lia]. apply andb_true_iff in X as [_ X]. apply Z.eqb_eq in X. subst l. lia.
  - rewrite (hsum_ext _ (fun k => lsum (fun d => if usedG b d then 2 ^ (15 - lenD d) else 0) (dc_codes (dcl k))
                                + (if Nat.eqb k 0 then lsum (fun d => 2 ^ (15 - lenD d)) (ob_forced b) else 0))).
    + rewrite hsum_add, lsum_dclasses, hsum_k0. rewrite <- dist_kraft.
      destruct (forced_facts b lbs OK) as (ND & _ & F).
      rewrite <- (lsum_support (fun d => 2 ^ (15 - lenD d)) (zrange 0 30) (ob_forced b) (zrange_nodup' 0 30) ND)
        by (intros x Ix; destruct (F x Ix); apply zrange_in'; lia).
      rewrite <- lsum_add. apply lsum_ext. intros d _. unfold usedDb, usedG, forcedD.
      destruct (existsb (Z.eqb d) (ob_forced b)) eqn:X.
      * apply existsb_In in X. destruct (F d X) as [_ G0]. rewrite G0. cbn. lia.
      * rewrite orb_false_r. destruct (0 <? gD b d); lia.
    + intros k Ik. rewrite oeval_cat.
      rewrite (hsum_ext _ (fun m => lsum (fun d => if usedG b d && (lenD d =? m) then 2 ^ (15 - lenD d) else 0) (dc_codes (dcl k))
                                    + (if Nat.eqb k 0 then 2 ^ (15 - m) * vVF b m else 0))).
      * rewrite hsum_add, (dist_collapse b lbs OK prm PLL k (fun d => 2 ^ (15 - lenD d)) Ik). f_equal.
        destruct (Nat.eqb k 0); [|apply hsum_zero].
        unfold vVF, countZ. rewrite (hsum_ext _ (fun m => hsum (fun d => if lenD d =? m then 2 ^ (15 - lenD d) else 0) (ob_forced b))).
        -- rewrite hsum_swap, <- hsum_lsum. apply hsum_ext. intros d Id. apply hsum_point; [exact (Ls_nodup prm)|].
           rewrite (in_Ls _ _ PLL). destruct (forced_gD b lbs OK d Id) as [R _].
           assert (UD : usedDb b d = true) by (unfold usedDb, forcedD; apply orb_true_intro; right; apply existsb_In; exact Id).
           destruct (dist_facts b lbs OK prm PLL d ltac:(lia) UD). lia.
        -- intros m _. rewrite <- lsum_scale, <- hsum_lsum. apply hsum_ext. intros d _.
           destruct (Z.eqb_spec (lenD d) m); [subst m; lia|lia].
      * intros m _. rewrite oeval_scale, oeval_vD, V123. destruct (Nat.eqb k 0).
        -- rewrite Z.mul_add_distr_l, <- lsum_scale. f_equal. apply lsum_ext. intros d _.
           destruct (usedG b d && (lenD d =? m)) eqn:X; [|lia]. apply andb_true_iff in X as [_ X]. apply Z.eqb_eq in X. subst m. lia.
        -- rewrite Z.add_0_r, Z.add_0_r, <- lsum_scale. apply lsum_ext. intros d _.
           destruct (usedG b d && (lenD d =? m)) eqn:X; [|lia]. apply andb_true_iff in X as [_ X]. apply Z.eqb_eq in X. subst m. lia.
Qed.

End Kraft.
