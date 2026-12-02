(*                         (B2a): the rows of S5's overlay LP that the lean LP uses (OverlayRows: rows_class,
   rows_cells, rows_defs, rows_ex, rows_bc, rows_runs, rows_hdr, and the trivial B <= 7 WB) hold at every block with
   [oblock_ok] and a cap LL with lbs + 1 < fib (LL + 3), LL <= 14.
   Part 1: the code-level facts (lengths in 1..LL, weight caps) and the per-cell sums.
   NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff2
  OverlayHuff4 OverlayTF OverlayLP OverlayBlock OverlayRows OverlayFacts OverlayTrees OverlayRowsOk
  OverlayHoldBase OverlayHoldGen.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma countZ_le_len (P : Z -> bool) (C : list Z) : countZ P C <= Z.of_nat (length C).
Proof. unfold countZ. induction C as [|c r IH]; cbn [lsum length]; [lia|]. destruct (P c); lia. Qed.
Lemma countZ_nonneg (P : Z -> bool) (C : list Z) : 0 <= countZ P C.
Proof. unfold countZ. induction C as [|c r IH]; cbn [lsum]; [lia|]. destruct (P c); lia. Qed.

Section Rows.
Variable b : oblock.
Variable lbs : Z.
Hypothesis OK : oblock_ok b lbs.
Variable prm : oprm.
Hypothesis Plbs : p_lbs prm = lbs.
Hypothesis PLL : 1 <= p_LL prm <= 14 /\ lbs + 1 < fib (p_LL prm + 3).
Hypothesis Pblc : p_blc prm = 18.

Local Notation LL := (p_LL prm).
Local Notation Ls := (lens prm).
Local Notation lenL := (ob_lenL b).
Local Notation lenD := (ob_lenD b).
Local Notation syms := (ob_syms b).

Lemma in_Ls l : In l Ls <-> 1 <= l <= LL.
Proof using lbs prm PLL. unfold lens. rewrite zrange_in'. lia. Qed.
Lemma Ls_nodup : NoDup Ls.
Proof. unfold lens. apply zrange_nodup'. Qed.

Lemma fL_nonneg c : 0 <= fL b c.
Proof. unfold fL. pose proof (scount_nonneg (fun s => match s with OLit c' => c' =? c | OPair lc _ => lc =? c end) syms). destruct (c =? 256); lia. Qed.

Lemma fL_256 : fL b 256 = 1.
Proof using b lbs OK.
  unfold fL. rewrite Z.eqb_refl. unfold scount.
  rewrite (ssum_ext _ (fun _ => 0)).
  - enough (ssum (fun _ => 0) syms = 0) by lia. generalize syms. intros l. induction l; cbn; lia.
  - intros s I. pose proof (sym_ok_in b lbs OK s I) as SO. destruct s as [c|lc dc]; cbn in SO |- *.
    + replace (c =? 256) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + replace (lc =? 256) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

(** *** the literal / length tree *)
Lemma lit_facts c : 0 <= c < 286 -> 0 < fL b c ->
  1 <= lenL c <= LL /\ fL b c * fib (lenL c + 1) <= lbs.
Proof using b lbs OK prm PLL.
  intros Hc U. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL).
  pose proof (TL_W b lbs OK zL TF) as W. pose proof (ok_N b lbs OK) as N.
  assert (HW : g_W (zt_g zL) < fib (LL + 3)) by lia.
  assert (Wc : ffreq (fL b) [] c <> 0) by (rewrite ffreq_nil; lia).
  pose proof (hb_len_le zL 286 (fL b) [] TF LL ltac:(lia) HW c Hc Wc) as R.
  pose proof (hb_len_cap zL 286 (fL b) [] TF LL ltac:(lia) HW c Hc Wc) as K.
  rewrite ffreq_nil in K. rewrite <- (EL c Hc) in R, K. split; [exact R|lia].
Qed.

Lemma lit_unused c : 0 <= c < 286 -> fL b c = 0 -> lenL c = 0.
Proof using b lbs OK.
  intros Hc U. destruct (ok_TL b lbs OK) as (zL & TF & _ & EL). rewrite (EL c Hc).
  apply (tlen_unused zL 286 15 (fL b) [] TF c Hc). rewrite ffreq_nil. exact U.
Qed.

(** *** the distance tree *)
Lemma forced_gD d : In d (ob_forced b) -> 0 <= d <= 2 /\ gD b d = 0.
Proof using b lbs OK. intros I. destruct (forced_facts b lbs OK) as (_ & _ & F). exact (F d I). Qed.

Lemma usedDb_ffreq d : ffreq (gD b) (ob_forced b) d <> 0 <-> usedDb b d = true.
Proof.
  unfold ffreq, usedDb, forcedD. destruct (existsb (Z.eqb d) (ob_forced b)) eqn:X.
  - rewrite orb_true_r. split; intros; [reflexivity|lia].
  - rewrite orb_false_r. pose proof (gD_nonneg b d). destruct (Z.ltb_spec 0 (gD b d)); split; intros; try lia; discriminate.
Qed.

Lemma dist_facts d : 0 <= d < 30 -> usedDb b d = true ->
  1 <= lenD d <= LL /\ ffreq (gD b) (ob_forced b) d * fib (lenD d + 1) <= lbs + 1.
Proof using b lbs OK prm PLL.
  intros Hd U. destruct (ok_TD b lbs OK) as (zD & TF & _ & EL).
  pose proof (TD_W b lbs OK zD TF) as W. pose proof (WD_le b lbs OK) as WDle.
  assert (HW : g_W (zt_g zD) < fib (LL + 3)) by lia.
  assert (Wc : ffreq (gD b) (ob_forced b) d <> 0) by (apply usedDb_ffreq; exact U).
  pose proof (hb_len_le zD 30 (gD b) (ob_forced b) TF LL ltac:(lia) HW d Hd Wc) as R.
  pose proof (hb_len_cap zD 30 (gD b) (ob_forced b) TF LL ltac:(lia) HW d Hd Wc) as K.
  rewrite <- (EL d Hd) in R, K. split; [exact R|lia].
Qed.

Lemma dist_cap d : 0 <= d < 30 -> 0 < gD b d -> gD b d * fib (lenD d + 1) <= lbs + 1.
Proof.
  intros Hd U. assert (usedDb b d = true) by (unfold usedDb; apply orb_true_intro; left; apply Z.ltb_lt; exact U).
  destruct (dist_facts d Hd H) as [_ K]. unfold ffreq in K.
  destruct (existsb (Z.eqb d) (ob_forced b)) eqn:X; [|exact K].
  apply existsb_In in X. destruct (forced_gD d X). lia.
Qed.

Lemma dist_unused d : 0 <= d < 30 -> usedDb b d = false -> lenD d = 0.
Proof using b lbs OK.
  intros Hd U. destruct (ok_TD b lbs OK) as (zD & TF & _ & EL). rewrite (EL d Hd).
  apply (tlen_unused zD 30 15 (gD b) (ob_forced b) TF d Hd).
  destruct (Z.eq_dec (ffreq (gD b) (ob_forced b) d) 0) as [E|E]; [exact E|].
  apply usedDb_ffreq in E. congruence.
Qed.

(** *** per-cell sums (literal / length classes) *)
Definition usedL (c : Z) : bool := 0 <? fL b c.

Lemma U123 k l : vU1 b k l + vU2 b k l + vU3 b k l
  = lsum (fun c => if usedL c && (lenL c =? l) then 1 else 0) (lc_codes (lcl k)).
Proof.
  unfold vU1, vU2, vU3, cellL, countZ, usedL. rewrite <- !lsum_add. apply lsum_ext. intros c _.
  pose proof (fL_nonneg c). destruct (lenL c =? l); rewrite ?andb_true_r, ?andb_false_r; [|reflexivity].
  destruct (Z.eqb_spec (fL b c) 1); destruct (Z.eqb_spec (fL b c) 2); destruct (Z.leb_spec 3 (fL b c));
    destruct (Z.ltb_spec 0 (fL b c)); lia.
Qed.

Lemma FL12 k l : vU1 b k l + 2 * vU2 b k l + vF3 b k l
  = lsum (fun c => if usedL c && (lenL c =? l) then fL b c else 0) (lc_codes (lcl k)).
Proof.
  unfold vU1, vU2, vF3, cellL, countZ, usedL. rewrite <- lsum_scale, <- !lsum_add. apply lsum_ext. intros c _.
  pose proof (fL_nonneg c). destruct (lenL c =? l); rewrite ?andb_true_r, ?andb_false_r; [|reflexivity].
  destruct (Z.eqb_spec (fL b c) 1); destruct (Z.eqb_spec (fL b c) 2); destruct (Z.leb_spec 3 (fL b c));
    destruct (Z.ltb_spec 0 (fL b c)); lia.
Qed.

Lemma lit_collapse k (w : Z -> Z) : In k (ks nLC) ->
  hsum (fun l => lsum (fun c => if usedL c && (lenL c =? l) then w c else 0) (lc_codes (lcl k))) Ls
  = lsum (fun c => if usedL c then w c else 0) (lc_codes (lcl k)).
Proof using b lbs OK prm PLL.
  intros Ik. apply lens_collapse; [exact Ls_nodup|]. intros c Ic U. apply in_Ls.
  pose proof (lcl_codes_range k c Ik Ic). unfold usedL in U. apply Z.ltb_lt in U.
  destruct (lit_facts c ltac:(lia) U). lia.
Qed.

(** *** per-cell sums (distance classes) *)
Definition usedG (d : Z) : bool := 0 <? gD b d.

Lemma V123 k m : vV1 b k m + vV2 b k m + vV3 b k m
  = lsum (fun d => if usedG d && (lenD d =? m) then 1 else 0) (dc_codes (dcl k)).
Proof.
  unfold vV1, vV2, vV3, cellD, countZ, usedG. rewrite <- !lsum_add. apply lsum_ext. intros d _.
  pose proof (gD_nonneg b d). destruct (lenD d =? m); rewrite ?andb_true_r, ?andb_false_r; [|reflexivity].
  destruct (Z.eqb_spec (gD b d) 1); destruct (Z.eqb_spec (gD b d) 2); destruct (Z.leb_spec 3 (gD b d));
    destruct (Z.ltb_spec 0 (gD b d)); lia.
Qed.

Lemma GD12 k m : vV1 b k m + 2 * vV2 b k m + vG3 b k m
  = lsum (fun d => if usedG d && (lenD d =? m) then gD b d else 0) (dc_codes (dcl k)).
Proof.
  unfold vV1, vV2, vG3, cellD, countZ, usedG. rewrite <- lsum_scale, <- !lsum_add. apply lsum_ext. intros d _.
  pose proof (gD_nonneg b d). destruct (lenD d =? m); rewrite ?andb_true_r, ?andb_false_r; [|reflexivity].
  destruct (Z.eqb_spec (gD b d) 1); destruct (Z.eqb_spec (gD b d) 2); destruct (Z.leb_spec 3 (gD b d));
    destruct (Z.ltb_spec 0 (gD b d)); lia.
Qed.

Lemma dist_collapse k (w : Z -> Z) : In k (ks nDC) ->
  hsum (fun m => lsum (fun d => if usedG d && (lenD d =? m) then w d else 0) (dc_codes (dcl k))) Ls
  = lsum (fun d => if usedG d then w d else 0) (dc_codes (dcl k)).
Proof using b lbs OK prm PLL.
  intros Ik. apply lens_collapse; [exact Ls_nodup|]. intros d Id U. apply in_Ls.
  pose proof (dcl_codes_range k d Ik Id) as R. unfold usedG in U.
  assert (UD : usedDb b d = true) by (unfold usedDb; rewrite U; reflexivity).
  destruct (dist_facts d R UD). lia.
Qed.

(** the forced codes: their lengths summed over Ls, and their count *)
Lemma VF_collapse : hsum (fun m => vVF b m) Ls = Z.of_nat (length (ob_forced b)).
Proof.
  unfold vVF, countZ. rewrite (hsum_ext _ (fun m => hsum (fun d => if lenD d =? m then 1 else 0) (ob_forced b)))
    by (intros; rewrite hsum_lsum; reflexivity).
  rewrite hsum_swap. rewrite (hsum_ext _ (fun _ => 1)).
  - generalize (ob_forced b). intros l. induction l; cbn [hsum length]; lia.
  - intros d Id. apply hsum_point; [exact Ls_nodup|]. apply in_Ls.
    destruct (forced_gD d Id) as [R _].
    assert (UD : usedDb b d = true) by (unfold usedDb, forcedD; apply orb_true_intro; right; apply existsb_In; exact Id).
    destruct (dist_facts d ltac:(lia) UD). lia.
Qed.

(** ** list helpers *)
Lemma lsum_one (l : list Z) : lsum (fun _ => 1) l = Z.of_nat (length l).
Proof. induction l as [|x r IH]; cbn [lsum length]; [reflexivity|]. rewrite IH. lia. Qed.

Lemma lsum_lin (f g : Z -> Z) (c : Z) (l : list Z) : lsum f l + c * lsum g l = lsum (fun x => f x + c * g x) l.
Proof. rewrite <- lsum_scale, <- lsum_add. reflexivity. Qed.

Lemma lsum_nonpos (f : Z -> Z) (l : list Z) : (forall x, In x l -> f x <= 0) -> lsum f l <= 0.
Proof. intros H. pose proof (lsum_le f (fun _ => 0) l H) as X. rewrite lsum_zero in X. exact X. Qed.

Lemma lsum_ind_le (P : Z -> bool) (l : list Z) : lsum (fun c => if P c then 1 else 0) l <= Z.of_nat (length l).
Proof. exact (countZ_le_len P l). Qed.

Lemma Forall_cat {A B} (P : B -> Prop) (f : A -> list B) (L : list A) :
  (forall x, In x L -> Forall P (f x)) -> Forall P (cat (map f L)).
Proof.
  unfold cat. induction L as [|x r IH]; cbn; intros H; [constructor|].
  apply Forall_app. split; [apply H; left; reflexivity|apply IH; intros; apply H; right; assumption].
Qed.

Lemma fib_pos l : 0 <= l -> 1 <= fib (l + 1).
Proof. intros H. pose proof (fib_mono 1 (l + 1) ltac:(lia)). rewrite fib_1 in H0. exact H0. Qed.

(** ** rows_class *)
Lemma eob_codes k c : In k (ks nLC) -> is_eob k = true -> In c (lc_codes (lcl k)) -> c = 256.
Proof. intros Ik E Ic. destruct (lc_facts k c Ik Ic) as (_ & _ & X). apply X. exact E. Qed.

Lemma oeval_uL k l : oeval b (uL k l) = vU1 b k l + vU2 b k l + vU3 b k l.
Proof. unfold uL. cbn [oeval oval]. lia. Qed.

Lemma oeval_vD k m : oeval b (vD k m) = vV1 b k m + vV2 b k m + vV3 b k m + (if Nat.eqb k 0 then vVF b m else 0).
Proof. unfold vD. rewrite oeval_app. cbn [oeval oval]. destruct (Nat.eqb k 0); cbn [oeval oval]; lia. Qed.

Lemma forced_count0 : Z.of_nat (length (ob_forced b))
  = lsum (fun d => if existsb (Z.eqb d) (ob_forced b) then 1 else 0) [0; 1; 2; 3].
Proof.
  destruct (forced_facts b lbs OK) as (ND & _ & F).
  rewrite (lsum_support (fun _ => 1) [0; 1; 2; 3] (ob_forced b)).
  - symmetry. apply lsum_one.
  - repeat constructor; cbn; lia.
  - exact ND.
  - intros x Ix. destruct (F x Ix) as [R _]. cbn. lia.
Qed.

Lemma class_ok : Forall (oholds b) (rows_class prm).
Proof.
  unfold rows_class. cbv zeta. apply Forall_app. split; [|apply Forall_app; split].
  - apply Forall_forall. intros r Ir. apply in_map_iff in Ir. destruct Ir as (k & <- & Ik).
    unfold oholds, mk. rewrite oeval_cat.
    rewrite (hsum_ext _ (fun l => lsum (fun c => if usedL c && (lenL c =? l) then 1 else 0) (lc_codes (lcl k))))
      by (intros l _; rewrite oeval_uL; apply U123).
    rewrite (lit_collapse k (fun _ => 1) Ik).
    destruct (is_eob k) eqn:E.
    + rewrite <- lsum_one. apply lsum_ext. intros c Ic. rewrite (eob_codes k c Ik E Ic).
      unfold usedL. rewrite fL_256. reflexivity.
    + apply lsum_ind_le.
  - apply Forall_forall. intros r Ir. apply in_map_iff in Ir. destruct Ir as (k & <- & Ik).
    unfold oholds, mk. rewrite oeval_cat.
    rewrite (hsum_ext _ (fun m => lsum (fun d => if usedG d && (lenD d =? m) then 1 else 0) (dc_codes (dcl k))
                                  + (if Nat.eqb k 0 then vVF b m else 0)))
      by (intros m _; rewrite oeval_vD, V123; reflexivity).
    rewrite hsum_add, (dist_collapse k (fun _ => 1) Ik).
    destruct (Nat.eqb_spec k 0) as [->|NZ].
    + rewrite VF_collapse, forced_count0.
      replace (Z.of_nat (length (dc_codes (dcl 0)))) with 4 by reflexivity.
      replace (dc_codes (dcl 0)) with [0; 1; 2; 3] by reflexivity. rewrite <- lsum_add.
      apply (Z.le_trans _ (lsum (fun _ => 1) [0; 1; 2; 3])); [|cbn; lia]. apply lsum_le. intros d Id.
      unfold usedG. destruct (existsb (Z.eqb d) (ob_forced b)) eqn:X.
      * apply existsb_In in X. destruct (forced_gD d X) as [_ G0]. rewrite G0. cbn. lia.
      * destruct (0 <? gD b d); lia.
    + replace (Nat.eqb k 0) with false by (symmetry; apply Nat.eqb_neq; exact NZ).
      rewrite hsum_zero, Z.add_0_r. apply lsum_ind_le.
  - apply Forall_cat. intros k Ik. destruct (is_eob k) eqn:E; [|constructor].
    apply Forall_cat. intros l _.
    assert (Z2 : forall Q, (forall x, Q x = true -> fL b x <> 1) -> countZ (fun c => Q c && (lenL c =? l)) (lc_codes (lcl k)) = 0).
    { intros Q HQ. unfold countZ. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros c Ic.
      rewrite (eob_codes k c Ik E Ic). destruct (Q 256) eqn:Q2; [|reflexivity]. exfalso. apply (HQ 256 Q2). exact fL_256. }
    repeat constructor; unfold oholds, mk; cbn [oeval oval].
    + unfold vU2, cellL. rewrite Z2; [lia|]. intros x Hx. apply Z.eqb_eq in Hx. lia.
    + unfold vU3, cellL. rewrite Z2; [lia|]. intros x Hx. apply Z.leb_le in Hx. lia.
Qed.

(** ** rows_cells *)
Lemma cells_ok : Forall (oholds b) (rows_cells prm).
Proof.
  unfold rows_cells. cbv zeta. apply Forall_app. split.
  - apply Forall_cat. intros k Ik. apply Forall_cat. intros l _.
    apply Forall_app. split.
    + repeat constructor; unfold oholds, mk; cbn [oeval oval]; rewrite Z.mul_1_l, Z.add_0_r;
        unfold vF3, vU3, cellL, countZ; rewrite lsum_lin.
      * apply Z.le_ge, lsum_nonneg. intros c _. destruct (Z.leb_spec 3 (fL b c)); cbn; [destruct (lenL c =? l)|]; lia.
      * apply lsum_nonpos. intros c Ic.
        destruct ((3 <=? fL b c) && (lenL c =? l)) eqn:X; cbn beta iota; [|lia].
        apply andb_true_iff in X as [X1 X2]. apply Z.leb_le in X1. apply Z.eqb_eq in X2.
        pose proof (lcl_codes_range k c Ik Ic). destruct (lit_facts c ltac:(lia) ltac:(lia)) as [R K].
        subst l. unfold capL. rewrite Plbs.
        assert (fL b c <= lbs / fib (lenL c + 1)) by (apply Z.div_le_lower_bound; [pose proof (fib_pos (lenL c)); lia|lia]).
        lia.
    + destruct (capL prm l <? 2) eqn:C; [|constructor]. apply Z.ltb_lt in C.
      repeat constructor; unfold oholds, mk; cbn [oeval oval]. unfold vU2, cellL, countZ.
      rewrite (lsum_ext _ (fun _ => 0)); [rewrite lsum_zero; lia|]. intros c Ic.
      destruct (Z.eqb_spec (fL b c) 2); cbn; [|reflexivity]. destruct (Z.eqb_spec (lenL c) l); cbn; [|reflexivity].
      exfalso. pose proof (lcl_codes_range k c Ik Ic). destruct (lit_facts c ltac:(lia) ltac:(lia)) as [R K].
      subst l. unfold capL in C. rewrite Plbs in C.
      assert (2 <= lbs / fib (lenL c + 1)) by (apply Z.div_le_lower_bound; [pose proof (fib_pos (lenL c)); lia|lia]).
      lia.
  - apply Forall_cat. intros k Ik. apply Forall_cat. intros m _.
    apply Forall_app. split.
    + repeat constructor; unfold oholds, mk; cbn [oeval oval]; rewrite Z.mul_1_l, Z.add_0_r;
        unfold vG3, vV3, cellD, countZ; rewrite lsum_lin.
      * apply Z.le_ge, lsum_nonneg. intros d _. destruct (Z.leb_spec 3 (gD b d)); cbn; [destruct (lenD d =? m)|]; lia.
      * apply lsum_nonpos. intros d Id.
        destruct ((3 <=? gD b d) && (lenD d =? m)) eqn:X; cbn beta iota; [|lia].
        apply andb_true_iff in X as [X1 X2]. apply Z.leb_le in X1. apply Z.eqb_eq in X2.
        pose proof (dcl_codes_range k d Ik Id).
        assert (UD : usedDb b d = true) by (unfold usedDb; apply orb_true_intro; left; apply Z.ltb_lt; lia).
        destruct (dist_facts d ltac:(lia) UD) as [R _]. pose proof (dist_cap d ltac:(lia) ltac:(lia)) as K.
        subst m. unfold capD. rewrite Plbs.
        assert (gD b d <= (lbs + 1) / fib (lenD d + 1)) by (apply Z.div_le_lower_bound; [pose proof (fib_pos (lenD d)); lia|lia]).
        lia.
    + destruct (capD prm m <? 2) eqn:C; [|constructor]. apply Z.ltb_lt in C.
      repeat constructor; unfold oholds, mk; cbn [oeval oval]. unfold vV2, cellD, countZ.
      rewrite (lsum_ext _ (fun _ => 0)); [rewrite lsum_zero; lia|]. intros d Id.
      destruct (Z.eqb_spec (gD b d) 2); cbn; [|reflexivity]. destruct (Z.eqb_spec (lenD d) m); cbn; [|reflexivity].
      exfalso. pose proof (dcl_codes_range k d Ik Id).
      assert (UD : usedDb b d = true) by (unfold usedDb; apply orb_true_intro; left; apply Z.ltb_lt; lia).
      destruct (dist_facts d ltac:(lia) UD) as [R _]. pose proof (dist_cap d ltac:(lia) ltac:(lia)) as K.
      subst m. unfold capD in C. rewrite Plbs in C.
      assert (2 <= (lbs + 1) / fib (lenD d + 1)) by (apply Z.div_le_lower_bound; [pose proof (fib_pos (lenD d)); lia|lia]).
      lia.
Qed.

(** ** length-weighted sums of the cells *)
Lemma fl_used_w (w : Z -> Z) c : (if usedL c then w c * fL b c else 0) = w c * fL b c.
Proof. unfold usedL. pose proof (fL_nonneg c). destruct (Z.ltb_spec 0 (fL b c)); [reflexivity|]. replace (fL b c) with 0 by lia. lia. Qed.
Lemma gd_used_w (w : Z -> Z) d : (if usedG d then w d * gD b d else 0) = w d * gD b d.
Proof. unfold usedG. pose proof (gD_nonneg b d). destruct (Z.ltb_spec 0 (gD b d)); [reflexivity|]. replace (gD b d) with 0 by lia. lia. Qed.

Lemma oeval_FL k l : oeval b (FL k l) = vU1 b k l + 2 * vU2 b k l + vF3 b k l.
Proof. unfold FL. cbn [oeval oval]. lia. Qed.
Lemma oeval_GD k m : oeval b (GD k m) = vV1 b k m + 2 * vV2 b k m + vG3 b k m.
Proof. unfold GD. cbn [oeval oval]. lia. Qed.

Lemma FL_lens k (w : Z -> Z) : In k (ks nLC) ->
  hsum (fun l => w l * (vU1 b k l + 2 * vU2 b k l + vF3 b k l)) Ls = lsum (fun c => w (lenL c) * fL b c) (lc_codes (lcl k)).
Proof.
  intros Ik. rewrite (hsum_ext _ (fun l => lsum (fun c => if usedL c && (lenL c =? l) then w (lenL c) * fL b c else 0) (lc_codes (lcl k)))).
  - rewrite (lit_collapse k (fun c => w (lenL c) * fL b c) Ik). apply lsum_ext. intros c _. apply (fl_used_w (fun c => w (lenL c))).
  - intros l _. rewrite FL12, <- lsum_scale. apply lsum_ext. intros c _.
    destruct (usedL c && (lenL c =? l)) eqn:X; [|lia]. apply andb_true_iff in X as [_ X]. apply Z.eqb_eq in X. rewrite X. reflexivity.
Qed.

Lemma GD_lens k (w : Z -> Z) : In k (ks nDC) ->
  hsum (fun m => w m * (vV1 b k m + 2 * vV2 b k m + vG3 b k m)) Ls = lsum (fun d => w (lenD d) * gD b d) (dc_codes (dcl k)).
Proof.
  intros Ik. rewrite (hsum_ext _ (fun m => lsum (fun d => if usedG d && (lenD d =? m) then w (lenD d) * gD b d else 0) (dc_codes (dcl k)))).
  - rewrite (dist_collapse k (fun d => w (lenD d) * gD b d) Ik). apply lsum_ext. intros d _. apply (gd_used_w (fun d => w (lenD d))).
  - intros m _. rewrite GD12, <- lsum_scale. apply lsum_ext. intros d _.
    destruct (usedG d && (lenD d =? m)) eqn:X; [|lia]. apply andb_true_iff in X as [_ X]. apply Z.eqb_eq in X. rewrite X. reflexivity.
Qed.

Lemma ssum_one (l : list osym) : ssum (fun _ => 1) l = Z.of_nat (length l).
Proof. induction l as [|x r IH]; cbn [ssum length]; [reflexivity|]. rewrite IH. lia. Qed.

Lemma hsum_k0 (X : Z) : hsum (fun k => if Nat.eqb k 0 then X else 0) (ks nDC) = X.
Proof. unfold ks, nDC. cbn [seq hsum Nat.eqb]. lia. Qed.

(** the literal and length symbol counts as weighted sums over codes *)
Lemma fL_sum_range (w : Z -> Z) lo n : lo = 0 \/ lo = 257 -> (lo = 0 -> n = 256%nat) -> (lo = 257 -> n = 29%nat) ->
  lsum (fun c => w c * fL b c) (zrange lo n)
  = ssum (fun s => if existsb (Z.eqb (keyL s)) (zrange lo n) then w (keyL s) else 0) syms.
Proof.
  intros L N1 N2. rewrite (lsum_fL_w b lbs w lo n). rewrite existsb_zrange.
  destruct L as [-> | ->]; [rewrite (N1 eq_refl) | rewrite (N2 eq_refl)]; cbn; lia.
Qed.

(** ** rows_defs *)
Lemma defs_ok : Forall (oholds b) (rows_defs prm).
Proof.
  unfold rows_defs. cbv zeta.
  assert (LITS : vNLIT b = ssum (fun s => match s with OLit _ => 1 | OPair _ _ => 0 end) syms)
    by (unfold vNLIT, scount; apply ssum_ext; intros s _; destruct s; reflexivity).
  assert (NS : vP b + vNLIT b = NSYM b).
  { rewrite (vP_eq b), LITS, <- ssum_add. unfold NSYM. rewrite <- ssum_one. apply ssum_ext. intros s _. destruct s; reflexivity. }
  assert (LENS : hsum (fun k => if is_len k then hsum (fun l => oeval b (FL k l)) Ls else 0) (ks nLC) = vP b).
  { rewrite (hsum_ext _ (fun k => if is_len k then lsum (fun c => 1 * fL b c) (lc_codes (lcl k)) else 0)).
    - rewrite lsum_lclasses_len. rewrite (fL_sum_range (fun _ => 1) 257 29) by lia. rewrite (vP_eq b).
      apply ssum_ext. intros s I. rewrite existsb_zrange. destruct (keyL_range b lbs OK s I) as [(R & c & ->)|(R & lc & dc & -> & _)]; cbn [keyL] in *.
      + replace ((257 <=? c) && (c <? 257 + Z.of_nat 29)) with false; [reflexivity|]. symmetry. apply andb_false_iff. left. apply Z.leb_gt. lia.
      + replace ((257 <=? lc) && (lc <? 257 + Z.of_nat 29)) with true; [reflexivity|]. symmetry. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
    - intros k Ik. destruct (is_len k); [|reflexivity].
      rewrite <- (FL_lens k (fun _ => 1) Ik). apply hsum_ext. intros l _. rewrite oeval_FL. lia. }
  assert (LITF : hsum (fun k => if is_lit k then hsum (fun l => oeval b (FL k l)) Ls else 0) (ks nLC) = vNLIT b).
  { rewrite (hsum_ext _ (fun k => if is_lit k then lsum (fun c => 1 * fL b c) (lc_codes (lcl k)) else 0)).
    - rewrite lsum_lclasses_lit. rewrite (fL_sum_range (fun _ => 1) 0 256) by lia. rewrite LITS.
      apply ssum_ext. intros s I. rewrite existsb_zrange. destruct (keyL_range b lbs OK s I) as [(R & c & ->)|(R & lc & dc & -> & _)]; cbn [keyL] in *.
      + replace ((0 <=? c) && (c <? 0 + Z.of_nat 256)) with true; [reflexivity|]. symmetry. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
      + replace ((0 <=? lc) && (lc <? 0 + Z.of_nat 256)) with false; [reflexivity|]. symmetry. apply andb_false_iff. right. apply Z.ltb_ge. lia.
    - intros k Ik. destruct (is_lit k); [|reflexivity].
      rewrite <- (FL_lens k (fun _ => 1) Ik). apply hsum_ext. intros l _. rewrite oeval_FL. lia. }
  assert (USEDL : forall sel : nat -> bool,
    hsum (fun k => if sel k then hsum (fun l => oeval b (uL k l)) Ls else 0) (ks nLC)
    = hsum (fun k => if sel k then lsum (fun c => if usedL c then 1 else 0) (lc_codes (lcl k)) else 0) (ks nLC)).
  { intros sel. apply hsum_ext. intros k Ik. destruct (sel k); [|reflexivity].
    rewrite <- (lit_collapse k (fun _ => 1) Ik). apply hsum_ext. intros l _. rewrite oeval_uL. apply U123. }
  repeat constructor; unfold oholds, mk; rewrite ?oeval_app; cbn [oeval oval].
  - (* P *) rewrite oeval_cat. rewrite (hsum_ext _ (fun k => if is_len k then hsum (fun l => oeval b (FL k l)) Ls else 0)).
    + rewrite LENS. lia.
    + intros k _. destruct (is_len k); [apply oeval_cat|reflexivity].
  - (* NLIT *) rewrite oeval_cat. rewrite (hsum_ext _ (fun k => if is_lit k then hsum (fun l => oeval b (FL k l)) Ls else 0)).
    + rewrite LITF. lia.
    + intros k _. destruct (is_lit k); [apply oeval_cat|reflexivity].
  - (* P + NLIT = N *) lia.
  - (* GD *) rewrite oeval_cat. rewrite (hsum_ext _ (fun k => lsum (fun d => 1 * gD b d) (dc_codes (dcl k)))).
    + rewrite lsum_dclasses. rewrite (lsum_ext _ (gD b)) by (intros; lia). rewrite (sum_gD b lbs OK). lia.
    + intros k Ik. rewrite oeval_cat, <- (GD_lens k (fun _ => 1) Ik). apply hsum_ext. intros m _. rewrite oeval_GD. lia.
  - (* N <= lbs - 1 *) rewrite Plbs. pose proof (ok_N b lbs OK). lia.
  - (* U *) rewrite oeval_cat. rewrite (hsum_ext _ (fun k => if true then hsum (fun l => oeval b (uL k l)) Ls else 0))
      by (intros; rewrite oeval_cat; reflexivity).
    rewrite (USEDL (fun _ => true)). cbn iota.
    rewrite lsum_lclasses. unfold vU, countZ, usedL. lia.
  - (* NLITC *) rewrite oeval_cat. rewrite (hsum_ext _ (fun k => if is_lit k then hsum (fun l => oeval b (uL k l)) Ls else 0))
      by (intros k _; destruct (is_lit k); [apply oeval_cat|reflexivity]).
    rewrite (USEDL is_lit). rewrite (lsum_lclasses_lit (fun c => if usedL c then 1 else 0)). unfold vNLITC, countZ, usedL. lia.
  - (* NLENC *) rewrite oeval_cat. rewrite (hsum_ext _ (fun k => if is_len k then hsum (fun l => oeval b (uL k l)) Ls else 0))
      by (intros k _; destruct (is_len k); [apply oeval_cat|reflexivity]).
    rewrite (USEDL is_len). rewrite (lsum_lclasses_len (fun c => if usedL c then 1 else 0)). unfold vNLENC, countZ, usedL. lia.
  - (* V *) rewrite oeval_cat.
    rewrite (hsum_ext _ (fun k => lsum (fun d => if usedG d then 1 else 0) (dc_codes (dcl k)) + (if Nat.eqb k 0 then hsum (fun m => vVF b m) Ls else 0))).
    + rewrite hsum_add, lsum_dclasses, hsum_k0, VF_collapse. unfold vV, countZ, usedG. lia.
    + intros k Ik. rewrite oeval_cat. rewrite (hsum_ext _ (fun m => lsum (fun d => if usedG d && (lenD d =? m) then 1 else 0) (dc_codes (dcl k)) + (if Nat.eqb k 0 then vVF b m else 0)))
        by (intros m _; rewrite oeval_vD, V123; reflexivity).
      rewrite hsum_add, (dist_collapse k (fun _ => 1) Ik). destruct (Nat.eqb k 0); [reflexivity|]. rewrite hsum_zero. reflexivity.
  - (* SV *) rewrite !oeval_cat.
    rewrite (hsum_ext _ (fun k => lsum (fun c => (sl_of_code c - lenL c) * fL b c) (lc_codes (lcl k)))).
    2:{ intros k Ik. rewrite oeval_cat. rewrite (hsum_ext _ (fun l => (lc_SL (lcl k) - l) * (vU1 b k l + 2 * vU2 b k l + vF3 b k l)))
          by (intros l _; rewrite oeval_scale, oeval_FL; reflexivity).
        rewrite (FL_lens k (fun l => lc_SL (lcl k) - l) Ik). apply lsum_ext. intros c Ic.
        destruct (lc_facts k c Ik Ic) as (S & _ & _). rewrite S. reflexivity. }
    rewrite (hsum_ext (fun k => oeval b (cat (map (fun m => scale (5 - m) (GD k m)) Ls)))
                      (fun k => lsum (fun d => (5 - lenD d) * gD b d) (dc_codes (dcl k)))).
    2:{ intros k Ik. rewrite oeval_cat. rewrite (hsum_ext _ (fun m => (5 - m) * (vV1 b k m + 2 * vV2 b k m + vG3 b k m)))
          by (intros m _; rewrite oeval_scale, oeval_GD; reflexivity).
        apply (GD_lens k (fun m => 5 - m) Ik). }
    rewrite lsum_lclasses, lsum_dclasses. rewrite (lsum_fL_w b lbs (fun c => sl_of_code c - lenL c) 0 286).
    rewrite (lsum_gD_w b lbs OK (fun d => 5 - lenD d)).
    replace (existsb (Z.eqb 256) (zrange 0 286)) with true by reflexivity. cbv beta iota.
    unfold vSV. replace (sl_of_code 256) with 7 by reflexivity.
    enough (ssum (fun s => if existsb (Z.eqb (keyL s)) (zrange 0 286) then sl_of_code (keyL s) - lenL (keyL s) else 0) syms
            + ssum (fun s => match s with OLit _ => 0 | OPair _ dc => 5 - lenD dc end) syms
            = ssum (fun s => scostS s - dcostS b s) syms) by lia.
    rewrite <- ssum_add. apply ssum_ext. intros s I. rewrite existsb_zrange.
    destruct (keyL_range b lbs OK s I) as [(R & c & ->)|(R & lc & dc & -> & _)]; cbn [keyL scostS dcostS] in *.
    + replace ((0 <=? c) && (c <? 0 + Z.of_nat 286)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia). lia.
    + replace ((0 <=? lc) && (lc <? 0 + Z.of_nat 286)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia). lia.
Qed.

(** ** rows_ex *)
Lemma ssum_hsum_swap {A} (f : A -> osym -> Z) (C : list A) (l : list osym) :
  hsum (fun c => ssum (f c) l) C = ssum (fun s => hsum (fun c => f c s) C) l.
Proof.
  induction l as [|s r IH]; cbn [ssum].
  - apply hsum_zero.
  - rewrite <- IH, <- hsum_add. reflexivity.
Qed.

Lemma hsum_ind_le1 (C : list Z) (x : Z) : NoDup C -> hsum (fun c => if x =? c then 1 else 0) C <= 1.
Proof.
  intros ND. destruct (in_dec Z.eq_dec x C) as [I|N].
  - rewrite (hsum_point C x 1 ND I). lia.
  - rewrite (hsum_point_out C x 1 N). lia.
Qed.

Lemma vPI_ssum a c : vPI b a c = ssum (fun s => if pairA b s =? a then (if pairB b s =? c then 1 else 0) else 0) syms.
Proof. unfold vPI, scount. apply ssum_ext. intros s _. destruct (pairA b s =? a); reflexivity. Qed.

Lemma in_syms_gD lc dc : In (OPair lc dc) syms -> 1 <= gD b dc.
Proof.
  intros I. unfold gD, scount.
  pose proof (ssum_ge_member (fun s => if match s with OLit _ => false | OPair _ dc' => dc' =? dc end then 1 else 0) syms (OPair lc dc)
                ltac:(intros s0 _; cbv beta; destruct (match s0 with OLit _ => false | OPair _ dc' => dc' =? dc end); lia) I) as X.
  cbv beta iota in X. rewrite Z.eqb_refl in X. exact X.
Qed.

Lemma nth_bound (L : list Z) i lo hi : forallb (fun x => (lo <=? x) && (x <=? hi)) L = true -> lo <= 0 <= hi ->
  lo <= nth i L 0 <= hi.
Proof.
  intros F H. destruct (nth_in_or_default i L 0) as [I|E]; [|rewrite E; lia].
  rewrite forallb_forall in F. specialize (F _ I). apply andb_true_iff in F as [F1 F2].
  apply Z.leb_le in F1. apply Z.leb_le in F2. lia.
Qed.

Lemma pair_ranges lc dc : In (OPair lc dc) syms ->
  1 <= pairA b (OPair lc dc) <= LL + 5 /\ 1 <= pairB b (OPair lc dc) <= LL + 13
  /\ dcostS b (OPair lc dc) = pairA b (OPair lc dc) + pairB b (OPair lc dc).
Proof.
  intros I. pose proof (sym_ok_in b lbs OK _ I) as SO. cbn in SO.
  pose proof (in_syms_fL b _ I) as U. cbn [keyL] in U.
  destruct (lit_facts lc ltac:(lia) ltac:(lia)) as [RL _].
  assert (UD : usedDb b dc = true) by (unfold usedDb; apply orb_true_intro; left; apply Z.ltb_lt; pose proof (in_syms_gD lc dc I); lia).
  destruct (dist_facts dc ltac:(lia) UD) as [RD _].
  assert (0 <= xl_of_lcode lc <= 5) by (unfold xl_of_lcode; apply nth_bound; [reflexivity|lia]).
  assert (0 <= xd_of_dcode dc <= 13) by (unfold xd_of_dcode; apply nth_bound; [reflexivity|lia]).
  cbn [pairA pairB dcostS]. lia.
Qed.

(** the length-class side of an A-row: the pairs whose length code costs [a] bits (code + extra) *)
Lemma exA_side a :
  hsum (fun k => if is_len k then hsum (fun l => (if l + lc_xl (lcl k) =? a then 1 else 0) * (vU1 b k l + 2 * vU2 b k l + vF3 b k l)) Ls else 0) (ks nLC)
  = ssum (fun s => match s with OLit _ => 0 | OPair lc _ => if lenL lc + xl_of_lcode lc =? a then 1 else 0 end) syms.
Proof.
  rewrite (hsum_ext _ (fun k => if is_len k then lsum (fun c => (if lenL c + xl_of_lcode c =? a then 1 else 0) * fL b c) (lc_codes (lcl k)) else 0)).
  - rewrite lsum_lclasses_len. rewrite (fL_sum_range (fun c => if lenL c + xl_of_lcode c =? a then 1 else 0) 257 29) by lia.
    apply ssum_ext. intros s I. rewrite existsb_zrange.
    destruct (keyL_range b lbs OK s I) as [(R & c & ->)|(R & lc & dc & -> & _)]; cbn [keyL] in *.
    + replace ((257 <=? c) && (c <? 257 + Z.of_nat 29)) with false; [reflexivity|]. symmetry. apply andb_false_iff. left. apply Z.leb_gt. lia.
    + replace ((257 <=? lc) && (lc <? 257 + Z.of_nat 29)) with true; [reflexivity|]. symmetry. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
  - intros k Ik. destruct (is_len k) eqn:LK; [|reflexivity].
    rewrite (FL_lens k (fun l => if l + lc_xl (lcl k) =? a then 1 else 0) Ik). apply lsum_ext. intros c Ic.
    destruct (lc_facts k c Ik Ic) as (_ & X & _). rewrite (X LK). reflexivity.
Qed.

Lemma exB_side c :
  hsum (fun k => hsum (fun m => (if m + dc_xd (dcl k) =? c then 1 else 0) * (vV1 b k m + 2 * vV2 b k m + vG3 b k m)) Ls) (ks nDC)
  = ssum (fun s => match s with OLit _ => 0 | OPair _ dc => if lenD dc + xd_of_dcode dc =? c then 1 else 0 end) syms.
Proof.
  rewrite (hsum_ext _ (fun k => lsum (fun d => (if lenD d + xd_of_dcode d =? c then 1 else 0) * gD b d) (dc_codes (dcl k)))).
  - rewrite lsum_dclasses. apply (lsum_gD_w b lbs OK (fun d => if lenD d + xd_of_dcode d =? c then 1 else 0)).
  - intros k Ik. rewrite (GD_lens k (fun m => if m + dc_xd (dcl k) =? c then 1 else 0) Ik). apply lsum_ext. intros d Id.
    rewrite (dc_facts k d Ik Id). reflexivity.
Qed.

Lemma oeval_if (cnd : bool) (l : list (ovar * Z)) : oeval b (if cnd then l else []) = if cnd then oeval b l else 0.
Proof. destruct cnd; reflexivity. Qed.

Lemma ex_ok : Forall (oholds b) (rows_ex prm).
Proof.
  unfold rows_ex. cbv zeta. apply Forall_app. split; [|apply Forall_app; split].
  - apply Forall_forall. intros r Ir. apply in_map_iff in Ir. destruct Ir as (a & <- & Ia).
    unfold As in Ia. apply zrange_in' in Ia.
    unfold oholds, mk. rewrite oeval_app, oeval_map1, oeval_cat. cbn [oval].
    rewrite (hsum_ext (fun k => oeval b (cat (map (fun l => if is_len k && (l + lc_xl (lcl k) =? a) then scale (-1) (FL k l) else []) Ls)))
                      (fun k => -1 * (if is_len k then hsum (fun l => (if l + lc_xl (lcl k) =? a then 1 else 0) * (vU1 b k l + 2 * vU2 b k l + vF3 b k l)) Ls else 0))).
    2:{ intros k _. rewrite oeval_cat. destruct (is_len k); cbn [andb].
        - rewrite <- hsum_scale. apply hsum_ext. intros l _. rewrite oeval_if. destruct (l + lc_xl (lcl k) =? a); [rewrite oeval_scale, oeval_FL|]; lia.
        - rewrite hsum_zero. lia. }
    rewrite hsum_scale, exA_side.
    enough (hsum (fun c => vPI b a c) (filter (fun c => 24 <? a + c) (Bs prm))
            <= ssum (fun s => match s with OLit _ => 0 | OPair lc _ => if lenL lc + xl_of_lcode lc =? a then 1 else 0 end) syms) by lia.
    rewrite (hsum_ext _ (fun c => ssum (fun s => if pairA b s =? a then (if pairB b s =? c then 1 else 0) else 0) syms))
      by (intros; apply vPI_ssum).
    rewrite ssum_hsum_swap. apply ssum_le. intros s I.
    assert (ND : NoDup (filter (fun c => 24 <? a + c) (Bs prm))) by (apply filter_nodup; unfold Bs; apply zrange_nodup').
    destruct s as [x|lc dc]; cbn [pairA pairB].
    + replace (-1 =? a) with false by (symmetry; apply Z.eqb_neq; lia). rewrite hsum_zero. lia.
    + destruct (Z.eqb_spec (lenL lc + xl_of_lcode lc) a); cbv beta iota; [|rewrite hsum_zero; lia].
      apply hsum_ind_le1. exact ND.
  - apply Forall_forall. intros r Ir. apply in_map_iff in Ir. destruct Ir as (c & <- & Ic).
    unfold Bs in Ic. apply zrange_in' in Ic.
    unfold oholds, mk. rewrite oeval_app, oeval_map1, oeval_cat. cbn [oval].
    rewrite (hsum_ext (fun k => oeval b (cat (map (fun m => if m + dc_xd (dcl k) =? c then scale (-1) (GD k m) else []) Ls)))
                      (fun k => -1 * hsum (fun m => (if m + dc_xd (dcl k) =? c then 1 else 0) * (vV1 b k m + 2 * vV2 b k m + vG3 b k m)) Ls)).
    2:{ intros k _. rewrite oeval_cat. rewrite <- hsum_scale. apply hsum_ext. intros m _. rewrite oeval_if.
        destruct (m + dc_xd (dcl k) =? c); [rewrite oeval_scale, oeval_GD|]; lia. }
    rewrite hsum_scale, exB_side.
    enough (hsum (fun a => vPI b a c) (filter (fun a => 24 <? a + c) (As prm))
            <= ssum (fun s => match s with OLit _ => 0 | OPair _ dc => if lenD dc + xd_of_dcode dc =? c then 1 else 0 end) syms) by lia.
    rewrite (hsum_ext _ (fun a => ssum (fun s => if pairA b s =? a then (if pairB b s =? c then 1 else 0) else 0) syms))
      by (intros; apply vPI_ssum).
    rewrite ssum_hsum_swap. apply ssum_le. intros s I.
    assert (ND : NoDup (filter (fun a => 24 <? a + c) (As prm))) by (apply filter_nodup; unfold As; apply zrange_nodup').
    destruct s as [x|lc dc]; cbn [pairA pairB].
    + rewrite (hsum_ext _ (fun _ => 0)); [rewrite hsum_zero; lia|]. intros a _. destruct (-1 =? a); [|reflexivity].
      replace (-1 =? c) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + destruct (Z.eqb_spec (lenD dc + xd_of_dcode dc) c) as [E|E]; cbv beta iota.
      * apply (Z.le_trans _ (hsum (fun a => if lenL lc + xl_of_lcode lc =? a then 1 else 0) (filter (fun a => 24 <? a + c) (As prm)))).
        -- apply hsum_le. intros a _. destruct (lenL lc + xl_of_lcode lc =? a); lia.
        -- apply hsum_ind_le1. exact ND.
      * apply (Z.le_trans _ (hsum (fun _ => 0) (filter (fun a => 24 <? a + c) (As prm)))).
        -- apply hsum_le. intros a _. destruct (lenL lc + xl_of_lcode lc =? a); lia.
        -- rewrite hsum_zero. lia.
  - repeat constructor. unfold oholds, mk. cbn [oeval oval]. rewrite oeval_hsum, hsum_map. cbn [fst snd oval].
    rewrite (hsum_ext _ (fun x => -1 * ((fst x + snd x - 24) * vPI b (fst x) (snd x)))) by (intros; lia).
    rewrite hsum_scale.
    enough (vEX b <= hsum (fun ac => (fst ac + snd ac - 24) * vPI b (fst ac) (snd ac)) (pairsAB prm)) by lia.
    unfold pairsAB, cat. rewrite hsum_concat, hsum_map.
    rewrite (hsum_ext _ (fun a => hsum (fun c => (a + c - 24) * vPI b a c) (filter (fun c => 24 <? a + c) (Bs prm))))
      by (intros a _; rewrite hsum_map; reflexivity).
    rewrite (hsum_ext _ (fun a => ssum (fun s => hsum (fun c => (a + c - 24) * (if pairA b s =? a then (if pairB b s =? c then 1 else 0) else 0)) (filter (fun c => 24 <? a + c) (Bs prm))) syms)).
    2:{ intros a _. rewrite <- ssum_hsum_swap. apply hsum_ext. intros c _. rewrite vPI_ssum.
        induction syms as [|s0 r0 IH]; cbn [ssum]; [lia|]. rewrite <- IH. lia. }
    rewrite ssum_hsum_swap. unfold vEX. apply ssum_le. intros s I.
    destruct s as [x|lc dc]; cbn [exS dcostS pairA pairB].
    + pose proof (in_syms_fL b _ I) as U. cbn [keyL] in U. pose proof (sym_ok_in b lbs OK _ I) as SO. cbn in SO.
      destruct (lit_facts x ltac:(lia) ltac:(lia)) as [R _].
      rewrite (hsum_ext _ (fun _ => 0)); [rewrite hsum_zero; unfold exS, dcostS; lia|]. intros a Ia. unfold As in Ia. apply zrange_in' in Ia.
      rewrite (hsum_ext _ (fun _ => 0)); [apply hsum_zero|]. intros c _. replace (-1 =? a) with false by (symmetry; apply Z.eqb_neq; lia). lia.
    + destruct (pair_ranges lc dc I) as (RA & RB & DC). unfold exS. rewrite DC. cbn [pairA pairB] in RA, RB |- *.
      set (A0 := lenL lc + xl_of_lcode lc) in *. set (B0 := lenD dc + xd_of_dcode dc) in *.
      assert (IA : In A0 (As prm)) by (unfold As; apply zrange_in'; lia).
      rewrite (hsum_ext _ (fun a => if A0 =? a then (if 24 <? A0 + B0 then A0 + B0 - 24 else 0) else 0)).
      * rewrite (hsum_point (As prm) A0 _ ltac:(unfold As; apply zrange_nodup') IA).
        destruct (Z.ltb_spec 24 (A0 + B0)); lia.
      * intros a _. destruct (Z.eqb_spec A0 a) as [<-|NE].
        -- rewrite (hsum_ext _ (fun c => if B0 =? c then A0 + B0 - 24 else 0)).
           ++ destruct (Z.ltb_spec 24 (A0 + B0)).
              ** apply hsum_point; [apply filter_nodup; unfold Bs; apply zrange_nodup'|]. apply filter_In. split.
                 { unfold Bs. apply zrange_in'. lia. } { apply Z.ltb_lt. lia. }
              ** apply hsum_point_out. intros X. apply filter_In in X. destruct X as [_ X]. apply Z.ltb_lt in X. lia.
           ++ intros c _. destruct (Z.eqb_spec B0 c) as [<-|NE2]; cbv beta iota; lia.
        -- rewrite (hsum_ext _ (fun _ => 0)); [apply hsum_zero|]. intros c _.
           replace (A0 =? a) with false by (symmetry; apply Z.eqb_neq; exact NE). lia.
Qed.

(** ** rows_bc *)
Lemma lit_len_count j : hsum (fun k => oeval b (uL k j)) (ks nLC) = countZ (fun c => usedLb b c && (lenL c =? j)) (zrange 0 286).
Proof.
  rewrite (hsum_ext _ (fun k => lsum (fun c => if usedL c && (lenL c =? j) then 1 else 0) (lc_codes (lcl k))))
    by (intros k _; rewrite oeval_uL; apply U123).
  rewrite lsum_lclasses. reflexivity.
Qed.

Lemma forced_len_count j : lsum (fun d => if forcedD b d && (lenD d =? j) then 1 else 0) (zrange 0 30) = vVF b j.
Proof.
  destruct (forced_facts b lbs OK) as (ND & _ & F). unfold vVF, countZ, forcedD.
  rewrite <- (lsum_support (fun d => if lenD d =? j then 1 else 0) (zrange 0 30) (ob_forced b) (zrange_nodup' 0 30) ND).
  - apply lsum_ext. intros d _. destruct (existsb (Z.eqb d) (ob_forced b)); reflexivity.
  - intros x Ix. destruct (F x Ix) as [R _]. apply zrange_in'. lia.
Qed.

Lemma dist_len_count j : hsum (fun k => oeval b (vD k j)) (ks nDC) = countZ (fun d => usedDb b d && (lenD d =? j)) (zrange 0 30).
Proof.
  rewrite (hsum_ext _ (fun k => lsum (fun d => if usedG d && (lenD d =? j) then 1 else 0) (dc_codes (dcl k)) + (if Nat.eqb k 0 then vVF b j else 0)))
    by (intros k _; rewrite oeval_vD, V123; reflexivity).
  rewrite hsum_add, lsum_dclasses, hsum_k0, <- forced_len_count. unfold countZ. rewrite <- lsum_add. apply lsum_ext.
  intros d Id. apply zrange_in' in Id. unfold usedDb, usedG. destruct (forcedD b d) eqn:X.
  - apply (forcedD_spec b) in X. destruct (forced_gD d X) as [_ G0]. rewrite G0. cbn. destruct (lenD d =? j); reflexivity.
  - rewrite orb_false_r. destruct (0 <? gD b d); cbn; destruct (lenD d =? j); reflexivity.
Qed.

Lemma count_len_zero j : LL < j ->
  countZ (fun c => usedLb b c && (lenL c =? j)) (zrange 0 286) = 0 /\ countZ (fun d => usedDb b d && (lenD d =? j)) (zrange 0 30) = 0.
Proof.
  intros Hj. split; unfold countZ; rewrite (lsum_ext _ (fun _ => 0)); try apply lsum_zero.
  - intros c Ic. apply zrange_in' in Ic. unfold usedLb. destruct (Z.ltb_spec 0 (fL b c)); cbn; [|reflexivity].
    destruct (lit_facts c ltac:(lia) ltac:(lia)). destruct (Z.eqb_spec (lenL c) j); [lia|reflexivity].
  - intros d Id. apply zrange_in' in Id. destruct (usedDb b d) eqn:U; cbn; [|reflexivity].
    destruct (dist_facts d ltac:(lia) U). destruct (Z.eqb_spec (lenD d) j); [lia|reflexivity].
Qed.

Lemma bc_ok : Forall (oholds b) (rows_bc prm).
Proof.
  unfold rows_bc. apply Forall_app. split.
  - apply Forall_forall. intros r Ir. apply in_map_iff in Ir. destruct Ir as (j & <- & Ij). apply zrange_in' in Ij.
    unfold oholds, mk. cbn [oeval oval]. pose proof (ok_sc1 b lbs OK j ltac:(lia)) as S1.
    destruct (Z.leb_spec j LL).
    + rewrite oeval_app, !oeval_cat.
      rewrite (hsum_ext (fun k => oeval b (scale (-1) (uL k j))) (fun k => -1 * oeval b (uL k j))) by (intros; apply oeval_scale).
      rewrite (hsum_ext (fun k => oeval b (scale (-1) (vD k j))) (fun k => -1 * oeval b (vD k j))) by (intros; apply oeval_scale).
      rewrite !hsum_scale, lit_len_count, dist_len_count. unfold vBC. lia.
    + destruct (count_len_zero j ltac:(lia)) as [Z1 Z2]. cbn [oeval]. unfold vBC. lia.
  - repeat constructor; unfold oholds, mk; rewrite ?oeval_app; cbn [oeval oval].
    + rewrite oeval_map1. cbn [oval]. unfold vBC. rewrite hsum_lsum, lsum_zrange.
      change (zsum (fun x => ob_BC b x) 1 15) with (zsum (ob_BC b) 1 15).
      pose proof (ok_sc2 b lbs OK). lia.
    + pose proof (ok_sc3 b lbs OK). unfold vBC. lia.
Qed.

(** ** rows_hdr and the trivial bl-cost row B <= 7 WB *)
Lemma ssum_sub (f g : osym -> Z) (l : list osym) : ssum (fun s => f s - g s) l = ssum f l - ssum g l.
Proof. induction l as [|s r IH]; cbn [ssum]; [reflexivity|]. rewrite IH. lia. Qed.

Lemma blc_le18 : ob_blcodes b <= 18.
Proof.
  destruct (ok_blc b lbs OK) as [_ B]. apply B.
  destruct (ok_TB b lbs OK) as (zB & TF & _ & EB). rewrite (EB 15) by lia.
  apply (tlen_unused zB 19 7 (ob_BC b) (ob_bforced b) TF 15 ltac:(lia)).
  pose proof (ok_sc1 b lbs OK 15 ltac:(lia)) as S1. destruct (count_len_zero 15 ltac:(lia)) as [Z1 Z2].
  pose proof (BC_nonneg b lbs OK 15 ltac:(lia)).
  unfold ffreq. destruct (existsb (Z.eqb 15) (ob_bforced b)) eqn:X; [|lia].
  apply existsb_In in X. destruct (tf_Fl zB 19 7 (ob_BC b) (ob_bforced b) TF) as (_ & _ & F). destruct (F 15 X). lia.
Qed.

Lemma xb_sum : zsum (fun x => ob_BC b x * xb_of_bl x) 0 19 = 2 * ob_BC b 16 + 3 * ob_BC b 17 + 7 * ob_BC b 18.
Proof. unfold xb_of_bl. cbn [zsum Z.of_nat Pos.of_succ_nat Z.add Pos.succ Z.eqb Pos.eqb]. lia. Qed.

Lemma hdr_ok : Forall (oholds b) (rows_hdr prm).
Proof.
  unfold rows_hdr. repeat constructor; unfold oholds, mk; cbn [oeval oval]; unfold vH, vB, vBC.
  - rewrite Pblc. pose proof (ok_Hc1 b lbs OK) as H. pose proof blc_le18.
    rewrite (zsum_ext (fun x => ob_BC b x * (ob_BD b x + xb_of_bl x)) (fun x => ob_BC b x * ob_BD b x + ob_BC b x * xb_of_bl x)) in H
      by (intros; lia).
    rewrite zsum_add, xb_sum in H. lia.
  - pose proof (ok_dyn b lbs OK) as D. unfold vSV. rewrite ssum_sub. lia.
Qed.

Lemma b7_ok : oholds b (mk [(OB, 1); (OWB, -7)] Le 0).
Proof.
  unfold oholds, mk. cbn [oeval oval]. unfold vB, vWB.
  enough (zsum (fun x => ob_BC b x * ob_BD b x) 0 19 <= 7 * zsum (ob_BC b) 0 19) by lia.
  rewrite <- zsum_scale. apply zsum_mono. intros x Hx.
  pose proof (BC_nonneg b lbs OK x ltac:(lia)). pose proof (BD_range b lbs OK x ltac:(lia)). nia.
Qed.

End Rows.
