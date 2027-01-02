(*                         (B2a): rows_runs of S5's overlay LP hold at every block with [oblock_ok] and a cap LL
   with lbs + 1 < fib (LL + 3), LL <= 14 (continues OverlayHoldRows; split off so OverlayScan's names stay out of
   it).  NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff2
  OverlayHuff4 OverlayTF OverlayLP OverlayBlock OverlayRows OverlayFacts OverlayTrees OverlayRowsOk
  OverlayHoldBase OverlayHoldGen OverlayHoldRows OverlayScan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** runs: facts about any run list [zruns L lo n] *)
Section RunList.
Variable L : Z -> Z.
Variable lo : Z.
Variable n : nat.

Definition nzc : Z := zsum (fun j => zind (negb (L j =? 0))) lo n.
Definition zc : Z := zsum (fun j => zind (L j =? 0)) lo n.

Lemma nzc_zc : nzc + zc = Z.of_nat n.
Proof.
  unfold nzc, zc. rewrite <- zsum_add, <- (zsum_const1 n lo). apply zsum_ext. intros j _.
  unfold zind. destruct (L j =? 0); reflexivity.
Qed.

Lemma zr_count : forall m i cur, (m = 0%nat \/ L (i + Z.of_nat m - 1) <> 0) ->
  lsum (fun _ => 1) (zr L i m cur) <= zsum (fun j => zind (negb (L j =? 0))) i m + (if Nat.eqb m 0 then 1 else 0).
Proof.
  induction m as [|m IH]; intros i cur Hl; cbn [zr].
  - destruct (cur =? 0); cbn; lia.
  - rewrite zsum_shift. cbn [Nat.eqb].
    destruct m as [|m'].
    + assert (NZ : L i <> 0) by (destruct Hl as [E|E]; [lia|replace (i + Z.of_nat 1 - 1) with i in E by lia; exact E]).
      replace (L i =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbn [zr zsum].
      rewrite lsum_app. destruct (cur =? 0); cbn; unfold zind; cbn; lia.
    + assert (Hl' : S m' = 0%nat \/ L (i + 1 + Z.of_nat (S m') - 1) <> 0)
        by (right; destruct Hl as [E|E]; [lia|replace (i + 1 + Z.of_nat (S m') - 1) with (i + Z.of_nat (S (S m')) - 1) by lia; exact E]).
      specialize (IH (i + 1)). cbn [Nat.eqb] in IH.
      destruct (Z.eqb_spec (L i) 0) as [Z0|NZ].
      * pose proof (IH (cur + 1) Hl'). change (zind (negb true)) with 0. lia.
      * rewrite lsum_app. pose proof (IH 0 Hl'). change (zind (negb false)) with 1.
        destruct (cur =? 0); cbn [lsum app]; lia.
Qed.

Lemma runs_count : (n = 0%nat \/ L (lo + Z.of_nat n - 1) <> 0) ->
  lsum (fun _ => 1) (zruns L lo n) <= nzc + (if Nat.eqb n 0 then 1 else 0).
Proof. intros H. rewrite zruns_lsum. apply zr_count. exact H. Qed.

Lemma runs_zeros : lsum (fun r => r) (zruns L lo n) = zc.
Proof. apply zruns_sum. Qed.

Lemma run_cat r : 1 <= r <= 276 ->
  is1 r + is2 r + isa r + isb r = 1
  /\ is1 r + 2 * is2 r + 3 * isa r + 11 * isb r + 138 * nlong r <= r
  /\ r <= is1 r + 2 * is2 r + 10 * isa r + 138 * isb r + 138 * nlong r
  /\ 0 <= nlong r /\ (r <= 138 -> nlong r = 0).
Proof.
  intros R. unfold is1, is2, isa, isb, nlong, rem138.
  destruct (Z.ltb_spec 138 r); [set (q := r - 138) | set (q := r)];
    destruct (Z.eqb_spec q 1); destruct (Z.eqb_spec q 2); destruct (Z.leb_spec 3 q); destruct (Z.leb_spec q 10);
    destruct (Z.leb_spec 11 q); cbn; subst q; lia.
Qed.

Lemma runs_cats : (n <= 276)%nat ->
  lsum (fun r => is1 r + is2 r + isa r + isb r) (zruns L lo n) = lsum (fun _ => 1) (zruns L lo n)
  /\ lsum (fun r => is1 r + 2 * is2 r + 3 * isa r + 11 * isb r + 138 * nlong r) (zruns L lo n) <= zc
  /\ zc <= lsum (fun r => is1 r + 2 * is2 r + 10 * isa r + 138 * isb r + 138 * nlong r) (zruns L lo n)
  /\ 0 <= lsum nlong (zruns L lo n)
  /\ ((n <= 138)%nat -> lsum nlong (zruns L lo n) = 0).
Proof.
  intros Hn. rewrite <- runs_zeros.
  assert (P : forall r, In r (zruns L lo n) -> 1 <= r <= 276) by (intros r I; pose proof (zruns_pos L lo n r I); lia).
  split; [apply lsum_ext; intros r I; apply (run_cat r (P r I))|].
  split; [apply lsum_le; intros r I; apply (run_cat r (P r I))|].
  split; [apply lsum_le; intros r I; apply (run_cat r (P r I))|].
  split; [apply lsum_nonneg; intros r I; apply (run_cat r (P r I))|].
  intros H138. rewrite (lsum_ext _ (fun _ => 0)); [apply lsum_zero|]. intros r I.
  pose proof (zruns_pos L lo n r I). apply (run_cat r (P r I)). lia.
Qed.

End RunList.

Lemma nil_of_noin (l : list Z) : (forall f, ~ In f l) -> length l = 0%nat.
Proof. destruct l as [|x r]; [reflexivity|]. intros H. exfalso. apply (H x). left. reflexivity. Qed.

Section Runs.
Variable b : oblock.
Variable lbs : Z.
Hypothesis OK : oblock_ok b lbs.
Variable prm : oprm.
Hypothesis Plbs : p_lbs prm = lbs.
Hypothesis PLL : 1 <= p_LL prm <= 14 /\ lbs + 1 < fib (p_LL prm + 3).
Hypothesis Pblc : p_blc prm = 18.

Local Notation lenL := (ob_lenL b).
Local Notation lenD := (ob_lenD b).

Let LF := lit_facts b lbs OK prm PLL.
Let LU := lit_unused b lbs OK.
Let DF := dist_facts b lbs OK prm PLL.
Let DU := dist_unused b lbs OK.

Lemma lenL_nz c : 0 <= c < 286 -> zind (negb (lenL c =? 0)) = if 0 <? fL b c then 1 else 0.
Proof.
  intros Hc. pose proof (fL_nonneg b c). destruct (Z.ltb_spec 0 (fL b c)).
  - destruct (LF c Hc ltac:(lia)). unfold zind. rewrite (proj2 (Z.eqb_neq (lenL c) 0) ltac:(lia)). reflexivity.
  - rewrite (LU c Hc ltac:(lia)). reflexivity.
Qed.

Lemma lenD_nz d : 0 <= d < 30 -> zind (negb (lenD d =? 0)) = if usedDb b d then 1 else 0.
Proof.
  intros Hd. destruct (usedDb b d) eqn:U.
  - destruct (DF d Hd U). unfold zind. rewrite (proj2 (Z.eqb_neq (lenD d) 0) ltac:(lia)). reflexivity.
  - rewrite (DU d Hd U). reflexivity.
Qed.

(** lmaxc / dmaxc *)
Lemma lmaxc_facts : 256 <= lmaxc b <= 285 /\ 0 < fL b (lmaxc b) /\ (forall c, 0 <= c < 286 -> 0 < fL b c -> c <= lmaxc b).
Proof.
  unfold lmaxc.
  assert (I256 : In 256 (filter (fun c => 0 <? fL b c) (zrange 0 286)))
    by (apply filter_In; split; [apply zrange_in'; lia|rewrite (fL_256 b lbs OK); reflexivity]).
  pose proof (lmax_ge (fun c => c) _ 256 I256) as G. cbv beta in G.
  destruct (lmax_in (fun c => c) (filter (fun c => 0 <? fL b c) (zrange 0 286)) ltac:(intros E; rewrite E in I256; exact I256)
              ltac:(intros x Hx; apply filter_In in Hx as [Hx _]; apply zrange_in' in Hx; lia)) as (x & Ix & Ex).
  cbv beta in Ex. apply filter_In in Ix as [Ix Ux]. apply zrange_in' in Ix. apply Z.ltb_lt in Ux. subst x.
  split; [lia|]. split; [exact Ux|].
  intros c Hc Uc. apply (lmax_ge (fun c => c)). apply filter_In. split; [apply zrange_in'; lia|apply Z.ltb_lt; exact Uc].
Qed.

Lemma dmaxc_facts : 0 <= dmaxc b <= 29 /\ usedDb b (dmaxc b) = true /\ (forall d, 0 <= d < 30 -> usedDb b d = true -> d <= dmaxc b).
Proof.
  unfold dmaxc. pose proof (D2 b lbs OK) as V2.
  assert (NE : filter (fun d => (0 <? gD b d) || forcedD b d) (zrange 0 30) <> []).
  { intros E. assert (vV b = 0); [|lia]. unfold vV.
    destruct (forced_facts b lbs OK) as (ND & _ & F).
    assert (FN : length (ob_forced b) = 0%nat).
    { apply nil_of_noin. intros f If.
      assert (In f (filter (fun d => (0 <? gD b d) || forcedD b d) (zrange 0 30))).
      { apply filter_In. destruct (F f If) as [R _]. split; [apply zrange_in'; lia|].
        apply orb_true_intro. right. apply (forcedD_spec b). exact If. }
      rewrite E in H. exact H. }
    rewrite FN. unfold countZ. rewrite (lsum_ext _ (fun _ => 0)); [rewrite lsum_zero; lia|].
    intros d Id. destruct (Z.ltb_spec 0 (gD b d)); [|reflexivity]. exfalso.
    assert (In d (filter (fun d => (0 <? gD b d) || forcedD b d) (zrange 0 30)))
      by (apply filter_In; split; [exact Id|apply orb_true_intro; left; apply Z.ltb_lt; lia]).
    rewrite E in H0. exact H0. }
  destruct (lmax_in (fun d => d) _ NE ltac:(intros x Hx; apply filter_In in Hx as [Hx _]; apply zrange_in' in Hx; lia)) as (x & Ix & Ex).
  cbv beta in Ex. apply filter_In in Ix as [Ix Ux]. apply zrange_in' in Ix. subst x.
  split; [lia|]. split; [exact Ux|].
  intros d Hd Ud. apply (lmax_ge (fun d => d)). apply filter_In. split; [apply zrange_in'; lia|exact Ud].
Qed.

Lemma nzc1 : nzc lenL 0 257 = vNLITC b + 1.
Proof.
  unfold nzc, vNLITC. rewrite countZ_zsum. change 257%nat with (S 256). rewrite zsum_snoc.
  replace (0 + Z.of_nat 256) with 256 by reflexivity.
  rewrite (lenL_nz 256 ltac:(lia)), (fL_256 b lbs OK). change (if 0 <? 1 then 1 else 0) with 1.
  enough (zsum (fun j => zind (negb (lenL j =? 0))) 0 256 = zsum (fun c => if 0 <? fL b c then 1 else 0) 0 256) by lia.
  apply zsum_ext. intros j Hj. apply lenL_nz. lia.
Qed.

Lemma nzc2 : nzc lenL 257 (Z.to_nat (lmaxc b - 256)) = vNLENC b.
Proof.
  destruct lmaxc_facts as (R & U & M). unfold nzc, vNLENC. rewrite countZ_zsum.
  replace 29%nat with (Z.to_nat (lmaxc b - 256) + Z.to_nat (285 - lmaxc b))%nat by lia.
  rewrite zsum_split. rewrite (zsum_0 _ (257 + Z.of_nat (Z.to_nat (lmaxc b - 256)))).
  - rewrite Z.add_0_r. apply zsum_ext. intros j Hj. apply lenL_nz. lia.
  - intros j Hj. destruct (Z.ltb_spec 0 (fL b j)); [|reflexivity]. pose proof (M j ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma nzc3 : nzc lenD 0 (Z.to_nat (dmaxc b + 1)) = vV b.
Proof.
  destruct dmaxc_facts as (R & U & M). destruct (forced_facts b lbs OK) as (ND & _ & F).
  assert (VV : vV b = zsum (fun d => if usedDb b d then 1 else 0) 0 30).
  { unfold vV. rewrite <- (lsum_one (ob_forced b)).
    rewrite <- (lsum_support (fun _ => 1) (zrange 0 30) (ob_forced b) (zrange_nodup' 0 30) ND)
      by (intros x Ix; destruct (F x Ix); apply zrange_in'; lia).
    unfold countZ. rewrite <- lsum_add, <- lsum_zrange. apply lsum_ext. intros d Id. unfold usedDb, forcedD.
    destruct (existsb (Z.eqb d) (ob_forced b)) eqn:X.
    - apply existsb_In in X. destruct (F d X) as [_ G0]. rewrite G0. cbn. reflexivity.
    - rewrite orb_false_r. destruct (0 <? gD b d); reflexivity. }
  rewrite VV. unfold nzc.
  replace 30%nat with (Z.to_nat (dmaxc b + 1) + Z.to_nat (29 - dmaxc b))%nat by lia.
  rewrite zsum_split. rewrite (zsum_0 _ (0 + Z.of_nat (Z.to_nat (dmaxc b + 1)))).
  - rewrite Z.add_0_r. apply zsum_ext. intros j Hj. apply lenD_nz. lia.
  - intros j Hj. destruct (usedDb b j) eqn:Uj; [|reflexivity]. pose proof (M j ltac:(lia) Uj). lia.
Qed.

Lemma oeval_R r w1 w2 wa wb : oeval b [(OR1 r, w1); (OR2 r, w2); (ORA r, wa); (ORB r, wb)]
  = w1 * lsum is1 (runs_of b r) + w2 * lsum is2 (runs_of b r) + wa * lsum isa (runs_of b r) + wb * lsum isb (runs_of b r).
Proof. cbn [oeval oval]. unfold vR1, vR2, vRA, vRB. lia. Qed.

Lemma run_bc0 : oholds b (mk [(OBC 0, 1); (OR1 1, -1); (OR1 2, -1); (OR1 3, -1); (OR2 1, -2); (OR2 2, -2); (OR2 3, -2)] Eq 0).
Proof. pose proof (ok_sc4a b lbs OK) as S. unfold oholds, mk. cbn [oeval oval]. unfold vBC. lia. Qed.
Lemma run_bc17 : oholds b (mk [(OBC 17, 1); (ORA 1, -1); (ORA 2, -1); (ORA 3, -1)] Eq 0).
Proof. pose proof (ok_sc4b b lbs OK) as S. unfold oholds, mk. cbn [oeval oval]. unfold vBC. lia. Qed.
Lemma run_bc18 : oholds b (mk [(OBC 18, 1); (ORB 1, -1); (ORB 2, -1); (ORB 3, -1); (ORLONG, -1)] Eq 0).
Proof. pose proof (ok_sc4c b lbs OK) as S. unfold oholds, mk. cbn [oeval oval]. unfold vBC. lia. Qed.
Lemma run_wb : oholds b (mk (map (fun x => (OBC x, 1)) (zrange 0 19) ++ [(OWB, -1)]) Eq 0).
Proof.
  unfold oholds, mk. rewrite oeval_app, oeval_map1. cbn [oeval oval]. unfold vBC, vWB. rewrite hsum_lsum, lsum_zrange.
  change (zsum (fun x => ob_BC b x) 0 19) with (zsum (ob_BC b) 0 19). lia.
Qed.

Lemma runs1_facts :
  lsum is1 (runs1 b) + lsum is2 (runs1 b) + lsum isa (runs1 b) + lsum isb (runs1 b) <= vNLITC b + 1
  /\ lsum is1 (runs1 b) + 2 * lsum is2 (runs1 b) + 3 * lsum isa (runs1 b) + 11 * lsum isb (runs1 b)
     + 138 * lsum nlong (runs1 b) + vNLITC b <= 256
  /\ 256 <= lsum is1 (runs1 b) + 2 * lsum is2 (runs1 b) + 10 * lsum isa (runs1 b) + 138 * lsum isb (runs1 b)
            + 138 * lsum nlong (runs1 b) + vNLITC b
  /\ 0 <= lsum nlong (runs1 b).
Proof.
  unfold runs1.
  pose proof (runs_cats lenL 0 257 ltac:(lia)) as (A & B & C & Dd & _).
  pose proof (runs_count lenL 0 257 ltac:(right; replace (0 + Z.of_nat 257 - 1) with 256 by reflexivity;
                                          pose proof (LF 256 ltac:(lia) ltac:(rewrite (fL_256 b lbs OK); lia)); lia)) as K.
  pose proof (nzc_zc lenL 0 257) as T. rewrite nzc1 in K, T. cbn [Nat.eqb] in K. change (Z.of_nat 257) with 257 in T.
  rewrite ?lsum_add, ?lsum_scale in A. rewrite ?lsum_add, ?lsum_scale in B. rewrite ?lsum_add, ?lsum_scale in C.
  revert A B C Dd K T. generalize (zc lenL 0 257). generalize (zruns lenL 0 257). intros RS z A B C Dd K T. lia.
Qed.

Lemma runs2_facts :
  lsum is1 (runs2 b) + lsum is2 (runs2 b) + lsum isa (runs2 b) + lsum isb (runs2 b) <= vNLENC b
  /\ lsum is1 (runs2 b) + 2 * lsum is2 (runs2 b) + 3 * lsum isa (runs2 b) + 11 * lsum isb (runs2 b) + vNLENC b <= 29
  /\ lsum nlong (runs2 b) = 0.
Proof.
  destruct lmaxc_facts as (LR & LU' & LM). unfold runs2. set (n2 := Z.to_nat (lmaxc b - 256)).
  pose proof (runs_cats lenL 257 n2 ltac:(unfold n2; lia)) as (A & B & C & Dd & E).
  specialize (E ltac:(unfold n2; lia)).
  assert (K : lsum (fun _ => 1) (zruns lenL 257 n2) <= vNLENC b).
  { destruct (Nat.eq_dec n2 0) as [E0|E0].
    - rewrite E0. change (lsum (fun _ => 1) (zruns lenL 257 0)) with 0.
      pose proof (countZ_nonneg (fun c => 0 <? fL b c) (zrange 257 29)). unfold vNLENC. lia.
    - pose proof (runs_count lenL 257 n2 ltac:(right; unfold n2; replace (257 + Z.of_nat (Z.to_nat (lmaxc b - 256)) - 1) with (lmaxc b) by lia;
                                               destruct (LF (lmaxc b) ltac:(lia) LU'); lia)) as K2.
      unfold n2 in K2. rewrite nzc2 in K2. replace (Nat.eqb (Z.to_nat (lmaxc b - 256)) 0) with false in K2
        by (symmetry; apply Nat.eqb_neq; exact E0). fold n2 in K2. lia. }
  pose proof (nzc_zc lenL 257 n2) as T. unfold n2 in T. rewrite nzc2 in T. fold n2 in T.
  assert (N2 : Z.of_nat n2 <= 29) by (unfold n2; lia).
  rewrite ?lsum_add, ?lsum_scale in A. rewrite ?lsum_add, ?lsum_scale in B.
  revert A B E K T N2. generalize (zc lenL 257 n2). generalize (zruns lenL 257 n2). generalize (Z.of_nat n2).
  intros nn RS z A B E K T N2. lia.
Qed.

Lemma runs3_facts :
  lsum is1 (runs3 b) + lsum is2 (runs3 b) + lsum isa (runs3 b) + lsum isb (runs3 b) <= vV b
  /\ lsum is1 (runs3 b) + 2 * lsum is2 (runs3 b) + 3 * lsum isa (runs3 b) + 11 * lsum isb (runs3 b) + vV b <= 30
  /\ lsum nlong (runs3 b) = 0.
Proof.
  destruct dmaxc_facts as (DR & DU' & DM). unfold runs3. set (n3 := Z.to_nat (dmaxc b + 1)).
  pose proof (runs_cats lenD 0 n3 ltac:(unfold n3; lia)) as (A & B & C & Dd & E).
  specialize (E ltac:(unfold n3; lia)).
  pose proof (runs_count lenD 0 n3 ltac:(right; unfold n3; replace (0 + Z.of_nat (Z.to_nat (dmaxc b + 1)) - 1) with (dmaxc b) by lia;
                                         destruct (DF (dmaxc b) ltac:(lia) DU'); lia)) as K.
  unfold n3 in K. rewrite nzc3 in K. replace (Nat.eqb (Z.to_nat (dmaxc b + 1)) 0) with false in K
    by (symmetry; apply Nat.eqb_neq; lia). fold n3 in K.
  pose proof (nzc_zc lenD 0 n3) as T. unfold n3 in T. rewrite nzc3 in T. fold n3 in T.
  assert (N3 : Z.of_nat n3 <= 30) by (unfold n3; lia).
  rewrite ?lsum_add, ?lsum_scale in A. rewrite ?lsum_add, ?lsum_scale in B.
  revert A B E K T N3. generalize (zc lenD 0 n3). generalize (zruns lenD 0 n3). generalize (Z.of_nat n3).
  intros nn RS z A B E K T N3. lia.
Qed.

Lemma runs_ok : Forall (oholds b) rows_runs.
Proof.
  pose proof runs1_facts as (R1a & R1b & R1c & R1d). pose proof runs2_facts as (R2a & R2b & R2c).
  pose proof runs3_facts as (R3a & R3b & R3c).
  assert (RL : vRLONG b = lsum nlong (runs1 b)) by (unfold vRLONG; lia).
  unfold rows_runs. repeat constructor; unfold oholds, mk.
  - replace [(OR1 1, 1); (OR2 1, 1); (ORA 1, 1); (ORB 1, 1); (ONLITC, -1); (ORLONG, -1)]
      with ([(OR1 1, 1); (OR2 1, 1); (ORA 1, 1); (ORB 1, 1)] ++ [(ONLITC, -1); (ORLONG, -1)]) by reflexivity.
    rewrite oeval_app, oeval_R. cbn [oeval oval]. change (runs_of b 1) with (runs1 b). lia.
  - replace [(OR1 1, 1); (OR2 1, 2); (ORA 1, 3); (ORB 1, 11); (ORLONG, 138); (ONLITC, 1)]
      with ([(OR1 1, 1); (OR2 1, 2); (ORA 1, 3); (ORB 1, 11)] ++ [(ORLONG, 138); (ONLITC, 1)]) by reflexivity.
    rewrite oeval_app, oeval_R. cbn [oeval oval]. change (runs_of b 1) with (runs1 b). lia.
  - replace [(OR1 1, 1); (OR2 1, 2); (ORA 1, 10); (ORB 1, 138); (ORLONG, 138); (ONLITC, 1)]
      with ([(OR1 1, 1); (OR2 1, 2); (ORA 1, 10); (ORB 1, 138)] ++ [(ORLONG, 138); (ONLITC, 1)]) by reflexivity.
    rewrite oeval_app, oeval_R. cbn [oeval oval]. change (runs_of b 1) with (runs1 b). lia.
  - replace [(OR1 2, 1); (OR2 2, 1); (ORA 2, 1); (ORB 2, 1); (ONLENC, -1)]
      with ([(OR1 2, 1); (OR2 2, 1); (ORA 2, 1); (ORB 2, 1)] ++ [(ONLENC, -1)]) by reflexivity.
    rewrite oeval_app, oeval_R. cbn [oeval oval]. change (runs_of b 2) with (runs2 b). lia.
  - replace [(OR1 2, 1); (OR2 2, 2); (ORA 2, 3); (ORB 2, 11); (ONLENC, 1)]
      with ([(OR1 2, 1); (OR2 2, 2); (ORA 2, 3); (ORB 2, 11)] ++ [(ONLENC, 1)]) by reflexivity.
    rewrite oeval_app, oeval_R. cbn [oeval oval]. change (runs_of b 2) with (runs2 b). lia.
  - replace [(OR1 3, 1); (OR2 3, 1); (ORA 3, 1); (ORB 3, 1); (OV, -1)]
      with ([(OR1 3, 1); (OR2 3, 1); (ORA 3, 1); (ORB 3, 1)] ++ [(OV, -1)]) by reflexivity.
    rewrite oeval_app, oeval_R. cbn [oeval oval]. change (runs_of b 3) with (runs3 b). lia.
  - replace [(OR1 3, 1); (OR2 3, 2); (ORA 3, 3); (ORB 3, 11); (OV, 1)]
      with ([(OR1 3, 1); (OR2 3, 2); (ORA 3, 3); (ORB 3, 11)] ++ [(OV, 1)]) by reflexivity.
    rewrite oeval_app, oeval_R. cbn [oeval oval]. change (runs_of b 3) with (runs3 b). lia.
  - exact run_bc0.
  - exact run_bc17.
  - exact run_bc18.
  - exact run_wb.
Qed.

End Runs.
