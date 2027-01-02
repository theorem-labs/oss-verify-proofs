(*                         (B2a): the lean overlay LP and its soundness.  [lrows prm] is OverlayRows' rows_class,
   rows_cells, rows_defs, rows_ex, rows_bc, rows_runs and rows_hdr, plus the trivial row B <= 7 WB; [to_lp_lean]
   translates them as OverlayRows.to_lp does.  [lean_bound]: an integer certificate accepted by OverlayLP.lp_check
   for [to_lp_lean prm] bounds header + excess by 8 lbs - 10 at every block with [oblock_ok] (cap LL <= 14 with
   lbs + 1 < fib (LL + 3)).  NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia PArith NArith Pnat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayLP
  OverlayBlock OverlayRows OverlayFacts OverlayTrees OverlayRowsOk OverlayHoldGen OverlayHoldRows OverlayHoldRuns
  OverlayLPSound.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition b7row : orow := mk [(OB, 1); (OWB, -7)] Le 0.
Definition lrows (prm : oprm) : list orow :=
  rows_class prm ++ rows_cells prm ++ rows_defs prm ++ rows_ex prm ++ rows_bc prm ++ rows_runs ++ rows_hdr prm ++ [b7row].
Definition to_lp_lean (prm : oprm) : lp :=
  let vs := all_vars prm in
  mklp (length vs) (map (tr_row vs) (lrows prm)) (tr_lin vs oobj) (obound prm).

(** ** variable lookup *)
Lemma ovar_eqb_true u v : ovar_eqb u v = true -> u = v.
Proof.
  destruct u, v; cbn; intros H; try discriminate;
    repeat match goal with
           | H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?]
           | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
           | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
           end; subst; reflexivity.
Qed.

Lemma index_of_ge (vs : list ovar) v i : (Pos.to_nat i <= Pos.to_nat (index_of v vs i))%nat.
Proof.
  revert i. induction vs as [|w r IH]; intros i; cbn [index_of]; [lia|].
  destruct (ovar_eqb v w); [lia|]. pose proof (IH (Pos.succ i)). rewrite Pos2Nat.inj_succ in H. lia.
Qed.

Lemma index_of_found (vs : list ovar) v i d :
  (Pos.to_nat (index_of v vs i) - Pos.to_nat i < length vs)%nat ->
  (Pos.to_nat i <= Pos.to_nat (index_of v vs i))%nat /\ nth (Pos.to_nat (index_of v vs i) - Pos.to_nat i) vs d = v.
Proof.
  revert i. induction vs as [|w r IH]; intros i H; cbn [index_of length] in *; [lia|].
  destruct (ovar_eqb v w) eqn:E.
  - split; [lia|]. replace (Pos.to_nat i - Pos.to_nat i)%nat with 0%nat by lia. cbn. symmetry. apply ovar_eqb_true. exact E.
  - pose proof (index_of_ge r v (Pos.succ i)) as G. rewrite Pos2Nat.inj_succ in G.
    assert (H' : (Pos.to_nat (index_of v r (Pos.succ i)) - Pos.to_nat (Pos.succ i) < length r)%nat)
      by (rewrite Pos2Nat.inj_succ; lia).
    destruct (IH (Pos.succ i) H') as [A B]. rewrite Pos2Nat.inj_succ in A, B. split; [lia|].
    replace (Pos.to_nat (index_of v r (Pos.succ i)) - Pos.to_nat i)%nat
      with (S (Pos.to_nat (index_of v r (Pos.succ i)) - S (Pos.to_nat i))) by lia.
    cbn [nth]. exact B.
Qed.

Section Tr.
Variable b : oblock.
Variable prm : oprm.
Local Notation vs := (all_vars prm).

Lemma xval_index v : (Pos.to_nat (index_of v vs 1) <= length vs)%nat -> xval prm b (index_of v vs 1) = oval b v.
Proof.
  intros H. unfold xval.
  destruct (index_of_found vs v 1 OP ltac:(change (Pos.to_nat 1) with 1%nat; pose proof (Pos2Nat.is_pos (index_of v vs 1)); lia))
    as [_ N]. change (Pos.to_nat 1) with 1%nat in N.
  replace (Nat.pred (Pos.to_nat (index_of v vs 1))) with (Pos.to_nat (index_of v vs 1) - 1)%nat by lia.
  rewrite N. reflexivity.
Qed.

Lemma leval_tr (l : list (ovar * Z)) : vars_in (tr_lin vs l) (N.of_nat (length vs)) = true ->
  leval (xval prm b) (tr_lin vs l) = oeval b l.
Proof.
  unfold tr_lin. induction l as [|[v a] r IH]; cbn [map leval oeval vars_in]; intros H; [reflexivity|].
  apply andb_true_iff in H as [H1 H2]. apply N.leb_le in H1.
  rewrite (IH H2), xval_index; [reflexivity|]. lia.
Qed.

Lemma holds_tr (r : orow) : vars_in (r_lhs (tr_row vs r)) (N.of_nat (length vs)) = true ->
  oholds b r -> holds (xval prm b) (tr_row vs r).
Proof.
  destruct r as [[l c] rhs]. cbn [tr_row r_lhs]. intros V H. unfold holds. cbn [r_lhs r_cmp r_rhs].
  rewrite (leval_tr l V). destruct c; exact H.
Qed.

End Tr.

Lemma rows_vars_in_map (vs : list ovar) (rs : list orow) nv :
  rows_vars_in (map (tr_row vs) rs) nv = true -> forall r, In r rs -> vars_in (r_lhs (tr_row vs r)) nv = true.
Proof.
  induction rs as [|r0 rs IH]; cbn; intros H r I; [contradiction|].
  apply andb_true_iff in H as [H1 H2]. destruct I as [<-|I]; [exact H1|exact (IH H2 r I)].
Qed.

(** ** every variable of the LP is nonnegative at a block *)
Lemma in_all_vars_OBC prm x : In (OBC x) (all_vars prm) -> 0 <= x < 19.
Proof.
  intros H.
  assert (F : Forall (fun v => forall y, v = OBC y -> 0 <= y < 19) (all_vars prm)).
  { unfold all_vars.
    assert (NB : forall (l : list ovar), (forall v, In v l -> forall y, v <> OBC y) ->
                 Forall (fun v => forall y, v = OBC y -> 0 <= y < 19) l).
    { intros l Hl. apply Forall_forall. intros v Iv y E. exfalso. exact (Hl v Iv y E). }
    rewrite !Forall_app. repeat split.
    - apply NB. intros v Iv y E. subst v. unfold cat in Iv. apply in_concat in Iv as (l1 & I1 & I2).
      apply in_map_iff in I1 as (k & <- & _). apply in_concat in I2 as (l2 & I3 & I4).
      apply in_map_iff in I3 as (l & <- & _). cbn in I4. intuition discriminate.
    - apply NB. intros v Iv y E. subst v. unfold cat in Iv. apply in_concat in Iv as (l1 & I1 & I2).
      apply in_map_iff in I1 as (k & <- & _). apply in_concat in I2 as (l2 & I3 & I4).
      apply in_map_iff in I3 as (l & <- & _). cbn in I4. intuition discriminate.
    - apply NB. intros v Iv y E. subst v. apply in_map_iff in Iv as (m & E & _). discriminate.
    - apply NB. intros v Iv y E. subst v. cbn in Iv. intuition discriminate.
    - apply NB. intros v Iv y E. subst v. apply in_map_iff in Iv as (ac & E & _). discriminate.
    - apply Forall_forall. intros v Iv y E. subst v. apply in_map_iff in Iv as (z & E & Iz).
      injection E as ->. apply zrange_in' in Iz. lia.
    - apply NB. intros v Iv y E. subst v. cbn in Iv. intuition discriminate.
    - apply NB. intros v Iv y E. subst v. unfold cat in Iv. apply in_concat in Iv as (l1 & I1 & I2).
      apply in_map_iff in I1 as (r & <- & _). cbn in I2. intuition discriminate.
    - apply NB. intros v Iv y E. subst v. cbn in Iv. intuition discriminate. }
  rewrite Forall_forall in F. exact (F _ H x eq_refl).
Qed.

Section Nonneg.
Variable b : oblock.
Variable lbs : Z.
Hypothesis OK : oblock_ok b lbs.

Lemma nn_ind (f : Z -> Z) l : (forall x, 0 <= f x) -> 0 <= lsum f l.
Proof. intros H. apply lsum_nonneg. intros; apply H. Qed.

Lemma Hc1_nonneg : 0 <= ob_Hc1 b.
Proof.
  pose proof (ok_Hc1 b lbs OK) as Hc. pose proof (ok_blc b lbs OK) as Bl.
  assert (0 <= zsum (fun x => ob_BC b x * (ob_BD b x + xb_of_bl x)) 0 19).
  { apply zsum_nonneg. intros x Hx. pose proof (BC_nonneg b lbs OK x ltac:(lia)). pose proof (BD_range b lbs OK x ltac:(lia)).
    assert (0 <= xb_of_bl x) by (unfold xb_of_bl; destruct (x =? 16); [lia|]; destruct (x =? 17); [lia|]; destruct (x =? 18); lia).
    nia. }
  lia.
Qed.

Lemma oval_nonneg v : (forall x, v = OBC x -> 0 <= x < 19) -> 0 <= oval b v.
Proof using b lbs OK.
  intros HB. pose proof (fL_nonneg b) as FN. pose proof (gD_nonneg b) as GN.
  destruct v; cbn [oval].
  - unfold vU1, cellL. apply countZ_nonneg.
  - unfold vU2, cellL. apply countZ_nonneg.
  - unfold vU3, cellL. apply countZ_nonneg.
  - unfold vF3. apply lsum_nonneg. intros c _. destruct (_ && _); [specialize (FN c)|]; lia.
  - unfold vV1, cellD. apply countZ_nonneg.
  - unfold vV2, cellD. apply countZ_nonneg.
  - unfold vV3, cellD. apply countZ_nonneg.
  - unfold vG3. apply lsum_nonneg. intros d _. destruct (_ && _); [specialize (GN d)|]; lia.
  - unfold vVF. apply countZ_nonneg.
  - unfold vP. apply scount_nonneg.
  - unfold vNLIT. apply scount_nonneg.
  - unfold NSYM. lia.
  - pose proof (ok_dyn b lbs OK) as Dy. pose proof Hc1_nonneg. unfold vSV. rewrite ssum_sub. lia.
  - unfold vEX. apply ssum_nonneg. intros s _. unfold exS. lia.
  - unfold vH. exact Hc1_nonneg.
  - unfold vU. apply countZ_nonneg.
  - unfold vV. pose proof (countZ_nonneg (fun d => 0 <? gD b d) (zrange 0 30)). lia.
  - unfold vNLITC. apply countZ_nonneg.
  - unfold vNLENC. apply countZ_nonneg.
  - unfold vPI. apply scount_nonneg.
  - unfold vBC. exact (BC_nonneg b lbs OK x (HB x eq_refl)).
  - unfold vWB. apply zsum_nonneg. intros x Hx. exact (BC_nonneg b lbs OK x ltac:(lia)).
  - unfold vB. apply zsum_nonneg. intros x Hx. pose proof (BC_nonneg b lbs OK x ltac:(lia)).
    pose proof (BD_range b lbs OK x ltac:(lia)). nia.
  - unfold vR1. apply nn_ind. intros x. unfold is1. destruct (_ =? _); lia.
  - unfold vR2. apply nn_ind. intros x. unfold is2. destruct (_ =? _); lia.
  - unfold vRA. apply nn_ind. intros x. unfold isa. destruct (_ && _); lia.
  - unfold vRB. apply nn_ind. intros x. unfold isb. destruct (_ <=? _); lia.
  - unfold vRLONG.
    assert (NL : forall l, 0 <= lsum nlong l) by (intros l; apply nn_ind; intros x; unfold nlong; destruct (_ <? _); lia).
    pose proof (NL (runs1 b)). pose proof (NL (runs2 b)). pose proof (NL (runs3 b)). lia.
Qed.

End Nonneg.

(** ** the bound from a certificate *)
Theorem lean_bound b lbs prm ys D :
  oblock_ok b lbs -> p_lbs prm = lbs -> (1 <= p_LL prm <= 14 /\ lbs + 1 < fib (p_LL prm + 3)) -> p_blc prm = 18 ->
  lp_check (to_lp_lean prm) ys D = true -> vH b + vEX b <= 8 * lbs - 10.
Proof.
  intros OK Plbs PLL Pblc C.
  assert (HR : Forall (oholds b) (lrows prm)).
  { unfold lrows. rewrite !Forall_app. repeat split.
    - eapply class_ok; eassumption.
    - eapply cells_ok; eassumption.
    - eapply defs_ok; eassumption.
    - eapply ex_ok; eassumption.
    - eapply bc_ok; eassumption.
    - eapply runs_ok; eassumption.
    - eapply hdr_ok; eassumption.
    - constructor; [|constructor]. eapply b7_ok; eassumption. }
  pose proof C as C'. unfold lp_check, to_lp_lean in C'.
  apply andb_true_iff in C' as [C' _]. apply andb_true_iff in C' as [C' _].
  apply andb_true_iff in C' as [C' _]. apply andb_true_iff in C' as [C' VO]. apply andb_true_iff in C' as [_ VR].
  cbv zeta in VR, VO. cbn [lp_rows lp_nv lp_obj] in VR, VO.
  pose proof (lp_check_sound (xval prm b) (to_lp_lean prm) ys D C) as S.
  unfold to_lp_lean in S. cbv zeta in S. cbn [lp_nv lp_rows lp_obj lp_bound] in S.
  rewrite (leval_tr b prm oobj VO) in S. unfold oobj in S. cbn [oeval oval] in S. unfold obound in S. rewrite Plbs in S.
  assert (Z0 : 1 * vH b + (1 * vEX b + 0) <= 8 * lbs - 10); [|lia].
  apply S.
  - intros k Hk. unfold xval. rewrite pos_of_to_nat. cbn [Nat.pred].
    apply (oval_nonneg b lbs OK). intros x Ex. apply (in_all_vars_OBC prm x). rewrite <- Ex. apply nth_In. exact Hk.
  - apply Forall_forall. intros r Ir. apply in_map_iff in Ir. destruct Ir as (r0 & <- & I0).
    apply holds_tr; [exact (rows_vars_in_map _ _ _ VR r0 I0)|]. rewrite Forall_forall in HR. exact (HR r0 I0).
Qed.
