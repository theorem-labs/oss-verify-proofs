(*                         (B2b): the B2b overlay LP and its soundness.  [lrows2 prm T] is the lean LP's rows
   (OverlayHoldLP.lrows) plus OverlayRows' rows_kraft and the template rows for the templates T; [to_lp2] translates
   them as OverlayRows.to_lp does.  [bound2]: an integer certificate accepted by OverlayLP.lp_check for [to_lp2 prm T]
   bounds header + excess by 8 lbs - 10 at every block with [oblock_ok], when the cap LL <= 14 has
   lbs + 1 < fib (LL + 3), the template slack is p_rnum / p_rden >= 1, and every template passes tpl_okb.
   NEW; pure Gallina; no axiom. *)
From Stdlib Require Import ZArith List Bool Lia PArith NArith Pnat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import RefDeflSafeZ OverlayIface OverlayHuff1 OverlayHuff4 OverlayLP
  OverlayBlock OverlayRows OverlayFacts OverlayTrees OverlayRowsOk OverlayHoldGen OverlayHoldRows OverlayHoldRuns
  OverlayLPSound OverlayHoldLP OverlayHoldKraft OverlayHoldTpl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition lrows2 (prm : oprm) (T : list (list Z)) : list orow := lrows prm ++ rows_kraft prm ++ map (row_tpl prm) T.
Definition to_lp2 (prm : oprm) (T : list (list Z)) : lp :=
  let vs := all_vars prm in
  mklp (length vs) (map (tr_row vs) (lrows2 prm T)) (tr_lin vs oobj) (obound prm).

Theorem bound2 b lbs prm T ys D :
  oblock_ok b lbs -> p_lbs prm = lbs -> (1 <= p_LL prm <= 14 /\ lbs + 1 < fib (p_LL prm + 3)) -> p_blc prm = 18 ->
  1 <= p_rden prm <= p_rnum prm -> forallb tpl_okb T = true ->
  lp_check (to_lp2 prm T) ys D = true -> vH b + vEX b <= 8 * lbs - 10.
Proof.
  intros OK Plbs PLL Pblc Pr TT C.
  assert (HR : Forall (oholds b) (lrows2 prm T)).
  { unfold lrows2, lrows. rewrite !Forall_app. repeat split.
    - eapply class_ok; eassumption.
    - eapply cells_ok; eassumption.
    - eapply defs_ok; eassumption.
    - eapply ex_ok; eassumption.
    - eapply bc_ok; eassumption.
    - eapply runs_ok; eassumption.
    - eapply hdr_ok; eassumption.
    - constructor; [|constructor]. eapply b7_ok; eassumption.
    - eapply kraft_ok; eassumption.
    - eapply tpl_rows_ok; eassumption. }
  pose proof C as C'. unfold lp_check, to_lp2 in C'.
  apply andb_true_iff in C' as [C' _]. apply andb_true_iff in C' as [C' _].
  apply andb_true_iff in C' as [C' _]. apply andb_true_iff in C' as [C' VO]. apply andb_true_iff in C' as [_ VR].
  cbv zeta in VR, VO. cbn [lp_rows lp_nv lp_obj] in VR, VO.
  pose proof (lp_check_sound (xval prm b) (to_lp2 prm T) ys D C) as S.
  unfold to_lp2 in S. cbv zeta in S. cbn [lp_nv lp_rows lp_obj lp_bound] in S.
  rewrite (leval_tr b prm oobj VO) in S. unfold oobj in S. cbn [oeval oval] in S. unfold obound in S. rewrite Plbs in S.
  assert (Z0 : 1 * vH b + (1 * vEX b + 0) <= 8 * lbs - 10); [|lia].
  apply S.
  - intros k Hk. unfold xval. rewrite pos_of_to_nat. cbn [Nat.pred].
    apply (oval_nonneg b lbs OK). intros x Ex. apply (in_all_vars_OBC prm x). rewrite <- Ex. apply nth_In. exact Hk.
  - apply Forall_forall. intros r Ir. apply in_map_iff in Ir. destruct Ir as (r0 & <- & I0).
    apply holds_tr; [exact (rows_vars_in_map _ _ _ VR r0 I0)|]. rewrite Forall_forall in HR. exact (HR r0 I0).
Qed.
