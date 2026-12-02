(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunL GzPathS GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Definition INVW (g : gzst) : Prop := GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g.

 
Lemma nowin_range : forall g, 0 <= GzReadRun.gz_nowin g <= 1.
Proof.
  intros g. unfold GzReadRun.gz_nowin. destruct (gz_strm g); try lia.
  match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end; lia.
Qed.

Lemma phi_range : forall g, 0 <= GzReadRun.gz_phi g <= 4.
Proof.
  intros g. pose proof (nowin_range g). unfold GzReadRun.gz_phi. destruct (gz_size g =? 0); lia.
Qed.

Lemma mpL_range : forall g, 0 <= GzReadRunL.gz_mpL g <= 2.
Proof.
  intros g. unfold GzReadRunL.gz_mpL.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

Lemma psiL_range : forall g, 0 <= GzReadRunL.gz_psiL g <= 6.
Proof. intros g. pose proof (phi_range g). pose proof (mpL_range g). unfold GzReadRunL.gz_psiL. lia. Qed.

 
Lemma psiL_skip_have : forall g, GzReadRunL.gz_psiL (GzReadM.gz_skip_have_m g) = GzReadRunL.gz_psiL g.
Proof. intros g. reflexivity. Qed.

Lemma psiL_nonneg : forall g, INVW g -> 0 <= GzReadRunL.gz_psiL g.
Proof. intros g _. exact (proj1 (psiL_range g)). Qed.

 
Lemma psiL_eofmsg : forall g, INVW g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
  (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true -> 1 <= GzReadRunL.gz_psiL g.
Proof.
  intros g _ EE EG. apply andb_true_iff in EG as [_ EO]. apply Z.eqb_eq in EO.
  pose proof (phi_range g) as PR.
  unfold GzReadRunL.gz_psiL, GzReadRunL.gz_mpL, GzReadM.gz_serious, GzReadRun.gz_atE.
  rewrite EO, Z.eqb_refl, EE. cbn [orb negb]. lia.
Qed.

 
Lemma INVW_msgok : forall g, INVW g -> GzReadRun.gz_msgok g.
Proof. intros g [[_ M] _]. exact M. Qed.

Lemma INVW_path : forall g, INVW g -> GzPathS.gz_path_ok g.
Proof.
  intros g [[R _] _].
  destruct R as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H19). exact H19.
Qed.

Lemma INVW_have_nonneg : forall g, INVW g -> 0 <= gz_have g.
Proof. intros g [[R _] _]. destruct R as (_ & _ & _ & H4 & _). exact H4. Qed.



Lemma skw_skip_have_msgok : forall g, GzReadRun.gz_msgok g -> GzReadRun.gz_msgok (GzReadM.gz_skip_have_m g).
Proof. intros g H. exact H. Qed.

Lemma skw_skip_have_rhinv : forall g, GzReadM.gz_rhinv g -> 0 < gz_have g -> GzReadM.gz_rhinv (GzReadM.gz_skip_have_m g).
Proof.
  intros g H Hh.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  destruct (H5 Hh) as [Hn0 Hn1].
  assert (A4 : 0 <= gz_have g - Z.min (gz_have g) (gz_skip g)) by lia.
  assert (A5 : 0 < gz_have g - Z.min (gz_have g) (gz_skip g) ->
               0 <= gz_next g + Z.min (gz_have g) (gz_skip g)
               /\ gz_next g + Z.min (gz_have g) (gz_skip g) + (gz_have g - Z.min (gz_have g) (gz_skip g))
                  <= 2 * gz_size g) by (intros _; lia).
  assert (A8 : 0 <= gz_skip g - Z.min (gz_have g) (gz_skip g)) by lia.
  exact (conj H1 (conj H2 (conj H3 (conj A4 (conj A5 (conj H6 (conj H7 (conj A8 (conj H9 (conj H10 (conj H11 (conj H12
           (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma INVW_skip_have : forall g, INVW g -> 0 < gz_have g -> INVW (GzReadM.gz_skip_have_m g).
Proof.
  intros g [[R M] W] Hh. split; [split|].
  - exact (skw_skip_have_rhinv g R Hh).
  - exact (skw_skip_have_msgok g M).
  - exact W.
Qed.

 
Lemma rhinv_eofres_errmsg : forall g e m, GzReadM.gz_rhinv g ->
  In e [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  GzReadM.gz_rhinv (GzReadLoopDS.eofres (gz_set_errmsg e m g)).
Proof.
  intros g e m R HE.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9 & H10 & _ & H12 & H13 & H14 & H15 & H16 & H17 & _ & H19).
  assert (A8 : 0 <= 0) by lia.
  assert (A11 : 1 = 0 \/ 1 = 1) by (right; reflexivity).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj A8 (conj H9 (conj H10 (conj A11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj HE H19)))))))))))))))))).
Qed.

Lemma rhinv_eofres : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzReadLoopDS.eofres g).
Proof.
  intros g R.
  destruct R as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9 & H10 & _ & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19).
  assert (A8 : 0 <= 0) by lia.
  assert (A11 : 1 = 0 \/ 1 = 1) by (right; reflexivity).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj A8 (conj H9 (conj H10 (conj A11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 H19)))))))))))))))))).
Qed.

Lemma INVW_eof : forall g, INVW g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
  INVW (GzReadLoopDS.eofres g).
Proof. intros g [[R M] W] _. split; [split|]; [exact (rhinv_eofres g R) | exact M | exact W]. Qed.

Lemma INVW_eof_err : forall g alloc, INVW g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
  (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true ->
  INVW (GzReadLoopDS.eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc)).
Proof.
  intros g alloc [[R _] W] _ _.
  pose proof (GzReadRunPf.msgok_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc) as M.
  destruct alloc as [b|]; split; [split| |split|].
  - exact (rhinv_eofres_errmsg g ZIface.Z_BUF_ERROR (GzMsg b (gz_path g ++ [58; 32] ++ GzReadM.msg_unexpected_eof)) R
             ltac:(cbn; repeat first [left; reflexivity | right])).
  - exact M.
  - exact W.
  - exact (rhinv_eofres_errmsg g ZIface.Z_MEM_ERROR GzNoMsg R ltac:(cbn; repeat first [left; reflexivity | right])).
  - exact M.
  - exact W.
Qed.

 
Lemma psiL_ge0 : forall g, 0 <= GzReadRunL.gz_psiL g.
Proof. intros g. exact (proj1 (psiL_range g)). Qed.

Lemma psiL_eofres : forall g, GzReadRunL.gz_psiL (GzReadLoopDS.eofres g) = GzReadRunL.gz_psiL g.
Proof. intros g. reflexivity. Qed.

 
Definition eof_err_res (g : gzst) (alloc : option N) : gzst :=
  GzReadLoopDS.eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc).



Lemma psiL_eof_err : forall g alloc, INVW g -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = true ->
  (gz_how g =? GZIP) && (gz_err g =? Z_OK) = true ->
  GzReadRunL.gz_psiL (GzReadLoopDS.eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc))
  <= GzReadRunL.gz_psiL g.
Proof.
  intros g alloc _ EE EG.
  change (GzReadLoopDS.eofres (gz_error_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) alloc))
    with (eof_err_res g alloc).
  assert (Ph : GzReadRun.gz_phi (eof_err_res g alloc) = GzReadRun.gz_phi g) by (destruct alloc; reflexivity).
  assert (Av : gz_avail_in (eof_err_res g alloc) = gz_avail_in g) by (destruct alloc; reflexivity).
  assert (Eo : gz_eof (eof_err_res g alloc) = gz_eof g) by (destruct alloc; reflexivity).
  assert (AtE : GzReadRun.gz_atE (eof_err_res g alloc) = true) by (unfold GzReadRun.gz_atE; rewrite Eo, Av; exact EE).
  assert (Av0 : (gz_avail_in (eof_err_res g alloc) =? 0) = true)
    by (rewrite Av; apply andb_true_iff in EE as [_ E2]; exact E2).
  assert (ME : GzReadRunL.gz_mpL (eof_err_res g alloc) <= 1).
  { unfold GzReadRunL.gz_mpL. rewrite AtE, Av0, orb_true_r.
    destruct (GzReadM.gz_serious (eof_err_res g alloc)); destruct (gz_again (eof_err_res g alloc) =? 0); cbv iota; lia. }
  assert (MG : GzReadRunL.gz_mpL g = 1).
  { apply andb_true_iff in EG as [_ EO]. apply Z.eqb_eq in EO.
    assert (AG : GzReadRun.gz_atE g = true) by exact EE.
    unfold GzReadRunL.gz_mpL, GzReadM.gz_serious. rewrite EO, Z.eqb_refl, AG. reflexivity. }
  unfold GzReadRunL.gz_psiL. rewrite Ph, MG. pose proof ME. unfold GzReadRunL.gz_psiL in *. lia.
Qed.

 
Section SkipW.
  Hypothesis PDL : GzReadRunL.gz_fetch_runPdL_stmt.

  Lemma fetch_inst : forall f g, INVW g -> gz_have g = 0 -> (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = false ->
    GzRunFacts.gz_runLd
      (fun r => if GzReadRun.gz_exitR r then GzReadRunL.gz_psiL g else GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL (snd r))
      5 ZHooksD.G0
      (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (gz_blks g)
      (fun r kept => GzReadRun.rrelI INVW g r kept
                     /\ (GzReadRun.gz_exitR r = false -> GzReadRunL.gz_psiL (snd r) <= GzReadRunL.gz_psiL g)).
  Proof using PDL.
    intros f g [[R M] W] H0 NE.
    assert (RI : GzReadRun.gz_rinvE g) by exact (conj (conj R H0) M).
    eapply GzRunFacts.gz_runLd_weaken; [| | | exact (PDL g f RI W)].
    - intros r. unfold GzReadRunL.gz_fetch_nL, GzReadRun.gz_chg, GzReadRun.gz_atE. rewrite NE, Bool.andb_false_r.
      destruct (GzReadRun.gz_exitR r); cbn [andb]; lia.
    - lia.
    - intros r kept (((RH & P & S) & RW) & PL & _ & _). split; [exact (conj (conj RH RW) (conj P S)) | exact PL].
  Qed.

   
  Theorem gz_skip_runW_of_PdL : GzReadRun.gz_skip_runW_stmt.
  Proof using PDL.
    intros g f HR HW.
    pose proof (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f
                  GzReadRunL.gz_psiL INVW (fetch_inst f) INVW_msgok INVW_path INVW_skip_have psiL_skip_have
                  psiL_nonneg psiL_eofmsg INVW_have_nonneg INVW_eof INVW_eof_err f g (conj HR HW)) as H.
    pose proof (psiL_range g) as PR.
    eapply GzRunFacts.gz_runL_weaken; [| | | exact H]; [lia | lia |].
    intros r kept ([RH RW] & P & S). exact (conj (conj RH (conj P S)) RW).
  Qed.

  

  Theorem gz_skip_runWd_of_PdL : forall g f, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
    GzRunFacts.gz_runLd (GzReadLoopDS.nsk GzReadRunL.gz_psiL g) (GzReadRunL.gz_psiL g + 1) ZHooksD.G0
      (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g)
      (gz_blks g) (GzReadRun.rrelI INVW g).
  Proof using PDL.
    intros g f HR HW.
    exact (GzReadLoopDS.gz_skip_loop_runLd (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f
             GzReadRunL.gz_psiL INVW (fetch_inst f) INVW_msgok INVW_path INVW_skip_have psiL_skip_have
             INVW_have_nonneg INVW_eof INVW_eof_err psiL_ge0 psiL_eofres psiL_eof_err f g (conj HR HW)).
  Qed.
End SkipW.
