(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateApi2 DeflateHpk DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateLz Api14.    
Local Open Scope Z_scope.

Lemma dho_hpk : forall t n s s', hpk s' = hpk s -> ZtInvU.def_hdr_ok t n s -> ZtInvU.def_hdr_ok t n s'.
Proof.
  intros t n s s' E D. unfold ZtInvU.def_hdr_ok in *. rewrite (ZdHdrpU.hp_gh _ _ E).
  exact (ZdHdrpApiU.DEFF_hpk n _ s' s E D).
Qed.

Lemma dho_used : forall t n s s', ZtInvU.def_hdr_ok t n s ->
  HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead s)) s' -> ds_gzhead s' = ds_gzhead s ->
  Z.abs (ds_wrap s') = Z.abs (ds_wrap s) -> ZtInvU.def_hdr_ok t (Z.lor n DslZlib.DEF_USED) s'.
Proof.
  intros t n s s' D H G W. unfold ZtInvU.def_hdr_ok in *. rewrite G.
  exact (ZdHdrpApiU.DEFF_used_of n _ s s' D H W).
Qed.

 
Lemma dho_set_used : forall t n s, ZtInvU.def_hdr_ok t n s -> ZtInvU.def_hdr_ok t (Z.lor n DslZlib.DEF_USED) s.
Proof.
  intros t n s (H1 & H2 & H3). split; [exact H1 |]. split.
  - rewrite ZdHdrpApiU.wb_set. exact H2.
  - intros U. exfalso. exact (ZdHdrpApiU.used_set n U).
Qed.

 
Lemma dho_used_on : forall t n s s', ZtInvU.def_hdr_ok t n s -> Z.land n DslZlib.DEF_USED <> 0 ->
  HDRP (DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead s)) s' -> ds_gzhead s' = ds_gzhead s ->
  Z.abs (ds_wrap s') = Z.abs (ds_wrap s) -> ZtInvU.def_hdr_ok t n s'.
Proof.
  intros t n s s' (H1 & H2 & H3) U H G W. unfold ZtInvU.def_hdr_ok. rewrite G. split; [exact H |]. split.
  - rewrite W. exact H2.
  - intros U0. contradiction.
Qed.

 
Lemma dho_reset_state : forall t n s s', ZtInvU.def_hdr_ok t n s -> ZdHdrpApiU.RESET_OK s s' -> ZtInvU.def_hdr_ok t n s'.
Proof.
  intros t n s s' (H1 & H2 & H3) (S & W & G). unfold ZtInvU.def_hdr_ok. rewrite G.
  split; [destruct S as [I | (Gz & W2)]; [apply HDRP_init; exact I | apply HDRP_gzip; assumption] |]. split.
  - rewrite W. exact H2.
  - intros _. destruct S as [I | (Gz & _)]; [left; exact I | right; exact Gz].
Qed.

 
Lemma dho_reset_m131 : forall t n s zc, ZtInvU.def_hdr_ok t n s -> ZtInvU.def_hdr_ok t n (fst (deflateReset_m s zc)).
Proof.
  intros t n s zc D. destruct (ZdHdrpApiU.reset_m_ok s zc) as [(_ & K) | (_ & E)].
  - exact (dho_reset_state t n s _ D K).
  - rewrite E. exact (dho_hpk t n s _ (ZdHdrpApiU.hpk_set_strm s _) D).
Qed.

Lemma dho_resetkeep_m131 : forall t n s zc, ZtInvU.def_hdr_ok t n s -> ZtInvU.def_hdr_ok t n (fst (deflateResetKeep_m s zc)).
Proof.
  intros t n s zc D. destruct (ZdHdrpApiU.resetkeep_m_ok s zc) as [(_ & K) | (_ & E)].
  - exact (dho_reset_state t n s _ D K).
  - rewrite E. exact (dho_hpk t n s _ (ZdHdrpApiU.hpk_set_strm s _) D).
Qed.

 


 
Definition RESET_OK14 (s s' : deflate_state) : Prop :=
  (ds_status s' = INIT_STATE \/ (ds_status s' = GZIP_STATE /\ ds_wrap s' = 2))
  /\ Z.abs (ds_wrap s') = Z.abs (ds_wrap s) /\ ds_gzhead s' = 0.

 
Lemma rk14_keys : forall s, Deflate.deflateStateCheck s = false ->
  ds_status (fst (Api14.deflateResetKeep14 s)) = ds_status (fst (Deflate.deflateResetKeep s))
  /\ ds_wrap (fst (Api14.deflateResetKeep14 s)) = ds_wrap (fst (Deflate.deflateResetKeep s))
  /\ ds_gzhead (fst (Api14.deflateResetKeep14 s)) = 0.
Proof.
  intros s C. rewrite (Api14.deflateResetKeep_prefix s C). unfold Api14.deflateResetKeep14. rewrite C. cbv zeta. cbn [fst].
  generalize (Api14.rk_prefix s). intros x.
   
  pose proof (ZdHdrpApiU.hpk_tr_init (set_gzhead x 0)) as K1. pose proof (ZdHdrpApiU.hpk_tr_init x) as K0.
  lazymatch type of K1 with hpk ?a = _ => lazymatch type of K0 with hpk ?b = _ =>
    revert K1 K0; generalize a b; intros A B K1 K0 end end.
  pose proof (ZdHdrpU.hp_st _ _ K1) as S1. pose proof (ZdHdrpU.hp_wr _ _ K1) as W1. pose proof (ZdHdrpU.hp_gh _ _ K1) as G1.
  pose proof (ZdHdrpU.hp_st _ _ K0) as S0. pose proof (ZdHdrpU.hp_wr _ _ K0) as W0.
  split; [transitivity (ds_status A); [reflexivity|]; rewrite S1, S0; reflexivity|].
  split; [transitivity (ds_wrap A); [reflexivity|]; rewrite W1, W0; reflexivity|].
  transitivity (ds_gzhead A); [reflexivity| rewrite G1; reflexivity].
Qed.

Lemma resetkeep14_ok : forall s,
  (snd (Api14.deflateResetKeep14 s) = Z_OK /\ RESET_OK14 s (fst (Api14.deflateResetKeep14 s)))
  \/ (snd (Api14.deflateResetKeep14 s) = Z_STREAM_ERROR /\ fst (Api14.deflateResetKeep14 s) = s).
Proof.
  intros s. pose proof (ZdHdrpApiU.resetkeep_ok s) as R. pose proof (Api14.deflateResetKeep14_ret s) as RC.
  destruct (Deflate.deflateStateCheck s) eqn:C.
  - right. split; [exact RC|]. unfold Api14.deflateResetKeep14. rewrite C. reflexivity.
  - left. split; [exact RC|]. destruct (rk14_keys s C) as (KS & KW & KG).
    destruct R as [(_ & (S & W & _)) | (E & _)].
    + unfold RESET_OK14. rewrite KS, KW, KG. split; [exact S| split; [exact W| reflexivity]].
    + exfalso. rewrite (Api14.deflateResetKeep_prefix s C) in E. cbn [snd] in E. unfold Z_OK, Z_STREAM_ERROR in E. discriminate E.
Qed.

Lemma hpk_lm_init14 : forall y, hpk (Api14.lm_init14 y) = hpk y.
Proof.
  intros y. unfold Api14.lm_init14, Api14.lm_init14_c.
  destruct (DeflateLz.configuration_table (ds_level y)) as [[[g l] n] c]. cbv zeta.
   
  generalize (hpk_clear_hash (set_window_size y (2 * ds_w_size y))).
  generalize (DeflateLz.clear_hash (set_window_size y (2 * ds_w_size y))). intros ch Hc.
  transitivity (hpk ch); [reflexivity| rewrite Hc; reflexivity].
Qed.

Lemma reset14_ok : forall s,
  (snd (Api14.deflateReset14 s) = Z_OK /\ RESET_OK14 s (fst (Api14.deflateReset14 s)))
  \/ (snd (Api14.deflateReset14 s) = Z_STREAM_ERROR /\ fst (Api14.deflateReset14 s) = s).
Proof.
  intros s. unfold Api14.deflateReset14. pose proof (resetkeep14_ok s) as R.
  destruct (Api14.deflateResetKeep14 s) as [s1 r1]. cbn [fst snd] in R |- *.
  destruct R as [(E & (S & W & G)) | (E & E1)]; subst r1.
  - rewrite Z.eqb_refl. cbn [fst snd]. left. split; [reflexivity |]. unfold RESET_OK14.
    rewrite (ZdHdrpU.hp_st _ _ (hpk_lm_init14 s1)), (ZdHdrpU.hp_wr _ _ (hpk_lm_init14 s1)), (ZdHdrpU.hp_gh _ _ (hpk_lm_init14 s1)).
    exact (conj S (conj W G)).
  - change (Z_STREAM_ERROR =? Z_OK) with false. cbn [fst snd]. right. split; [reflexivity | exact E1].
Qed.

 
Lemma reset14_m_ok : forall s zc,
  (zr_rc (snd (Api14.deflateReset14_m s zc)) = Z_OK /\ RESET_OK14 s (fst (Api14.deflateReset14_m s zc)))
  \/ (zr_rc (snd (Api14.deflateReset14_m s zc)) = Z_STREAM_ERROR
      /\ fst (Api14.deflateReset14_m s zc) = set_strm s (cstrm_of_call zc)).
Proof.
  intros s zc. unfold Api14.deflateReset14_m. pose proof (reset14_ok (set_strm s (cstrm_of_call zc))) as R.
  destruct (Api14.deflateReset14 (set_strm s (cstrm_of_call zc))) as [s1 r1]. cbn [fst snd zr_rc zret_of_cs] in R |- *.
  destruct R as [(E & R) | (E & E1)]; [left | right]; split; [exact E | exact R | exact E | exact E1].
Qed.

Lemma resetkeep14_m_ok : forall s zc,
  (zr_rc (snd (Api14.deflateResetKeep14_m s zc)) = Z_OK /\ RESET_OK14 s (fst (Api14.deflateResetKeep14_m s zc)))
  \/ (zr_rc (snd (Api14.deflateResetKeep14_m s zc)) = Z_STREAM_ERROR
      /\ fst (Api14.deflateResetKeep14_m s zc) = set_strm s (cstrm_of_call zc)).
Proof.
  intros s zc. unfold Api14.deflateResetKeep14_m. pose proof (resetkeep14_ok (set_strm s (cstrm_of_call zc))) as R.
  destruct (Api14.deflateResetKeep14 (set_strm s (cstrm_of_call zc))) as [s1 r1]. cbn [fst snd zr_rc zret_of_cs] in R |- *.
  destruct R as [(E & R) | (E & E1)]; [left | right]; split; [exact E | exact R | exact E | exact E1].
Qed.

 
Lemma dho_reset_state14 : forall t n s s', ZtInvU.def_hdr_ok t n s -> RESET_OK14 s s' -> ZtInvU.def_hdr_ok t n s'.
Proof.
  intros t n s s' (H1 & H2 & H3) (S & W & G). unfold ZtInvU.def_hdr_ok. rewrite G.
  split; [destruct S as [I | (Gz & W2)]; [apply HDRP_init; exact I | apply HDRP_gzip; assumption] |]. split.
  - rewrite W. exact H2.
  - intros _. destruct S as [I | (Gz & _)]; [left; exact I | right; exact Gz].
Qed.

Lemma dho_reset_m : forall t n s zc, ZtInvU.def_hdr_ok t n s -> ZtInvU.def_hdr_ok t n (fst (Api14.deflateReset14_m s zc)).
Proof.
  intros t n s zc D. destruct (reset14_m_ok s zc) as [(_ & K) | (_ & E)].
  - exact (dho_reset_state14 t n s _ D K).
  - rewrite E. exact (dho_hpk t n s _ (ZdHdrpApiU.hpk_set_strm s _) D).
Qed.

Lemma dho_resetkeep_m : forall t n s zc, ZtInvU.def_hdr_ok t n s -> ZtInvU.def_hdr_ok t n (fst (Api14.deflateResetKeep14_m s zc)).
Proof.
  intros t n s zc D. destruct (resetkeep14_m_ok s zc) as [(_ & K) | (_ & E)].
  - exact (dho_reset_state14 t n s _ D K).
  - rewrite E. exact (dho_hpk t n s _ (ZdHdrpApiU.hpk_set_strm s _) D).
Qed.

 
Lemma reset_m_init : forall s zc, zr_rc (snd (Api14.deflateReset14_m s zc)) = Z_OK ->
  ds_status (fst (Api14.deflateReset14_m s zc)) = INIT_STATE \/ ds_status (fst (Api14.deflateReset14_m s zc)) = GZIP_STATE.
Proof.
  intros s zc R. destruct (reset14_m_ok s zc) as [(_ & (S & _)) | (R' & _)].
  - destruct S as [I | (Gz & _)]; [left; exact I | right; exact Gz].
  - rewrite R in R'. discriminate R'.
Qed.

Lemma resetkeep_m_init : forall s zc, zr_rc (snd (Api14.deflateResetKeep14_m s zc)) = Z_OK ->
  ds_status (fst (Api14.deflateResetKeep14_m s zc)) = INIT_STATE \/ ds_status (fst (Api14.deflateResetKeep14_m s zc)) = GZIP_STATE.
Proof.
  intros s zc R. destruct (resetkeep14_m_ok s zc) as [(_ & (S & _)) | (R' & _)].
  - destruct S as [I | (Gz & _)]; [left; exact I | right; exact Gz].
  - rewrite R in R'. discriminate R'.
Qed.



Lemma reset_m_gzhead : forall s zc,
  ds_gzhead (fst (Api14.deflateReset14_m s zc)) = ds_gzhead s \/ ds_gzhead (fst (Api14.deflateReset14_m s zc)) = 0.
Proof.
  intros s zc. destruct (reset14_m_ok s zc) as [(_ & (_ & _ & G)) | (_ & E)]; [right; exact G|].
  left. rewrite E. exact (ZdHdrpU.hp_gh _ _ (ZdHdrpApiU.hpk_set_strm s _)).
Qed.
Lemma resetkeep_m_gzhead : forall s zc,
  ds_gzhead (fst (Api14.deflateResetKeep14_m s zc)) = ds_gzhead s \/ ds_gzhead (fst (Api14.deflateResetKeep14_m s zc)) = 0.
Proof.
  intros s zc. destruct (resetkeep14_m_ok s zc) as [(_ & (_ & _ & G)) | (_ & E)]; [right; exact G|].
  left. rewrite E. exact (ZdHdrpU.hp_gh _ _ (ZdHdrpApiU.hpk_set_strm s _)).
Qed.
 
Lemma reset_any_gzhead : forall (full : bool) s zc s' zr,
  (if full then Api14.deflateReset14_m s zc else Api14.deflateResetKeep14_m s zc) = (s', zr) ->
  ds_gzhead s' = ds_gzhead s \/ ds_gzhead s' = 0.
Proof.
  intros [|] s zc s' zr E; [pose proof (reset_m_gzhead s zc) as G| pose proof (resetkeep_m_gzhead s zc) as G];
    rewrite E in G; exact G.
Qed.

 
Lemma hpk_prime14 : forall s bits value, hpk (fst (Api14.deflatePrime14_m s bits value)) = hpk s.
Proof.
  intros s bits value. unfold Api14.deflatePrime14_m.
  destruct (Deflate.deflateStateCheck s); [reflexivity |]. destruct (orb _ _); [reflexivity |]. cbv zeta.
  assert (P : hpk (Api14.pend_to_start s) = hpk s) by (unfold Api14.pend_to_start; destruct (negb _); reflexivity).
  destruct (_ <? _); cbn [fst]; [exact P|]. rewrite ZdHdrpApiU.hpk_prime_loop. exact P.
Qed.

 
Lemma dho_set_n : forall t n n' s, ZtInvU.def_hdr_ok t n s -> DslZlib.WB_OF n' = DslZlib.WB_OF n ->
  (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE) -> ZtInvU.def_hdr_ok t n' s.
Proof.
  intros t n n' s (H1 & H2 & H3) WB S. split; [exact H1 |]. split.
  - rewrite WB. exact H2.
  - intros _. exact S.
Qed.



Lemma dho_newrec : forall t n s s', ZtInvU.def_hdr_ok t n s -> (Z.land n DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF n <= 15) ->
  ds_status s' = ds_status s -> ds_wrap s' = ds_wrap s -> ZtInvU.def_hdr_ok t n s'.
Proof.
  intros t n s s' (H1 & H2 & H3) C S W.
  assert (F : ds_wrap s = 2 -> ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE).
  { intros W2. destruct C as [U | L]; [exact (H3 U) |]. exfalso.
    assert (A : Z.abs (ds_wrap s) = 2) by (rewrite W2; reflexivity). specialize (H2 A). lia. }
  unfold ZtInvU.def_hdr_ok. split; [exact (ZdHdrpApiU.HDRP_rec _ _ s s' H1 S W F) |].
  rewrite S, W. split; [exact H2 | exact H3].
Qed.

 
Lemma wb_clear_used : forall n, DslZlib.WB_OF (Z.land n (Z.lnot DslZlib.DEF_USED)) = DslZlib.WB_OF n.
Proof. exact ZdHdrpApiU.wb_clear. Qed.
