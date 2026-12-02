(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzRunNoWf GzErrorRun GzqS GzqM.
Import ListNotations.
Open Scope Z_scope.

 
Definition gzclearerr_rel (g : gzst) : gzst -> list N -> Prop :=
  fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = GzqS.gz_clearerr_m g.

 
Definition gzclearerr_run_stmt : Prop :=
  forall garb g own, (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) -> Permutation (gz_blks g) own ->
    GzRunFacts.gz_runL 0 0 garb (fun hk => GzqM.gzclearerr_hm hk g) own (gzclearerr_rel g).

 
Definition gzclearerr_run_nowf_stmt : Prop :=
  forall garb g own, (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) -> Permutation (gz_blks g) own ->
    GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzqM.gzclearerr_hm hk g) own (gzclearerr_rel g).

 
 
 
Lemma clearerr_eof_err_msg_blks : forall g,
  gz_err (GzqS.gz_clearerr_eof g) = gz_err g /\ gz_msg (GzqS.gz_clearerr_eof g) = gz_msg g
  /\ gz_blks (GzqS.gz_clearerr_eof g) = gz_blks g.
Proof. intros g. unfold GzqS.gz_clearerr_eof. destruct (gz_mode g =? GZ_READ); repeat split; reflexivity. Qed.

Lemma gzclearerr_run : gzclearerr_run_stmt.
Proof.
  intros garb g own HA P. unfold GzqM.gzclearerr_hm.
  destruct (GzqS.gz_valid g) eqn:GV.
  - destruct (clearerr_eof_err_msg_blks g) as (E1 & E2 & E3).
    assert (HA' : gz_err (GzqS.gz_clearerr_eof g) = Z_MEM_ERROR -> gz_msg (GzqS.gz_clearerr_eof g) = GzNoMsg)
      by (rewrite E1, E2; exact HA).
    assert (P' : Permutation (gz_blks (GzqS.gz_clearerr_eof g)) own) by (rewrite E3; exact P).
    eapply (GzRunFacts.gz_runL_weaken 0 0 0 0);
      [lia | lia | | exact (GzErrorRun.gz_error_none_runL garb (GzqS.gz_clearerr_eof g) Z_OK own HA' P')].
    intros g1 kept [Pk E]. split; [exact Pk|]. rewrite E. unfold GzqS.gz_clearerr_m. rewrite GV. reflexivity.
  - apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact P|].
    unfold GzqS.gz_clearerr_m. rewrite GV. reflexivity.
Qed.

 
Local Lemma gzq_error_none_runL_nowf : forall garb g err own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzErrorS.gz_error_h hk g err None) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g err None None).
Proof.
  intros garb g err own HA P. unfold GzErrorS.gz_error_h.
  eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
  apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0)
    with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [GzErrorRun.msgblk app] in PM. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [GzErrorRun.msgblk app] in PM.
        assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g))
          by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunNoWf.gz_runL_free_nowf.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split.
    + cbn [gz_error_m]. eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK].
    + reflexivity.
Qed.

Lemma gzclearerr_run_nowf : gzclearerr_run_nowf_stmt.
Proof.
  intros garb g own HA P. unfold GzqM.gzclearerr_hm.
  destruct (GzqS.gz_valid g) eqn:GV.
  - destruct (clearerr_eof_err_msg_blks g) as (E1 & E2 & E3).
    assert (HA' : gz_err (GzqS.gz_clearerr_eof g) = Z_MEM_ERROR -> gz_msg (GzqS.gz_clearerr_eof g) = GzNoMsg)
      by (rewrite E1, E2; exact HA).
    assert (P' : Permutation (gz_blks (GzqS.gz_clearerr_eof g)) own) by (rewrite E3; exact P).
    eapply (GzRunNoWf.gz_runL_weaken_nowf 0 0 0 0);
      [lia | lia | | exact (gzq_error_none_runL_nowf garb (GzqS.gz_clearerr_eof g) Z_OK own HA' P')].
    intros g1 kept [Pk E]. split; [exact Pk|]. rewrite E. unfold GzqS.gz_clearerr_m. rewrite GV. reflexivity.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. split; [exact P|].
    unfold GzqS.gz_clearerr_m. rewrite GV. reflexivity.
Qed.
