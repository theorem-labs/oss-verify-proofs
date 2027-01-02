(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.    
Import ListNotations.
Open Scope Z_scope.

 
Definition msgblk (m : gzmsg) : list N := match m with GzMsg b _ => [b] | GzNoMsg => [] end.
Definition gz_blks_nomsg (g : gzst) : list N :=
  [gz_self g; gz_path_blk g]
  ++ match gz_in g with Some (b, _) => [b] | None => [] end
  ++ match gz_out g with Some (b, _) => [b] | None => [] end
  ++ gz_strm_blks (gz_strm g).

Lemma perm_move5 : forall (a b c m s : list N), Permutation (a ++ b ++ c ++ m ++ s) (m ++ a ++ b ++ c ++ s).
Proof.
  intros a b c m s.
  replace (a ++ b ++ c ++ m ++ s) with ((a ++ b ++ c) ++ m ++ s) by (rewrite <- !app_assoc; reflexivity).
  replace (m ++ a ++ b ++ c ++ s) with (m ++ (a ++ b ++ c) ++ s) by (rewrite <- !app_assoc; reflexivity).
  apply Permutation_app_swap_app.
Qed.

Lemma gz_blks_msg : forall g, Permutation (gz_blks g) (msgblk (gz_msg g) ++ gz_blks_nomsg g).
Proof. intros g. unfold gz_blks, gz_blks_nomsg, msgblk. apply perm_move5. Qed.

Lemma blks_errmsg : forall e m g, Permutation (gz_blks (gz_set_errmsg e m g)) (msgblk m ++ gz_blks_nomsg g).
Proof. intros e m g. exact (gz_blks_msg (gz_set_errmsg e m g)). Qed.

 
Lemma gz_error_m_errmsg : forall g err msg alloc, exists e m, gz_error_m g err msg alloc = gz_set_errmsg e m g
  /\ (e = Z_MEM_ERROR -> m = GzNoMsg) /\ (forall b s, m = GzMsg b s -> alloc = Some b).
Proof.
  intros g err [s|] alloc; cbn [gz_error_m].
  - destruct (err =? Z_MEM_ERROR) eqn:EE.
    + exists err, GzNoMsg. split; [reflexivity|]. split; [reflexivity | intros b s' E; discriminate].
    + destruct alloc as [b|].
      * exists err, (GzMsg b (gz_path g ++ [58; 32] ++ s)). split; [reflexivity|].
        split; [intros E; rewrite E, Z.eqb_refl in EE; discriminate | intros b' s' E; injection E as <- _; reflexivity].
      * exists Z_MEM_ERROR, GzNoMsg. split; [reflexivity|]. split; [reflexivity | intros b s' E; discriminate].
  - exists err, GzNoMsg. split; [reflexivity|]. split; [reflexivity | intros b s' E; discriminate].
Qed.

 
Lemma gz_error_runL : forall garb g err msg own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  (forall s, msg = Some s -> forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
  GzRunFacts.gz_runL 1 1 garb (fun hk => GzErrorS.gz_error_h hk g err msg) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc).
Proof.
  intros garb g err msg own HA P RQ. unfold GzErrorS.gz_error_h.
  eapply (GzRunFacts.gz_runL_weaken (0 + 1) (0 + 1) 1 1); [lia | lia | intros a k H; exact H |].
  apply (GzRunFacts.gz_runL_bind 0 0 1 1) with (R1 := fun _ kept => Permutation (gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [msgblk app] in PM. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [msgblk app] in PM.
        assert (P2 : Permutation own (b :: gz_blks_nomsg g)) by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunFacts.gz_runL_free.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. destruct msg as [s|].
    + destruct (err =? Z_MEM_ERROR) eqn:EE.
      * eapply (GzRunFacts.gz_runL_weaken 0 0 1 1); [lia | lia | intros a k H; exact H |].
        apply GzRunFacts.gz_runL_ret; [lia | lia |]. split.
        -- cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply blks_errmsg | exact PK].
        -- exists None. cbn [gz_error_m]. rewrite EE. reflexivity.
      * eapply (GzRunFacts.gz_runL_weaken (1 + 0) (1 + 0) 1 1); [lia | lia | intros a k H; exact H |].
        apply (GzRunFacts.gz_runL_bind 1 1 0 0) with
          (R1 := fun r kept' => match r with None => kept' = kept
                               | Some (b, _) => kept' = kept ++ [b] end); [lia | |].
        -- apply GzRunFacts.gz_runL_malloc; [exact (RQ s eq_refl) | reflexivity | intros t; reflexivity].
        -- intros r kept' E. apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbn [option_map].
           destruct r as [[b f]|]; subst kept'.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply blks_errmsg|]. cbn [msgblk app].
                 eapply perm_trans; [apply Permutation_cons_append | apply Permutation_app_tail; exact PK].
              ** exists (Some b). reflexivity.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply blks_errmsg | exact PK].
              ** exists None. reflexivity.
    + eapply (GzRunFacts.gz_runL_weaken 0 0 1 1); [lia | lia | intros a k H; exact H |].
      apply GzRunFacts.gz_runL_ret; [lia | lia |]. split.
      * cbn [gz_error_m]. eapply perm_trans; [apply blks_errmsg | exact PK].
      * exists None. reflexivity.
Qed.

 
Lemma gz_error_none_runL : forall garb g err own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => GzErrorS.gz_error_h hk g err None) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g err None None).
Proof.
  intros garb g err own HA P. unfold GzErrorS.gz_error_h.
  eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
  apply (GzRunFacts.gz_runL_bind 0 0 0 0) with (R1 := fun _ kept => Permutation (gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [msgblk app] in PM. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [msgblk app] in PM.
        assert (P2 : Permutation own (b :: gz_blks_nomsg g)) by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunFacts.gz_runL_free.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. apply GzRunFacts.gz_runL_ret; [lia | lia |]. split.
    + cbn [gz_error_m]. eapply perm_trans; [apply blks_errmsg | exact PK].
    + reflexivity.
Qed.



Lemma gz_error_m_wokw : forall g err msg alloc,
  GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc (W & _ & B & C).
  destruct (gz_error_m_errmsg g err msg alloc) as (e & m & -> & HM & _).
  split; [exact W|]. split; [exact HM|]. split; [exact B | exact C].
Qed.
