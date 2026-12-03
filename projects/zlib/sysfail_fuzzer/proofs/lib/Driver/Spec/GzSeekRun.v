(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS GzRunS GzRunFacts GzRunNoWf GzErrorRun
  GzOpenRunNoWf GzSeekM.
Import ListNotations.
Open Scope Z_scope.

 
Definition gzseek_rel : (Z * gzst) -> list N -> Prop := fun res kept => Permutation (gz_blks (snd res)) kept.

Definition gzseek_run_nowf_stmt : Prop :=
  forall garb g off wh own, Permutation (gz_blks g) own ->
    GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzSeekM.gzseek_m hk g off wh) own gzseek_rel.

Definition gzrewind_run_nowf_stmt : Prop :=
  forall garb g own, Permutation (gz_blks g) own ->
    GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzSeekM.gzrewind_m hk g) own gzseek_rel.

 
 
 
Lemma blks_seek_tail : forall g pos, gz_blks (snd (GzSeekM.gz_seek_tail g pos)) = gz_blks g.
Proof.
  intros g pos. unfold GzSeekM.gz_seek_tail, GzSeekM.gz_seek_skip.
  destruct (gz_mode g =? GZ_READ); destruct g; reflexivity.
Qed.

Lemma blks_seek_copy : forall g pos, gz_blks (GzSeekM.gz_seek_copy g pos) = GzErrorRun.gz_blks_nomsg g.
Proof. intros g pos. destruct g; reflexivity. Qed.

Lemma blks_reset : forall g, gz_blks (gz_reset_m g) = GzErrorRun.gz_blks_nomsg g.
Proof. intros g. destruct g; reflexivity. Qed.

 
Lemma plan_copy_err : forall g off wh disp pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos ->
  gz_err g <> Z_MEM_ERROR.
Proof.
  intros g off wh disp pos E. unfold GzSeekM.gzseek64_plan in E.
  destruct (negb ((gz_mode g =? GZ_READ) || (gz_mode g =? GZ_WRITE))); [discriminate|].
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? GzSeekM.Z_BUF_ERROR))) eqn:EE; [discriminate|].
  apply negb_false_iff, orb_true_iff in EE.
  unfold Z_MEM_ERROR, Z_OK, GzSeekM.Z_BUF_ERROR in *.
  destruct EE as [EE|EE]; apply Z.eqb_eq in EE; lia.
Qed.

Lemma rewind_ok_err : forall g, GzSeekM.gzrewind_ok g = true -> gz_err g <> Z_MEM_ERROR.
Proof.
  intros g E. unfold GzSeekM.gzrewind_ok in E. apply andb_prop in E as [_ E]. apply orb_true_iff in E.
  unfold Z_MEM_ERROR, Z_OK, GzSeekM.Z_BUF_ERROR in *.
  destruct E as [E|E]; apply Z.eqb_eq in E; lia.
Qed.

 
 
 
Lemma msg_free_run_nowf : forall garb g own, gz_err g <> Z_MEM_ERROR -> Permutation (gz_blks g) own ->
  GzRunNoWf.gz_runL_nowf 0 0 garb (fun hk => GzErrorS.gz_msg_free_h hk g) own
    (fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept).
Proof.
  intros garb g own NE P. unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
  destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
  - cbn [GzErrorRun.msgblk app] in PM. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
    eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
  - destruct (gz_err g =? Z_MEM_ERROR) eqn:EE; [apply Z.eqb_eq in EE; contradiction|].
    cbn [GzErrorRun.msgblk app] in PM.
    assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g))
      by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
    apply GzRunNoWf.gz_runL_free_nowf.
    + eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
    + pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
      apply Permutation_sym. exact P3.
Qed.

 
 
 
Theorem gzrewind_run_nowf : gzrewind_run_nowf_stmt.
Proof.
  intros garb g own P. unfold GzSeekM.gzrewind_m.
  destruct (GzSeekM.gzrewind_ok g) eqn:OK.
  - pose proof (rewind_ok_err g OK) as NE.
    eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
    apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation (gz_blks g) kept); [lia | |].
    + apply GzOpenRunNoWf.gz_runL_lseek_nowf. intros r. exact P.
    + intros r kept PK. destruct (r =? -1).
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. exact PK.
      * eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
        apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0)
          with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
        -- exact (msg_free_run_nowf garb g kept NE PK).
        -- intros [] kept2 PK2. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
           unfold gzseek_rel. cbn [snd]. rewrite blks_reset. exact PK2.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. exact P.
Qed.

Theorem gzseek_run_nowf : gzseek_run_nowf_stmt.
Proof.
  intros garb g off wh own P. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos] eqn:PL.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. exact P.
  - pose proof (plan_copy_err g off wh disp pos PL) as NE.
    eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
    apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0) with (R1 := fun _ kept => Permutation (gz_blks g) kept); [lia | |].
    + apply GzOpenRunNoWf.gz_runL_lseek_nowf. intros r. exact P.
    + intros r kept PK. destruct (r =? -1).
      * apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. exact PK.
      * eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
        apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0)
          with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
        -- exact (msg_free_run_nowf garb g kept NE PK).
        -- intros [] kept2 PK2. apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |].
           unfold gzseek_rel. cbn [snd]. rewrite blks_seek_copy. exact PK2.
  - eapply (GzRunNoWf.gz_runL_weaken_nowf (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
    apply (GzRunNoWf.gz_runL_bind_nowf 0 0 0 0) with (R1 := gzseek_rel); [lia | exact (gzrewind_run_nowf garb g own P) |].
    intros [rr g1] kept PK. unfold gzseek_rel in PK. cbn [snd] in PK. destruct (rr =? -1).
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. exact PK.
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold gzseek_rel. rewrite blks_seek_tail. exact PK.
  - apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia |]. unfold gzseek_rel. rewrite blks_seek_tail. exact P.
Qed.
