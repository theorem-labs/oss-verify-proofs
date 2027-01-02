(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
Open Scope Z_scope.

 
Lemma gz_reset_m_WQ : forall g, OIdef.WQ g -> OIdef.WQ (gz_reset_m g).
Proof. intros g H. exact H. Qed.

Lemma gz_reset_m_GzUI : forall g, OIdef.GzUI g -> OIdef.GzUI (gz_reset_m g).
Proof. intros g H. exact H. Qed.

Lemma gz_reset_m_GzWB : forall g, OIdef.GzWB g -> OIdef.GzWB (gz_reset_m g).
Proof. intros g H. exact H. Qed.

Lemma gz_reset_m_copy0 : forall g, OIdef.GzCP0 (gz_reset_m g).
Proof. intros g _. reflexivity. Qed.

Lemma gz_reset_m_avail0 : forall g, gz_avail_in (gz_reset_m g) = 0.
Proof. intros g. reflexivity. Qed.

 
Lemma gz_reset_m_sz0 : forall g, gz_mode g = GZ_READ ->
  gz_size (gz_reset_m g) = 0 -> gz_how (gz_reset_m g) = LOOK /\ gz_again (gz_reset_m g) = 0.
Proof. intros g M _. cbn [gz_reset_m gz_how gz_again]. rewrite M, Z.eqb_refl. split; reflexivity. Qed.

 
Lemma gz_reset_m_eaR : forall g,
  gz_how (gz_reset_m g) <> COPY -> gz_eof (gz_reset_m g) <> 0 ->
  gz_again (gz_reset_m g) = 0 \/ gz_avail_in (gz_reset_m g) = 0.
Proof. intros g _ _. left. reflexivity. Qed.

 
Lemma gz_seek_copy_WQ : forall g pos, OIdef.WQ g -> OIdef.WQ (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos H. exact H. Qed.

Lemma gz_seek_copy_GzUI : forall g pos, OIdef.GzUI g -> OIdef.GzUI (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos H. exact H. Qed.

Lemma gz_seek_copy_GzWB : forall g pos, OIdef.GzWB g -> OIdef.GzWB (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos H. exact H. Qed.

Lemma gz_seek_copy_copy0 : forall g pos, OIdef.GzCP0 (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos _. reflexivity. Qed.

 
Lemma gz_seek_tail_WQ : forall g pos, OIdef.WQ g -> OIdef.WQ (snd (GzSeekM.gz_seek_tail g pos)).
Proof. intros g pos H. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g =? GZ_READ); exact H. Qed.

Lemma gz_seek_tail_GzUI : forall g pos, OIdef.GzUI g -> OIdef.GzUI (snd (GzSeekM.gz_seek_tail g pos)).
Proof. intros g pos H. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g =? GZ_READ); exact H. Qed.

Lemma gz_seek_tail_GzWB : forall g pos, OIdef.GzWB g -> OIdef.GzWB (snd (GzSeekM.gz_seek_tail g pos)).
Proof. intros g pos H. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g =? GZ_READ); exact H. Qed.

Lemma gz_seek_tail_copy0 : forall g pos, OIdef.GzCP0 g -> OIdef.GzCP0 (snd (GzSeekM.gz_seek_tail g pos)).
Proof. intros g pos H. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g =? GZ_READ); exact H. Qed.
