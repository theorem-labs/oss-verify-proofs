(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzSeekM GzqS GzqM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzReadSzPf.
Import ListNotations.
Open Scope Z_scope.

 
Lemma SZ0_reset_m : forall g, SZ0 g -> SZ0 (gz_reset_m g).
Proof.
  intros g H Z. unfold gz_reset_m in *. destruct (gz_mode g =? GZ_READ); cbn in *;
    destruct (H Z) as (H1 & H2); split; first [reflexivity | assumption].
Qed.

Lemma SZ0_seek_copy : forall g pos, SZ0 g -> SZ0 (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos H. unfold SZ0, GzSeekM.gz_seek_copy in *. cbn. exact H. Qed.

Lemma SZ0_seek_tail : forall g pos, SZ0 g -> SZ0 (snd (GzSeekM.gz_seek_tail g pos)).
Proof.
  intros g pos H. unfold SZ0, GzSeekM.gz_seek_tail, GzSeekM.gz_seek_skip in *.
  destruct (gz_mode g =? GZ_READ); cbn; exact H.
Qed.

Lemma SZ0_skip_have : forall g, SZ0 g -> SZ0 (GzReadM.gz_skip_have_m g).
Proof. intros g H. unfold SZ0, GzReadM.gz_skip_have_m in *. cbn. exact H. Qed.

 
Lemma gzrewind_m_sz : forall garb g, SZ0 g -> pk (fun r => SZ0 (snd r)) (GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g).
Proof.
  intros garb g H. unfold GzSeekM.gzrewind_m.
  destruct (GzSeekM.gzrewind_ok g); [|apply pk_ret; exact H].
  apply pk_bind_any. intros r. destruct (r =? -1); [apply pk_ret; exact H|].
  apply pk_bind_any. intros _. apply pk_ret. exact (SZ0_reset_m g H).
Qed.

 
Lemma gzseek_m_sz : forall garb g offset whence, SZ0 g ->
  pk (fun r => SZ0 (snd r)) (GzSeekM.gzseek_m (ZHooksS.hooksS garb) g offset whence).
Proof.
  intros garb g offset whence H. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g offset whence) as [|disp pos|pos|pos].
  - apply pk_ret. exact H.
  - apply pk_bind_any. intros r. destruct (r =? -1); [apply pk_ret; exact H|].
    apply pk_bind_any. intros _. apply pk_ret. exact (SZ0_seek_copy g pos H).
  - eapply pk_bind; [apply gzrewind_m_sz; exact H | intros [rr g1] H1]. cbn [snd] in H1. cbv beta iota.
    destruct (rr =? -1); apply pk_ret; [exact H1 | exact (SZ0_seek_tail g1 pos H1)].
  - apply pk_ret. exact (SZ0_seek_tail g pos H).
Qed.

 
Lemma gzdirect_hm_sz : forall garb g, SZ0 g -> 0 < gz_want g ->
  pk (fun r => SZ0 (snd r)) (GzqM.gzdirect_hm (ZHooksS.hooksS garb) g).
Proof.
  intros garb g H W. unfold GzqM.gzdirect_hm.
  eapply pk_bind with (P1 := SZ0).
  - destruct (GzqS.gzdirect_looks g); [|apply pk_ret; exact H].
    eapply pk_bind; [apply (look_sz garb g H W) | intros rg ((S1 & _ & _) & _)].
    apply pk_ret. exact (SZ0_skip_have (snd rg) S1).
  - intros g1 S1. apply pk_ret. exact S1.
Qed.

 
Lemma gzrewind_m_SZ0 : forall garb g gh r gh', SZ0 g ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g gh = MRet (r, gh') -> SZ0 (snd r).
Proof. intros garb g gh r gh' H E. exact (gzrewind_m_sz garb g H gh r gh' E). Qed.

Lemma gzseek_m_SZ0 : forall garb g offset whence gh r gh', SZ0 g ->
  GzSeekM.gzseek_m (ZHooksS.hooksS garb) g offset whence gh = MRet (r, gh') -> SZ0 (snd r).
Proof. intros garb g offset whence gh r gh' H E. exact (gzseek_m_sz garb g offset whence H gh r gh' E). Qed.

Lemma gzdirect_hm_SZ0 : forall garb g gh r gh', SZ0 g -> 0 < gz_want g ->
  GzqM.gzdirect_hm (ZHooksS.hooksS garb) g gh = MRet (r, gh') -> SZ0 (snd r).
Proof. intros garb g gh r gh' H W E. exact (gzdirect_hm_sz garb g H W gh r gh' E). Qed.
