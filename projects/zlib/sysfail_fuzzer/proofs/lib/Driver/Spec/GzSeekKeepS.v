(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS GzSeekM SysReach.
Open Scope Z_scope.

 
Lemma gz_msg_free_h_sysreach : forall g, SysReach.gz_sysreach (fun hk => GzErrorS.gz_msg_free_h hk g).
Proof.
  intros g. unfold GzErrorS.gz_msg_free_h.
  destruct (gz_msg_freed g) as [b|]; [apply SysReach.gz_sysreach_free| apply SysReach.gz_sysreach_ret].
Qed.

Lemma gz_reset_m_mode : forall g, gz_mode (gz_reset_m g) = gz_mode g.
Proof. intros g. reflexivity. Qed.

Lemma gz_seek_copy_mode : forall g pos, gz_mode (GzSeekM.gz_seek_copy g pos) = gz_mode g.
Proof. intros g pos. reflexivity. Qed.

Lemma gz_seek_tail_mode : forall g pos, gz_mode (snd (GzSeekM.gz_seek_tail g pos)) = gz_mode g.
Proof. intros g pos. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g =? GZ_READ); reflexivity. Qed.

Lemma gzrewind_m_runkeep : forall g, SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzSeekM.gzrewind_m hk g).
Proof.
  intros g. unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g).
  - apply SysReach.gz_runkeep_bind_const; [apply SysReach.gz_sysreach_lseek| intros r].
    destruct (r =? -1); [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply SysReach.gz_runkeep_bind_const; [apply gz_msg_free_h_sysreach| intros u].
    apply SysReach.gz_runkeep_ret. exact (gz_reset_m_mode g).
  - apply SysReach.gz_runkeep_ret. reflexivity.
Qed.

Lemma gzseek64_m_runkeep : forall g offset whence,
  SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzSeekM.gzseek64_m hk g offset whence).
Proof.
  intros g offset whence. unfold GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g offset whence) as [|disp pos|pos|pos].
  - apply SysReach.gz_runkeep_ret. reflexivity.
  - apply SysReach.gz_runkeep_bind_const; [apply SysReach.gz_sysreach_lseek| intros r].
    destruct (r =? -1); [apply SysReach.gz_runkeep_ret; reflexivity|].
    apply SysReach.gz_runkeep_bind_const; [apply gz_msg_free_h_sysreach| intros u].
    apply SysReach.gz_runkeep_ret. exact (gz_seek_copy_mode g pos).
  - apply (SysReach.gz_runkeep_bind (gz_mode g) snd snd); [apply gzrewind_m_runkeep| intros [rr g1] M].
    cbn [snd] in M. cbv beta iota.
    destruct (rr =? -1); apply SysReach.gz_runkeep_ret; [exact M| rewrite gz_seek_tail_mode; exact M].
  - apply SysReach.gz_runkeep_ret. exact (gz_seek_tail_mode g pos).
Qed.

Lemma gzseek_m_runkeep : forall g offset whence,
  SysReach.gz_runkeep (gz_mode g) snd (fun hk => GzSeekM.gzseek_m hk g offset whence).
Proof. intros g offset whence. exact (gzseek64_m_runkeep g offset whence). Qed.
