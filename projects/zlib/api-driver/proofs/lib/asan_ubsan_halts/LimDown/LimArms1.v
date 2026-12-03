(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimArms1 — the file-system arms up to read are frames of the limit. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Monad Specs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase LimFrame LimArmsBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

(* ---- fs/d_path.c ---- *)
Lemma lc_getcwd_spec : forall buf size, lim_frame m_vm (getcwd_spec buf size).
Proof. intros; unfold getcwd_spec; lim_walk. Qed.

(* ---- fs/eventfd.c ---- *)
Lemma lc_eventfd2_spec : forall flags, lim_frame m_vm (eventfd2_spec flags).
Proof. intros; unfold eventfd2_spec; lim_walk. Qed.

(* ---- fs/eventpoll.c ---- *)
Lemma lc_epoll_create1_spec : forall flags,
  lim_frame m_vm (epoll_create1_spec flags).
Proof. intros; unfold epoll_create1_spec; lim_walk. Qed.

Lemma lc_epoll_ctl_spec : forall epfd op tfd event,
  lim_frame m_vm (epoll_ctl_spec epfd op tfd event).
Proof. intros; unfold epoll_ctl_spec; lim_walk. Qed.

Lemma lc_epoll_pwait_spec : forall epfd events maxevents sigmask sigsetsize,
  lim_frame m_vm (epoll_pwait_spec epfd events maxevents sigmask sigsetsize).
Proof. intros; unfold epoll_pwait_spec; lim_walk. Qed.

(* ---- fs/file.c ---- *)
Lemma lc_dup_spec : forall oldfd, lim_frame m_vm (dup_spec oldfd).
Proof. intros; unfold dup_spec; lim_walk. Qed.

Lemma lc_dup3_spec : forall oldfd newfd flags,
  lim_frame m_vm (dup3_spec oldfd newfd flags).
Proof. intros; unfold dup3_spec; lim_walk. Qed.

(* ---- fs/fcntl.c ---- *)
Lemma lc_fcntl_spec : forall fd cmd a, lim_frame m_vm (fcntl_spec fd cmd a).
Proof. intros; unfold fcntl_spec; lim_walk. Qed.

(* ---- fs/ioctl.c ---- *)
Lemma lc_ioctl_spec : forall fd req, lim_frame m_vm (ioctl_spec fd req).
Proof. intros; unfold ioctl_spec; lim_walk. Qed.

(* ---- fs/locks.c ---- *)
Lemma lc_flock_spec : forall fd cmd, lim_frame m_vm (flock_spec fd cmd).
Proof. intros; unfold flock_spec; lim_walk. Qed.

(* ---- fs/namei.c ---- *)
Lemma lc_mkdirat_spec : forall dirfd pathp,
  lim_frame m_vm (mkdirat_spec dirfd pathp).
Proof. intros; unfold mkdirat_spec; lim_at_walk. Qed.

Lemma lc_unlinkat_spec : forall dirfd pathp flags,
  lim_frame m_vm (unlinkat_spec dirfd pathp flags).
Proof. intros; unfold unlinkat_spec; lim_at_walk. Qed.

(* ---- fs/open.c ---- *)
Lemma lc_ftruncate_spec : forall fd len, lim_frame m_vm (ftruncate_spec fd len).
Proof. intros; unfold ftruncate_spec; lim_walk. Qed.

Lemma lc_faccessat_spec : forall dirfd pathp mode,
  lim_frame m_vm (faccessat_spec dirfd pathp mode).
Proof. intros; unfold faccessat_spec; lim_at_walk. Qed.

Lemma lc_faccessat2_spec : forall dirfd pathp mode flags,
  lim_frame m_vm (faccessat2_spec dirfd pathp mode flags).
Proof. intros; unfold faccessat2_spec; lim_at_walk. Qed.

Lemma lc_openat_spec : forall dirfd pathp flags,
  lim_frame m_vm (openat_spec dirfd pathp flags).
Proof.
  intros.
  assert (Hc : lim_frame m_vm (openat_core_spec dirfd pathp flags)).
  { unfold openat_core_spec. apply lim_frame_of_at.
    apply lim_at_if; [apply lim_at_const; solve [lim_walk] |].
    apply (lim_at_if_fds (fun i fds => openat_name_fetched i pathp && lowest_fd_none fds)).
    - apply lim_at_unused_fd_none.
    - apply lim_at_walk_refusals. apply lim_at_of_frame. lim_walk. }
  unfold openat_spec. apply lc_bind; [lim_walk | intros x; cbv beta].
  apply lc_getname_refusals. lim_walk.
Qed.

Lemma lc_close_spec : forall fd, lim_frame m_vm (close_spec fd).
Proof. intros; unfold close_spec; lim_walk. Qed.

(* ---- fs/pipe.c ---- *)
Lemma lc_pipe2_spec : forall fildes flags,
  lim_frame m_vm (pipe2_spec fildes flags).
Proof. intros; unfold pipe2_spec; lim_walk. Qed.

(* ---- fs/readdir.c ---- *)
Lemma lc_getdents64_spec : forall fd count,
  lim_frame m_vm (getdents64_spec fd count).
Proof. intros; unfold getdents64_spec; lim_walk. Qed.

(* ---- fs/read_write.c ---- *)
Lemma lc_lseek_spec : forall fd off whence,
  lim_frame m_vm (lseek_spec fd off whence).
Proof. intros; unfold lseek_spec; lim_walk. Qed.

Lemma lc_read_spec : forall fd buf count, lim_frame m_vm (read_spec fd buf count).
Proof. intros; unfold read_spec; lim_walk. Qed.
