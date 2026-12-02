(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimArms2 — the remaining arms that are frames of the limit. *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Monad Specs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase LimFrame LimArmsBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

Lemma lc_write_spec : forall fd buf count,
  lim_frame m_vm (write_spec fd buf count).
Proof. intros; unfold write_spec; lim_rw_walk. Qed.

Lemma lc_readv_spec : forall fd iov iovcnt,
  lim_frame m_vm (readv_spec fd iov iovcnt).
Proof. intros; unfold readv_spec; lim_walk. Qed.

Lemma lc_writev_spec : forall fd iov iovcnt,
  lim_frame m_vm (writev_spec fd iov iovcnt).
Proof. intros; unfold writev_spec; lim_rw_walk. Qed.

Lemma lc_pread64_spec : forall fd buf count pos,
  lim_frame m_vm (pread64_spec fd buf count pos).
Proof. intros; unfold pread64_spec; lim_rw_walk. Qed.

Lemma lc_pwrite64_spec : forall fd buf count pos,
  lim_frame m_vm (pwrite64_spec fd buf count pos).
Proof. intros; unfold pwrite64_spec; lim_rw_walk. Qed.

Lemma lc_pwritev2_spec : forall fd iov iovcnt pos_l pos_h flags,
  lim_frame m_vm (pwritev2_spec fd iov iovcnt pos_l pos_h flags).
Proof. intros; unfold pwritev2_spec; lim_rw_walk. Qed.

(* ---- fs/select.c ---- *)
Lemma lc_pselect6_spec : forall n32 inp outp exp tsp sig,
  lim_frame m_vm (pselect6_spec n32 inp outp exp tsp sig).
Proof. intros; unfold pselect6_spec; lim_walk. Qed.

Lemma lc_ppoll_spec : forall ufds nfds tsp sig sigsetsize,
  lim_frame m_vm (ppoll_spec ufds nfds tsp sig sigsetsize).
Proof. intros; unfold ppoll_spec; lim_walk. Qed.

(* ---- fs/stat.c ---- *)
Lemma lc_readlinkat_spec : forall dirfd pathp buf bufsiz,
  lim_frame m_vm (readlinkat_spec dirfd pathp buf bufsiz).
Proof. intros; unfold readlinkat_spec; lim_at_walk. Qed.

Lemma lc_newfstatat_spec : forall dirfd pathp statbuf flag,
  lim_frame m_vm (newfstatat_spec dirfd pathp statbuf flag).
Proof.
  intros.
  assert (Hc : lim_frame m_vm (newfstatat_core_spec dirfd pathp statbuf flag))
    by (unfold newfstatat_core_spec; lim_at_walk).
  unfold newfstatat_spec. apply lc_bind; [lim_walk | intros x; cbv beta].
  destruct (statat_getname_runs x pathp flag); [apply lc_getname_refusals|];
    lim_walk.
Qed.

Lemma lc_fstat_spec : forall fd statbuf, lim_frame m_vm (fstat_spec fd statbuf).
Proof. intros; unfold fstat_spec; lim_walk. Qed.

(* ---- fs/sync.c ---- *)
Lemma lc_fsync_spec : forall fd, lim_frame m_vm (fsync_spec fd).
Proof. intros; unfold fsync_spec; lim_walk. Qed.

(* ---- fs/timerfd.c ---- *)
Lemma lc_timerfd_create_spec : forall clkid flags,
  lim_frame m_vm (timerfd_create_spec clkid flags).
Proof. intros; unfold timerfd_create_spec; lim_walk. Qed.

(* ---- kernel/exit.c ---- *)
Lemma lc_exit_spec : forall code, lim_frame m_vm (exit_spec code).
Proof. intros; unfold exit_spec; lim_walk. Qed.

Lemma lc_wait4_spec : forall upid stat_addr options rusage,
  lim_frame m_vm (wait4_spec upid stat_addr options rusage).
Proof. intros; unfold wait4_spec; lim_walk. Qed.

(* ---- kernel/fork.c ---- *)
Lemma lc_set_tid_address_spec : lim_frame m_vm set_tid_address_spec.
Proof. intros; unfold set_tid_address_spec; lim_walk. Qed.

Lemma lc_clone_spec : forall flags, lim_frame m_vm (clone_spec flags).
Proof. intros; unfold clone_spec; lim_walk. Qed.

Lemma lc_clone3_spec : forall uargs size,
  lim_frame m_vm (clone3_spec uargs size).
Proof. intros; unfold clone3_spec; lim_walk. Qed.

(* ---- kernel/futex/syscalls.c ---- *)
Lemma lc_futex_spec : forall uaddr op val utime,
  lim_frame m_vm (futex_spec uaddr op val utime).
Proof. intros; unfold futex_spec; lim_walk. Qed.

Lemma lc_set_robust_list_spec : forall len,
  lim_frame m_vm (set_robust_list_spec len).
Proof. intros; unfold set_robust_list_spec; lim_walk. Qed.

(* ---- kernel/time/hrtimer.c ---- *)
Lemma lc_nanosleep_spec : forall rqtp rmtp,
  lim_frame m_vm (nanosleep_spec rqtp rmtp).
Proof. intros; unfold nanosleep_spec; lim_walk. Qed.

(* ---- kernel/time/posix-timers.c ---- *)
Lemma lc_clock_gettime_spec : forall clkid tp,
  lim_frame m_vm (clock_gettime_spec clkid tp).
Proof. intros; unfold clock_gettime_spec; lim_walk. Qed.

Lemma lc_clock_getres_spec : forall clkid tp,
  lim_frame m_vm (clock_getres_spec clkid tp).
Proof. intros; unfold clock_getres_spec; lim_walk. Qed.

(* ---- kernel/time/time.c ---- *)
Lemma lc_gettimeofday_spec : forall tv tz,
  lim_frame m_vm (gettimeofday_spec tv tz).
Proof. intros; unfold gettimeofday_spec; lim_walk. Qed.

(* ---- kernel/sched/syscalls.c ---- *)
Lemma lc_sched_setscheduler_spec : forall pid policy param,
  lim_frame m_vm (sched_setscheduler_spec pid policy param).
Proof. intros; unfold sched_setscheduler_spec; lim_walk. Qed.

Lemma lc_sched_getaffinity_spec : forall len,
  lim_frame m_vm (sched_getaffinity_spec len).
Proof. intros; unfold sched_getaffinity_spec; lim_walk. Qed.

Lemma lc_sched_yield_spec : lim_frame m_vm sched_yield_spec.
Proof. intros; unfold sched_yield_spec; lim_walk. Qed.

(* ---- kernel/signal.c ---- *)
Lemma lc_tkill_spec : forall pid sig, lim_frame m_vm (tkill_spec pid sig).
Proof. intros; unfold tkill_spec; lim_walk. Qed.

Lemma lc_tgkill_spec : forall tgid pid sig,
  lim_frame m_vm (tgkill_spec tgid pid sig).
Proof. intros; unfold tgkill_spec; lim_walk. Qed.

Lemma lc_sigaltstack_spec : forall uss uoss,
  lim_frame m_vm (sigaltstack_spec uss uoss).
Proof. intros; unfold sigaltstack_spec; lim_walk. Qed.

Lemma lc_rt_sigaction_spec : forall sig act oact ss,
  lim_frame m_vm (rt_sigaction_spec sig act oact ss).
Proof. intros; unfold rt_sigaction_spec; lim_walk. Qed.

Lemma lc_rt_sigprocmask_spec : forall how nset oset ss,
  lim_frame m_vm (rt_sigprocmask_spec how nset oset ss).
Proof. intros; unfold rt_sigprocmask_spec; lim_walk. Qed.

(* ---- kernel/groups.c ---- *)
Lemma lc_getgroups_spec : forall gidsetsize,
  lim_frame m_vm (getgroups_spec gidsetsize).
Proof. intros; unfold getgroups_spec; lim_walk. Qed.

Lemma lc_setgroups_spec : lim_frame m_vm setgroups_spec.
Proof. intros; unfold setgroups_spec; lim_walk. Qed.

(* ---- kernel/sys.c ---- *)
Lemma lc_setid_spec : forall get put user v,
  lim_frame m_vm (setid_spec get put user v).
Proof. intros; unfold setid_spec; lim_walk. Qed.

Lemma lc_setresid_spec : forall get put user r e s,
  lim_frame m_vm (setresid_spec get put user r e s).
Proof. intros; unfold setresid_spec; lim_walk. Qed.

Lemma lc_setsid_spec : lim_frame m_vm setsid_spec.
Proof. intros; unfold setsid_spec; lim_walk. Qed.

Lemma lc_uname_spec : forall name, lim_frame m_vm (uname_spec name).
Proof. intros; unfold uname_spec; lim_walk. Qed.

Lemma lc_prctl_spec : forall option_ arg2,
  lim_frame m_vm (prctl_spec option_ arg2).
Proof. intros; unfold prctl_spec; lim_walk. Qed.

Lemma lc_getpid_spec : lim_frame m_vm getpid_spec.
Proof. intros; unfold getpid_spec; lim_walk. Qed.

Lemma lc_getid_spec : forall sel, lim_frame m_vm (getid_spec sel).
Proof. intros; unfold getid_spec; lim_walk. Qed.

Lemma lc_gettid_spec : lim_frame m_vm gettid_spec.
Proof. intros; unfold gettid_spec; lim_walk. Qed.

Lemma lc_prlimit64_spec : forall pid resource new_rlim old_rlim,
  lim_frame m_vm (prlimit64_spec pid resource new_rlim old_rlim).
Proof. intros; unfold prlimit64_spec; lim_walk. Qed.

(* ---- net/socket.c ---- *)
Lemma lc_socket_spec : forall domain type protocol,
  lim_frame m_vm (socket_spec domain type protocol).
Proof. intros; unfold socket_spec; lim_walk. Qed.

Lemma lc_socketpair_spec : forall family type protocol sv,
  lim_frame m_vm (socketpair_spec family type protocol sv).
Proof. intros; unfold socketpair_spec; lim_walk. Qed.

Lemma lc_bind_spec : forall fd addrp addrlen,
  lim_frame m_vm (bind_spec fd addrp addrlen).
Proof. intros; unfold bind_spec; lim_walk. Qed.

Lemma lc_listen_spec : forall fd backlog, lim_frame m_vm (listen_spec fd backlog).
Proof. intros; unfold listen_spec; lim_walk. Qed.

Lemma lc_accept4_spec : forall fd addrp addrlenp flags,
  lim_frame m_vm (accept4_spec fd addrp addrlenp flags).
Proof. intros; unfold accept4_spec; lim_walk. Qed.

Lemma lc_connect_spec : forall fd addrp addrlen,
  lim_frame m_vm (connect_spec fd addrp addrlen).
Proof. intros; unfold connect_spec; lim_walk. Qed.

Lemma lc_getsockname_spec : forall fd, lim_frame m_vm (getsockname_spec fd).
Proof. intros; unfold getsockname_spec; lim_walk. Qed.

Lemma lc_getpeername_spec : forall fd, lim_frame m_vm (getpeername_spec fd).
Proof. intros; unfold getpeername_spec; lim_walk. Qed.

Lemma lc_sendto_spec : forall fd buf count flags addrp addrlen,
  lim_frame m_vm (sendto_spec fd buf count flags addrp addrlen).
Proof. intros; unfold sendto_spec; lim_walk. Qed.

Lemma lc_recvfrom_spec : forall fd buf size,
  lim_frame m_vm (recvfrom_spec fd buf size).
Proof. intros; unfold recvfrom_spec; lim_walk. Qed.

Lemma lc_setsockopt_spec : forall fd level optlen,
  lim_frame m_vm (setsockopt_spec fd level optlen).
Proof. intros; unfold setsockopt_spec; lim_walk. Qed.

Lemma lc_getsockopt_spec : forall fd level optlenp,
  lim_frame m_vm (getsockopt_spec fd level optlenp).
Proof. intros; unfold getsockopt_spec; lim_walk. Qed.

Lemma lc_shutdown_spec : forall fd how, lim_frame m_vm (shutdown_spec fd how).
Proof. intros; unfold shutdown_spec; lim_walk. Qed.

Lemma lc_sendmsg_spec : forall fd msgp flags,
  lim_frame m_vm (sendmsg_spec fd msgp flags).
Proof. intros; unfold sendmsg_spec; lim_walk. Qed.

Lemma lc_recvmsg_spec : forall fd flags, lim_frame m_vm (recvmsg_spec fd flags).
Proof. intros; unfold recvmsg_spec; lim_walk. Qed.

(* ---- drivers/char/random.c ---- *)
Lemma lc_getrandom_spec : forall buf buflen flags,
  lim_frame m_vm (getrandom_spec buf buflen flags).
Proof. intros; unfold getrandom_spec; lim_walk. Qed.