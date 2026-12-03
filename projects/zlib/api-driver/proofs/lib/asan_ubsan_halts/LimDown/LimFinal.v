(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimFinal — the syscall-layer hypotheses of [LimSim], discharged, and the theorem

    [arm_ok] is what one arm of [Sys.SyscallTable.spec_table] owes, at an
    input whose number is the arm's: an outcome survives raising the limit
    and keeps the limit; the run's invariant [Inv] ([WfInvariant.WF] and
    [WfInvariant.LZ_NZ]) survives the outcome; and where the budget mark
    [Run.alloc_budget_refused_b] is [false], an outcome at a raised limit
    is one at the model's own.  [table_ok] walks the table; the dispatcher
    lemmas and [must_exit_lim_down] follow. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Mm.Mmap Mm.Mremap Mm.Mprotect Mm.Madvise.
From LinuxProcessSemantics.EquivalenceDefinition Require Import MustExit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase LimFrame LimMm LimMmDown LimArmsBase LimArms1 LimArms2
  WfInvariant LimInv LimSim.
Import ListNotations.
Open Scope Z_scope.

Definition Inv (m : Model) : Prop := WF m /\ LZ_NZ m.

Definition arm_ok (a : SpecArm) : Prop := forall i, bv_unsigned (in_sysno i) = sa_no a ->
  (forall L m o, mlim m <= L -> sa_spec a i m o ->
     opres mlim (mlim m) o /\ sa_spec a i (with_lim L m) (outcome_with_lim L o))
  /\ (forall m eff m' evs, Inv m -> sa_spec a i m (Ok eff m' evs) -> Inv m')
  /\ (forall L m eff m' evs, Inv m -> alloc_budget_refused_b i m = false ->
        sa_spec a i (with_lim L m) (Ok eff m' evs) ->
        sa_spec a i m (Ok eff (with_lim (mlim m) m') evs)).

Lemma arm_of_frame : forall n (s : Sys SyscallEffect), lim_frame m_vm s -> arm_ok (mkSpecArm n s).
Proof.
  intros n s Hs i _. cbn [sa_spec]. split; [|split].
  - intros L m o _ H. exact (lim_frame_vm_lim s Hs L i m o H).
  - intros m eff m' evs [HW HZ] H. destruct (Hs 0 i m _ H) as [Ho _]. cbn in Ho.
    split; [exact (WF_of_vm_eq m m' Ho HW) | exact (LZ_NZ_of_vm_eq m m' Ho HZ)].
  - intros L m eff m' evs _ _ H. exact (lim_frame_back m_vm s Hs L i m eff m' evs H).
Qed.

Ltac arm_frame Lc := apply arm_of_frame; intros ? ? ? ? ?; eapply (Lc); eassumption.

(** Lowering back to the model's own limit. *)
Lemma back_eq : forall L m, with_lim (mlim m) (with_lim L m) = m.
Proof. intros. unfold mlim. apply with_lim_back. Qed.

Lemma abr_214 : forall i m, bv_unsigned (in_sysno i) = 214 ->
  alloc_budget_refused_b i m = brk_budget_refused_b m (in_arg i 0).
Proof. intros i m H. unfold alloc_budget_refused_b. rewrite H. reflexivity. Qed.
Lemma abr_216 : forall i m, bv_unsigned (in_sysno i) = 216 ->
  alloc_budget_refused_b i m
  = mremap_budget_refused_b (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3) m.
Proof. intros i m H. unfold alloc_budget_refused_b. rewrite H. reflexivity. Qed.
Lemma abr_222 : forall i m, bv_unsigned (in_sysno i) = 222 ->
  alloc_budget_refused_b i m
  = mmap_budget_refused_b (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3)
      (in_arg i 4) (in_arg i 5) m.
Proof. intros i m H. unfold alloc_budget_refused_b. rewrite H. reflexivity. Qed.
Lemma abr_226 : forall i m, bv_unsigned (in_sysno i) = 226 ->
  alloc_budget_refused_b i m = mprotect_budget_refused_b (in_arg i 0) (in_arg i 1) (in_arg i 2) m.
Proof. intros i m H. unfold alloc_budget_refused_b. rewrite H. reflexivity. Qed.

Lemma lz_of_frame : forall m m', m_vm_lazy m' = m_vm_lazy m -> LZ_NZ m -> LZ_NZ m'.
Proof. intros m m' E H a n Hin. rewrite E in Hin. exact (H a n Hin). Qed.

(** The [mremap] move gate, from the invariant. *)
Lemma mv_gate_inv : forall m old old_n dst new_n,
  Inv m ->
  (bv_unsigned dst mod page_size = 0)%Z ->
  (bv_unsigned new_n mod page_size = 0)%Z ->
  (0 < bv_unsigned new_n)%Z ->
  (bv_unsigned dst + bv_unsigned new_n <= alloc_top (m_vmmaps m))%Z ->
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) dst new_n = true ->
  mremap_move_budget_b m old old_n new_n = true ->
  mremap_final_budget_b m old old_n dst new_n = true.
Proof.
  intros m old old_n dst new_n [HW HZ]. exact (mremap_move_budget_admits_fresh_wf m old old_n dst new_n HW HZ).
Qed.

Ltac down_finish Hd :=
  rewrite back_eq in Hd; exact Hd.

Lemma arm_brk_ok : arm_ok (mkSpecArm 214 (fun i => brk_spec (in_arg i 0) i)).
Proof.
  intros i Hn. cbn [sa_spec sa_no] in *. split; [|split].
  - intros L m o HL H. exact (lm_brk_spec (in_arg i 0) L i m o HL H).
  - intros m eff m' evs [HW HZ] H. split.
    + exact (check_brk_WF _ _ _ _ _ (check_brk_complete_ok _ _ _ _ _ i H) HW).
    + exact (lzp_brk (in_arg i 0) i m eff m' evs HZ H).
  - intros L m eff m' evs _ Hmk H. rewrite (abr_214 i m Hn) in Hmk.
    assert (C : brk_budget_refused_b (with_lim (mlim m) (with_lim L m)) (in_arg i 0) = false)
      by (rewrite back_eq; exact Hmk).
    pose proof (proj2 (ld_brk_spec (in_arg i 0) (mlim m) i (with_lim L m) _ C H)) as Hd.
    down_finish Hd.
Qed.

Lemma arm_mprotect_ok : arm_ok (mkSpecArm 226
  (fun i => mprotect_spec (in_arg i 0) (in_arg i 1) (in_arg i 2) i)).
Proof.
  intros i Hn. cbn [sa_spec sa_no] in *. split; [|split].
  - intros L m o HL H. exact (lm_mprotect_spec _ _ _ L i m o HL H).
  - intros m eff m' evs [HW HZ] H. split.
    + exact (check_mprotect_WF _ _ _ _ _ _ _ (check_mprotect_complete_ok _ _ _ _ _ _ _ i H) HW).
    + exact (lzp_mprotect _ _ _ i m eff m' evs HZ H).
  - intros L m eff m' evs _ Hmk H. rewrite (abr_226 i m Hn) in Hmk.
    assert (C : mprotect_budget_refused_b (in_arg i 0) (in_arg i 1) (in_arg i 2)
                  (with_lim (mlim m) (with_lim L m)) = false)
      by (rewrite back_eq; exact Hmk).
    pose proof (proj2 (ld_mprotect_spec _ _ _ (mlim m) i (with_lim L m) _ C H)) as Hd.
    down_finish Hd.
Qed.

Lemma arm_mmap_ok : arm_ok (mkSpecArm 222 (fun i => mmap_spec (in_arg i 0) (in_arg i 1)
  (in_arg i 2) (in_arg i 3) (in_arg i 4) (in_arg i 5) i)).
Proof.
  intros i Hn. cbn [sa_spec sa_no] in *. split; [|split].
  - intros L m o HL H. exact (lm_mmap_spec _ _ _ _ _ _ L i m o HL H).
  - intros m eff m' evs [HW HZ] H. split.
    + exact (check_mmap_WF _ _ _ _ _ _ _ _ _ _ (check_mmap_complete_ok _ _ _ _ _ _ _ _ _ _ i H) HW).
    + exact (lzp_mmap _ _ _ _ _ _ i m eff m' evs HZ H).
  - intros L m eff m' evs _ Hmk H. rewrite (abr_222 i m Hn) in Hmk.
    assert (C : mmap_budget_refused_b (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3)
                  (in_arg i 4) (in_arg i 5) (with_lim (mlim m) (with_lim L m)) = false)
      by (rewrite back_eq; exact Hmk).
    pose proof (proj2 (ld_mmap_spec _ _ _ _ _ _ (mlim m) i (with_lim L m) _ C H)) as Hd.
    down_finish Hd.
Qed.

Lemma arm_mremap_ok : arm_ok (mkSpecArm 216
  (fun i => mremap_spec (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3) i)).
Proof.
  intros i Hn. cbn [sa_spec sa_no] in *. split; [|split].
  - intros L m o HL H. exact (lm_mremap_spec _ _ _ _ L i m o HL H).
  - intros m eff m' evs [HW HZ] H. split.
    + exact (check_mremap_WF _ _ _ _ _ _ _ _ (check_mremap_complete_ok _ _ _ _ _ _ _ _ i H) HW).
    + exact (lzp_mremap _ _ _ _ i m eff m' evs HZ H).
  - intros L m eff m' evs HI Hmk H. rewrite (abr_216 i m Hn) in Hmk.
    assert (C : mremap_budget_refused_b (in_arg i 0) (in_arg i 1) (in_arg i 2) (in_arg i 3)
                  (with_lim (mlim m) (with_lim L m)) = false
                /\ Inv (with_lim (mlim m) (with_lim L m)))
      by (rewrite back_eq; split; assumption).
    pose proof (proj2 (ld_mremap_spec Inv mv_gate_inv _ _ _ _ (mlim m) i (with_lim L m) _ C H)) as Hd.
    down_finish Hd.
Qed.

Lemma arm_munmap_ok : arm_ok (mkSpecArm 215 (fun i => munmap_spec (in_arg i 0) (in_arg i 1) i)).
Proof.
  intros i Hn. cbn [sa_spec sa_no] in *. split; [|split].
  - intros L m o HL H. exact (lc_munmap_spec _ _ L i m o H).
  - intros m eff m' evs [HW HZ] H. split.
    + exact (check_munmap_WF _ _ _ _ _ _ (check_munmap_complete_ok _ _ _ _ _ _ i H) HW).
    + exact (lzp_munmap _ _ i m eff m' evs HZ H).
  - intros L m eff m' evs _ _ H.
    exact (lim_frame_back mlim _ (lc_munmap_spec (in_arg i 0) (in_arg i 1)) L i m eff m' evs H).
Qed.

Lemma arm_madvise_ok : arm_ok (mkSpecArm 233
  (fun i => madvise_spec (in_arg i 0) (in_arg i 1) (int32 (in_arg i 2)) i)).
Proof.
  intros i Hn. cbn [sa_spec sa_no] in *. split; [|split].
  - intros L m o HL H. exact (lc_madvise_spec _ _ _ L i m o H).
  - intros m eff m' evs [HW HZ] H. split.
    + exact (check_madvise_WF _ _ _ _ _ _ _ (check_madvise_complete_ok _ _ _ _ _ _ _ i H) HW).
    + exact (lzp_madvise _ _ _ i m eff m' evs HZ H).
  - intros L m eff m' evs _ _ H.
    exact (lim_frame_back mlim _ (lc_madvise_spec _ _ _) L i m eff m' evs H).
Qed.

(** THE WALK over the table, in [spec_table]'s order.  An arm with no
    lemma fails here. *)
Lemma table_ok : Forall arm_ok spec_table.
Proof.
  unfold spec_table.
  repeat apply Forall_cons.
  - arm_frame constr:(lc_getcwd_spec).                (* 17 getcwd *)
  - arm_frame constr:(lc_eventfd2_spec).              (* 19 eventfd2 *)
  - arm_frame constr:(lc_epoll_create1_spec).         (* 20 epoll_create1 *)
  - arm_frame constr:(lc_epoll_ctl_spec).             (* 21 epoll_ctl *)
  - arm_frame constr:(lc_epoll_pwait_spec).           (* 22 epoll_pwait *)
  - arm_frame constr:(lc_dup_spec).                   (* 23 dup *)
  - arm_frame constr:(lc_dup3_spec).                  (* 24 dup3 *)
  - arm_frame constr:(lc_fcntl_spec).                 (* 25 fcntl *)
  - arm_frame constr:(lc_ioctl_spec).                 (* 29 ioctl *)
  - arm_frame constr:(lc_flock_spec).                 (* 32 flock *)
  - arm_frame constr:(lc_mkdirat_spec).               (* 34 mkdirat *)
  - arm_frame constr:(lc_unlinkat_spec).              (* 35 unlinkat *)
  - arm_frame constr:(lc_ftruncate_spec).             (* 46 ftruncate *)
  - arm_frame constr:(lc_faccessat_spec).             (* 48 faccessat *)
  - arm_frame constr:(lc_openat_spec).                (* 56 openat *)
  - arm_frame constr:(lc_close_spec).                 (* 57 close *)
  - arm_frame constr:(lc_pipe2_spec).                 (* 59 pipe2 *)
  - arm_frame constr:(lc_getdents64_spec).            (* 61 getdents64 *)
  - arm_frame constr:(lc_lseek_spec).                 (* 62 lseek *)
  - arm_frame constr:(lc_read_spec).                  (* 63 read *)
  - arm_frame constr:(lc_write_spec).                 (* 64 write *)
  - arm_frame constr:(lc_readv_spec).                 (* 65 readv *)
  - arm_frame constr:(lc_writev_spec).                (* 66 writev *)
  - arm_frame constr:(lc_pread64_spec).               (* 67 pread64 *)
  - arm_frame constr:(lc_pwrite64_spec).              (* 68 pwrite64 *)
  - arm_frame constr:(lc_pselect6_spec).              (* 72 pselect6 *)
  - arm_frame constr:(lc_ppoll_spec).                 (* 73 ppoll *)
  - arm_frame constr:(lc_readlinkat_spec).            (* 78 readlinkat *)
  - arm_frame constr:(lc_newfstatat_spec).            (* 79 newfstatat *)
  - arm_frame constr:(lc_fstat_spec).                 (* 80 fstat *)
  - arm_frame constr:(lc_fsync_spec).                 (* 82 fsync *)
  - arm_frame constr:(lc_fsync_spec).                 (* 83 fdatasync *)
  - arm_frame constr:(lc_timerfd_create_spec).        (* 85 timerfd_create *)
  - arm_frame constr:(lc_exit_spec).                  (* 93 exit *)
  - arm_frame constr:(lc_exit_spec).                  (* 94 exit_group *)
  - arm_frame constr:(lc_set_tid_address_spec).       (* 96 set_tid_address *)
  - arm_frame constr:(lc_futex_spec).                 (* 98 futex *)
  - arm_frame constr:(lc_set_robust_list_spec).       (* 99 set_robust_list *)
  - arm_frame constr:(lc_nanosleep_spec).             (* 101 nanosleep *)
  - arm_frame constr:(lc_clock_gettime_spec).         (* 113 clock_gettime *)
  - arm_frame constr:(lc_clock_getres_spec).          (* 114 clock_getres *)
  - arm_frame constr:(lc_sched_setscheduler_spec).    (* 119 sched_setscheduler *)
  - arm_frame constr:(lc_sched_getaffinity_spec).     (* 123 sched_getaffinity *)
  - arm_frame constr:(lc_sched_yield_spec).           (* 124 sched_yield *)
  - arm_frame constr:(lc_tkill_spec).                 (* 130 tkill *)
  - arm_frame constr:(lc_tgkill_spec).                (* 131 tgkill *)
  - arm_frame constr:(lc_sigaltstack_spec).           (* 132 sigaltstack *)
  - arm_frame constr:(lc_rt_sigaction_spec).          (* 134 rt_sigaction *)
  - arm_frame constr:(lc_rt_sigprocmask_spec).        (* 135 rt_sigprocmask *)
  - arm_frame constr:(lc_setid_spec).                 (* 144 setgid *)
  - arm_frame constr:(lc_setid_spec).                 (* 146 setuid *)
  - arm_frame constr:(lc_setresid_spec).              (* 147 setresuid *)
  - arm_frame constr:(lc_setresid_spec).              (* 149 setresgid *)
  - arm_frame constr:(lc_setsid_spec).                (* 157 setsid *)
  - arm_frame constr:(lc_getgroups_spec).             (* 158 getgroups *)
  - arm_frame constr:(lc_setgroups_spec).             (* 159 setgroups *)
  - arm_frame constr:(lc_uname_spec).                 (* 160 uname *)
  - arm_frame constr:(lc_prctl_spec).                 (* 167 prctl *)
  - arm_frame constr:(lc_gettimeofday_spec).          (* 169 gettimeofday *)
  - arm_frame constr:(lc_getpid_spec).                (* 172 getpid *)
  - arm_frame constr:(lc_getid_spec).                 (* 174 getuid *)
  - arm_frame constr:(lc_getid_spec).                 (* 175 geteuid *)
  - arm_frame constr:(lc_getid_spec).                 (* 176 getgid *)
  - arm_frame constr:(lc_getid_spec).                 (* 177 getegid *)
  - arm_frame constr:(lc_gettid_spec).                (* 178 gettid *)
  - arm_frame constr:(lc_socket_spec).                (* 198 socket *)
  - arm_frame constr:(lc_socketpair_spec).            (* 199 socketpair *)
  - arm_frame constr:(lc_bind_spec).                  (* 200 bind *)
  - arm_frame constr:(lc_listen_spec).                (* 201 listen *)
  - arm_frame constr:(lc_accept4_spec).               (* 202 accept *)
  - arm_frame constr:(lc_connect_spec).               (* 203 connect *)
  - arm_frame constr:(lc_getsockname_spec).           (* 204 getsockname *)
  - arm_frame constr:(lc_getpeername_spec).           (* 205 getpeername *)
  - arm_frame constr:(lc_sendto_spec).                (* 206 sendto *)
  - arm_frame constr:(lc_recvfrom_spec).              (* 207 recvfrom *)
  - arm_frame constr:(lc_setsockopt_spec).            (* 208 setsockopt *)
  - arm_frame constr:(lc_getsockopt_spec).            (* 209 getsockopt *)
  - arm_frame constr:(lc_shutdown_spec).              (* 210 shutdown *)
  - arm_frame constr:(lc_sendmsg_spec).               (* 211 sendmsg *)
  - arm_frame constr:(lc_recvmsg_spec).               (* 212 recvmsg *)
  - exact arm_brk_ok.                    (* 214 brk *)
  - exact arm_munmap_ok.                 (* 215 munmap *)
  - exact arm_mremap_ok.                 (* 216 mremap *)
  - arm_frame constr:(lc_clone_spec).                 (* 220 clone *)
  - exact arm_mmap_ok.                   (* 222 mmap *)
  - exact arm_mprotect_ok.               (* 226 mprotect *)
  - exact arm_madvise_ok.                (* 233 madvise *)
  - arm_frame constr:(lc_accept4_spec).               (* 242 accept4 *)
  - arm_frame constr:(lc_wait4_spec).                 (* 260 wait4 *)
  - arm_frame constr:(lc_prlimit64_spec).             (* 261 prlimit64 *)
  - arm_frame constr:(lc_getrandom_spec).             (* 278 getrandom *)
  - arm_frame constr:(lc_pwritev2_spec).              (* 287 pwritev2 *)
  - arm_frame constr:(lc_clone3_spec).                (* 435 clone3 *)
  - arm_frame constr:(lc_faccessat2_spec).            (* 439 faccessat2 *)
  - apply Forall_nil.
Qed.

Lemma lookup_arm_In' : forall t n a, lookup_arm t n = Some a -> In a t /\ sa_no a = n.
Proof.
  induction t as [|b r IH]; intros n a H; cbn in H; [discriminate|].
  destruct (Z.eqb (sa_no b) n) eqn:E.
  - injection H as <-. split; [left; reflexivity | apply Z.eqb_eq, E].
  - destruct (IH n a H) as [H1 H2]. split; [right; exact H1 | exact H2].
Qed.

Lemma arm_lookup : forall i a, lookup_arm spec_table (bv_unsigned (in_sysno i)) = Some a ->
  arm_ok a /\ bv_unsigned (in_sysno i) = sa_no a.
Proof.
  intros i a E. destruct (lookup_arm_In' _ _ _ E) as [Hin Hn].
  split; [exact (proj1 (Forall_forall _ _) table_ok a Hin) | symmetry; exact Hn].
Qed.

(* =========================================================================
   The dispatcher
   ========================================================================= *)

Theorem spec_fwd : forall i m o L, vm_limit (m_vmmaps m) <= L ->
  syscall_spec i m o -> syscall_spec i (with_lim L m) (outcome_with_lim L o).
Proof.
  intros i m o L HL H. unfold syscall_spec, dispatch in *.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E.
  - destruct (arm_lookup i a E) as [Ha Hn]. exact (proj2 ((proj1 (Ha i Hn)) L m o HL H)).
  - unfold unmodeled in *. subst o. reflexivity.
Qed.

Theorem spec_pres : forall i m eff m' evs, syscall_spec i m (Ok eff m' evs) ->
  vm_limit (m_vmmaps m') = vm_limit (m_vmmaps m).
Proof.
  intros i m eff m' evs H. unfold syscall_spec, dispatch in *.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E; [|discriminate H].
  destruct (arm_lookup i a E) as [Ha Hn].
  exact (proj1 ((proj1 (Ha i Hn)) (mlim m) m _ (Z.le_refl _) H)).
Qed.

Theorem spec_inv : forall i m eff m' evs, Inv m -> syscall_spec i m (Ok eff m' evs) -> Inv m'.
Proof.
  intros i m eff m' evs HI H. unfold syscall_spec, dispatch in *.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E; [|discriminate H].
  destruct (arm_lookup i a E) as [Ha Hn].
  exact (proj1 (proj2 (Ha i Hn)) m eff m' evs HI H).
Qed.

Theorem spec_back : forall i m L eff m' evs,
  Inv m -> vm_limit (m_vmmaps m) <= L ->
  alloc_budget_refused_b i m = false ->
  syscall_spec i (with_lim L m) (Ok eff m' evs) ->
  refusal_b i m (eff_ret eff) = false ->
  exists eff2 m2 evs2,
    syscall_spec i m (Ok eff2 m2 evs2) /\ refusal_b i m (eff_ret eff2) = false.
Proof.
  intros i m L eff m' evs HI _ Hmk H Hr. exists eff, (with_lim (mlim m) m'), evs.
  split; [|exact Hr].
  unfold syscall_spec, dispatch in *.
  destruct (lookup_arm spec_table (bv_unsigned (in_sysno i))) as [a|] eqn:E; [|discriminate H].
  destruct (arm_lookup i a E) as [Ha Hn].
  exact (proj2 (proj2 (Ha i Hn)) L m eff m' evs HI Hmk H).
Qed.

(* =========================================================================
   The invariant along a run
   ========================================================================= *)

Lemma materialize_inv : forall m acc m', materialize_model_accesses m acc = Some m' ->
  Inv m -> Inv m'.
Proof.
  intros m acc m' H [HW HZ]. split; [exact (materialize_WF m acc m' H HW)|].
  destruct (materialize_model_accesses_frame m acc m' H) as (_ & _ & E & _).
  exact (lz_of_frame m m' E HZ).
Qed.

Theorem inv_step : forall segs ms m evs c',
  Inv m -> sstep segs (mkCfg ms m) evs (SNext c') -> Inv (cfg_model c').
Proof.
  intros segs ms m evs c' HI H. inversion H; subst; cbn [cfg_model].
  - match goal with Ha : mi_account_step _ _ _ = MachineOk _ |- _ => rename Ha into Hacc end.
    unfold mi_account_step in Hacc.
    destruct (RiscvSemantics.step_accesses segs ms) as [report| |]; [|discriminate|discriminate].
    destruct (materialize_model_accesses m (accessed_ranges _ report)) as [m1|] eqn:Em;
      [|discriminate].
    injection Hacc as _ <-. exact (materialize_inv _ _ _ Em HI).
  - match goal with
    | Hs : syscall_spec _ _ (Ok _ _ _), Hm : materialize_model_accesses _ _ = Some _ |- _ =>
        pose proof (materialize_inv _ _ _ Hm (spec_inv _ _ _ _ _ HI Hs)) as [HW HZ]
    end.
    split; [exact HW | exact HZ].
  - match goal with
    | Hs : syscall_spec _ _ (Ok _ _ _), Hm : materialize_model_accesses _ _ = Some _ |- _ =>
        exact (materialize_inv _ _ _ Hm (spec_inv _ _ _ _ _ HI Hs))
    end.
  - match goal with Hs : syscall_spec _ _ (Ok _ _ _) |- _ => exact (spec_inv _ _ _ _ _ HI Hs) end.
  - match goal with Hs : syscall_spec _ _ (Ok _ _ _) |- _ => exact (spec_inv _ _ _ _ _ HI Hs) end.
Qed.

Theorem inv_init : forall segs pc ph sp brk0 mbase rnd lim inp,
  Inv (cfg_model (init_config segs pc ph sp brk0 mbase rnd lim inp)).
Proof.
  intros. split; [apply init_config_WF | apply init_config_LZ_NZ].
Qed.

(* =========================================================================
   The theorem
   ========================================================================= *)

(** For every spurious-failure configuration. *)
Theorem must_exit_lim_down_cfg : forall cfg (img : Image) (lo hi : Z) (S : list word) en inp,
  lo <= hi ->
  ~ run_scfg_budget_refused cfg img lo en inp ->
  must_exit_in_scfg cfg S img hi en inp ->
  must_exit_in_scfg cfg S img lo en inp.
Proof.
  exact (must_exit_lim_down_scfg Inv spec_fwd spec_pres spec_back inv_step inv_init).
Qed.

Theorem must_exit_lim_down : forall (img : Image) (lo hi : Z) (S : list word) en inp,
  lo <= hi ->
  ~ run_scfg_budget_refused forced_only_cfg img lo en inp ->
  must_exit_in_scfg forced_only_cfg S img hi en inp ->
  must_exit_in_scfg forced_only_cfg S img lo en inp.
Proof. exact (must_exit_lim_down_cfg forced_only_cfg). Qed.
