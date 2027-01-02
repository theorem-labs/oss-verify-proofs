(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)

(*                     ,                                             ,                                            
   (                           via                  ;                                ). Two proofs changed, their Qeds
   ~29-34 s each (the kernel unwinding read_cstr_aux's fuel embedded_name_max = 4064): recopies_le's `unfold .. in H`
   became `revert H. unfold ..` on the goal; openat_copyins_cases cases on getname_recopies before taking Hin apart.
   Every statement and name unchanged
   (checked lemma by lemma against         : `Definition eqchk_X : <type of OLD.X> := NEW.X`,         's        ). *)
(*                       (                         ;           :           ).  Iface/NodesIO: the IO nodes of the
   shared Lib/Nodes (write, writev, read, the driver's open [NOpenR], close, ioctl, set_tid_address) at a model that
   carries a lazy / materialized VM backing (the ASan runtime's NORESERVE shadow).  The facts are Lib/Nodes'
   [node_facts], read at a model [m] whose stripped form [ModelX.strip m] satisfies [minv], with the accesses each
   answer records ([syscall_effect_accesses]), the VM frame of the step ([io_frame]) and the move of a step across a
   materialization list ([io_nstep_MX]).  The proofs follow Lib/Nodes' write_facts, writev_facts, read_facts,
   open_r_facts, close_facts, ioctl_facts and set_tid_facts.  Users (LibA/NodesA) apply the lemmas of this file and
   do not unfold Lib/Nodes, RelSpec, OpenShort or the model's checks. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Syscall Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File DPath.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Prelude.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ModelX.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Local Notation sm := ModelX.strip.
Local Notation MXm := ModelX.MX.

(** * Shapes *)

(** The IO nodes this file covers. *)
Definition io_node (n : node) : Prop :=
  match n with
  | NWrite _ _ | NWritev _ _ | NRead _ _ _ | NOpenR _ | NClose _ | NIoctl _ _ | NSetTid => True
  | _ => False
  end.

(** An access [(a, k)] lies inside [lo, lo + len). *)
Definition in_rng (lo len : Z) (ac : word * nat) : Prop :=
  lo <= bv_unsigned (fst ac) /\ bv_unsigned (fst ac) + Z.of_nat (snd ac) <= lo + len.

(** What an IO step keeps: the VM ledger, the lazy and materialized backing, the halt word. *)
Definition io_frame (m m' : Model) : Prop :=
  m_vmmaps m' = m_vmmaps m /\ m_vm_lazy m' = m_vm_lazy m /\
  m_vm_materialized m' = m_vm_materialized m /\ m_halted m' = m_halted m.

Lemma io_frame_refl : forall m, io_frame m m.
Proof. intros m. unfold io_frame. repeat split. Qed.

Lemma io_frame_with_fds : forall x m, io_frame m (with_fds x m).
Proof. intros x m. unfold io_frame. repeat split. Qed.

Lemma io_frame_with_tid : forall t m, io_frame m (with_tid t m).
Proof. intros t m. unfold io_frame. repeat split. Qed.

(** The accesses a node's answer may record (writev: [writev_factsS]). *)
Definition io_acc (n : node) (ms : machine_state) : word * nat -> Prop :=
  match n with
  | NWrite _ bs => in_rng (bv_unsigned (areg ms 11)) (Z.of_nat (length bs))
  | NRead _ buf count => in_rng buf count
  | NOpenR path => in_rng (bv_unsigned (areg ms 11)) (Z.of_nat (S (length path)))
  | _ => fun _ => False
  end.

(** * The open relation across a frame map (a materialization list, the strip) *)

Section Frame.
Variable f : Model -> Model.
Hypothesis Hfds : forall m, m_fds (f m) = m_fds m.
Hypothesis Hfs : forall m, m_fs (f m) = m_fs m.
Hypothesis Hcwd : forall m, m_cwd (f m) = m_cwd m.
Hypothesis Hwf : forall x m, f (with_fds x m) = with_fds x (f m).
Hypothesis Hwu : forall k m, f (with_fd_unpinned k m) = with_fd_unpinned k (f m).

Lemma open_ok_rel_frame : forall m ent (u : bool) rsp m2,
  open_ok_rel (f m) ent u rsp m2 <-> exists m1, open_ok_rel m ent u rsp m1 /\ m2 = f m1.
Proof.
  intros m ent u rsp m2. unfold open_ok_rel. rewrite Hfds. split.
  - intros [(e & He & Hr & ->) | (Hl & Hr & ->)].
    + exists m. split; [left; exists e; split; [exact He| split; [exact Hr| reflexivity]] | reflexivity].
    + exists (with_fds (fd_insert (m_fds m) (alloc_fd (m_fds m)) ent)
                       (if u then with_fd_unpinned (alloc_fd (m_fds m)) m else m)).
      split; [right; split; [exact Hl| split; [exact Hr| reflexivity]] |].
      rewrite Hwf. destruct u; [rewrite Hwu|]; reflexivity.
  - intros (m1 & [(e & He & Hr & ->) | (Hl & Hr & ->)] & ->).
    + left. exists e. split; [exact He| split; [exact Hr| reflexivity]].
    + right. split; [exact Hl|]. split; [exact Hr|]. rewrite Hwf. destruct u; [rewrite Hwu|]; reflexivity.
Qed.

Lemma resolved_rel_frame : forall m r rsp m2,
  resolved_rel (f m) r rsp m2 <-> exists m1, resolved_rel m r rsp m1 /\ m2 = f m1.
Proof.
  intros m r rsp m2.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
    cbn [resolved_rel]; try apply open_ok_rel_frame;
    first [ solve [split; [intros []| intros (m1 & [] & _)]]
          | solve [split; [intros (Hr & ->); exists m; split; [split; [exact Hr| reflexivity]| reflexivity]
                         | intros (m1 & (Hr & ->) & ->); split; [exact Hr| reflexivity]]] ].
Qed.

Lemma orel0_frame : forall p m rsp m2,
  orel 0 p (f m) rsp m2 <-> exists m1, orel 0 p m rsp m1 /\ m2 = f m1.
Proof.
  intros p m rsp m2. unfold orel, oerrs, ores_of, oarm_rel. rewrite Hfs, Hcwd. cbn [Z.eqb]. split.
  - intros [(e & He & Hr & ->) | H].
    + exists m. split; [left; exists e; split; [exact He| split; [exact Hr| reflexivity]]| reflexivity].
    + apply resolved_rel_frame in H as (m1 & H & ->). exists m1. split; [right; exact H| reflexivity].
  - intros (m1 & [(e & He & Hr & ->) | H] & ->).
    + left. exists e. split; [exact He| split; [exact Hr| reflexivity]].
    + right. apply resolved_rel_frame. exists m1. split; [exact H| reflexivity].
Qed.

Lemma orel0x_frame : forall p m rsp m2,
  orel0x p (f m) rsp m2 <-> exists m1, orel0x p m rsp m1 /\ m2 = f m1.
Proof.
  intros p m rsp m2. unfold orel0x.
  destruct (path_max <=? length p)%nat; [|destruct p as [|b q]].
  1, 2: unfold oshort; split; [intros (Hr & ->); exists m; split; [split; [exact Hr| reflexivity]| reflexivity]
                              | intros (m1 & (Hr & ->) & ->); split; [exact Hr| reflexivity]].
  apply orel0_frame.
Qed.
End Frame.

Lemma orel0x_MX : forall p m mat rsp m2,
  orel0x p (MXm m mat) rsp m2 <-> exists m1, orel0x p m rsp m1 /\ m2 = MXm m1 mat.
Proof.
  intros p m mat rsp m2.
  exact (orel0x_frame (fun x => MXm x mat) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
           (fun _ _ => eq_refl) (fun _ _ => eq_refl) p m rsp m2).
Qed.

Lemma orel0_sm : forall p m rsp m2,
  orel 0 p (sm m) rsp m2 <-> exists m1, orel 0 p m rsp m1 /\ m2 = sm m1.
Proof.
  intros p m rsp m2.
  exact (orel0_frame sm (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
           (fun _ _ => eq_refl) (fun _ _ => eq_refl) p m rsp m2).
Qed.

Lemma orel0x_writes : forall p m rsp m', orel0x p m rsp m' -> eff_writes rsp = [].
Proof.
  intros p m rsp m'. unfold orel0x. destruct (path_max <=? length p)%nat; [|destruct p as [|b q]].
  1, 2: intros ([-> | ->] & _); reflexivity.
  unfold orel, oarm_rel. cbn [Z.eqb]. intros [(e & _ & -> & _) | H]; [reflexivity|].
  revert H. generalize (ores_of 0 m (b :: q)) as r. intros r H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b']; [| |destruct d|] | | | | | |]; cbn [resolved_rel] in H;
    try contradiction; try (destruct H as [-> _]; reflexivity).
  all: unfold open_ok_rel in H; destruct H as [(e' & _ & -> & _) | (_ & -> & _)]; reflexivity.
Qed.

Lemma orel0x_io_frame : forall p m rsp m', orel0x p m rsp m' -> io_frame m m'.
Proof.
  intros p m rsp m'. unfold orel0x. destruct (path_max <=? length p)%nat; [|destruct p as [|b q]].
  1, 2: intros (_ & ->); apply io_frame_refl.
  unfold orel, oarm_rel. cbn [Z.eqb]. intros [(e & _ & _ & ->) | H]; [apply io_frame_refl|].
  revert H. generalize (ores_of 0 m (b :: q)) as r. intros r H.
  destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b']; [| |destruct d|] | | | | | |]; cbn [resolved_rel] in H;
    try contradiction; try (destruct H as [_ ->]; apply io_frame_refl).
  all: unfold open_ok_rel in H; destruct H as [(e' & _ & _ & ->) | (_ & _ & ->)];
    [apply io_frame_refl| unfold io_frame; repeat split].
Qed.

(** One model per answer of the open: an errno never equals the descriptor the open allocates. *)
Lemma efferr_not_fd : forall e (fd : word), 0 < e < 4096 -> bv_unsigned fd <= 4096 -> efferr_r e <> mkEffect fd [] [].
Proof.
  intros e fd He Hfd E. unfold efferr_r in E. injection E as E.
  apply (f_equal bv_unsigned) in E. unfold errno_ret in E. rewrite Z_to_bv_unsigned in E.
  unfold bv_wrap in E. change (bv_modulus 64) with (2^64) in E. lia.
Qed.

Lemma errs_bound : forall e, In e [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG] -> 0 < e < 4096.
Proof. intros e H. vm_compute in H. repeat (destruct H as [<- | H]; [lia|]). destruct H. Qed.

Lemma openat_errnos_bound : forall e, In e openat_errnos -> 0 < e < 4096.
Proof. intros e H. vm_compute in H. repeat (destruct H as [<- | H]; [lia|]). destruct H. Qed.

Lemma orel0_det : forall p m rsp m1 m2, minv (sm m) -> orel 0 p m rsp m1 -> orel 0 p m rsp m2 -> m1 = m2.
Proof.
  intros p m rsp m1 m2 Hminv H1 H2.
  assert (Hne : forall e, 0 < e < 4096 -> fd_lookup (m_fds m) (alloc_fd (m_fds m)) = None ->
                  efferr_r e <> mkEffect (alloc_fd (m_fds m)) [] []).
  { intros e He Hl E. pose proof (alloc_fd_range (sm m) Hminv Hl) as R.
    assert (R' : bv_unsigned (alloc_fd (m_fds m)) <= 4096) by exact (proj2 R).
    exact (efferr_not_fd e _ He R' E). }
  pose proof (oerrs_small 0 m p) as Hsm.
  unfold orel, oarm_rel in H1, H2. cbn [Z.eqb] in H1, H2.
  revert H1 H2. generalize (ores_of 0 m p) as r. intros r H1 H2.
  destruct H1 as [(e1 & He1 & E1 & ->) | H1]; destruct H2 as [(e2 & He2 & E2 & ->) | H2]; try reflexivity.
  - destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |]; cbn [resolved_rel] in H2;
      try contradiction; try (destruct H2 as [_ ->]; reflexivity).
    all: unfold open_ok_rel in H2; destruct H2 as [(e' & _ & _ & ->) | (Hl & E3 & _)]; [reflexivity|].
    all: exfalso; rewrite E1 in E3; exact (Hne e1 (errs_bound _ (Hsm _ He1)) Hl E3).
  - destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |]; cbn [resolved_rel] in H1;
      try contradiction; try (destruct H1 as [_ ->]; reflexivity).
    all: unfold open_ok_rel in H1; destruct H1 as [(e' & _ & _ & ->) | (Hl & E3 & _)]; [reflexivity|].
    all: exfalso; rewrite E2 in E3; exact (Hne e2 (errs_bound _ (Hsm _ He2)) Hl E3).
  - destruct r as [k e| | | | | |]; [destruct e as [ino| |d|b]; [| |destruct d|] | | | | | |];
      cbn [resolved_rel] in H1, H2; try contradiction;
      try (destruct H1 as [_ ->]; destruct H2 as [_ ->]; reflexivity).
    all: unfold open_ok_rel in H1, H2.
    all: destruct H1 as [(e1 & He1 & E1 & ->) | (Hl1 & E1 & ->)];
         destruct H2 as [(e2 & He2 & E2 & ->) | (Hl2 & E2 & ->)]; try reflexivity; exfalso.
    all: first [ rewrite E1 in E2; exact (Hne e1 (openat_errnos_bound e1 He1) Hl2 E2)
               | rewrite E2 in E1; exact (Hne e2 (openat_errnos_bound e2 He2) Hl1 E1) ].
Qed.

(** * A step moved across a materialization list *)

Lemma io_nstep_MX : forall n m mat rsp mX evs, io_node n ->
  nstep n (MXm m mat) rsp mX evs <-> exists m1, nstep n m rsp m1 evs /\ mX = MXm m1 mat.
Proof.
  intros n m mat rsp mX evs Hn. destruct n; try contradiction; cbn [nstep].
  - (* NWritev *)
    split; [intros [-> H]; exists m; split; [split; [reflexivity| exact H]| reflexivity]
           | intros (m1 & [-> H] & ->); split; [reflexivity| exact H]].
  - (* NRead *)
    change (m_fds (MXm m mat)) with (m_fds m). change (m_fs (MXm m mat)) with (m_fs m).
    split.
    + intros [Hevs H]. destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)) as [e|]; [destruct e|]; try contradiction;
        try (destruct H as [He ->]; exists m; split; [split; [exact Hevs| split; [exact He| reflexivity]]| reflexivity]).
      match goal with H : context [rw_pos_einvalb ?o ?c] |- _ => destruct (rw_pos_einvalb o c) end.
      * destruct H as [He ->]. exists m. split; [split; [exact Hevs| split; [exact He| reflexivity]]| reflexivity].
      * cbv zeta in H |- *. destruct H as [He ->]. eexists. split; [split; [exact Hevs| split; [exact He| reflexivity]]| reflexivity].
    + intros (m1 & [Hevs H] & ->). split; [exact Hevs|].
      destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)) as [e|]; [destruct e|]; try contradiction;
        try (destruct H as [He ->]; split; [exact He| reflexivity]).
      match goal with H : context [rw_pos_einvalb ?o ?c] |- _ => destruct (rw_pos_einvalb o c) end.
      * destruct H as [He ->]. split; [exact He| reflexivity].
      * cbv zeta in H |- *. destruct H as [He ->]. split; [exact He| reflexivity].
  - (* NClose *)
    change (m_fds (MXm m mat)) with (m_fds m). split.
    + intros (Hevs & Hfd & H). destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd));
        destruct H as [He ->]; eexists; (split; [split; [exact Hevs| split; [exact Hfd| split; [exact He| reflexivity]]]| reflexivity]).
    + intros (m1 & (Hevs & Hfd & H) & ->). split; [exact Hevs|]. split; [exact Hfd|].
      destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)); destruct H as [He ->]; (split; [exact He| reflexivity]).
  - (* NIoctl *)
    split; [intros (Hevs & He & ->); exists m; split; [split; [exact Hevs| split; [exact He| reflexivity]]| reflexivity]
           | intros (m1 & (Hevs & He & ->) & ->); split; [exact Hevs| split; [exact He| reflexivity]]].
  - (* NSetTid *)
    change (m_tid (MXm m mat)) with (m_tid m). split.
    + intros (Hevs & t & He & H). destruct (m_tid m); destruct H as [Ht ->];
        eexists; (split; [split; [exact Hevs| exists t; split; [exact He| split; [exact Ht| reflexivity]]]| reflexivity]).
    + intros (m1 & (Hevs & t & He & H) & ->). split; [exact Hevs|]. exists t. split; [exact He|].
      destruct (m_tid m); destruct H as [Ht ->]; (split; [exact Ht| reflexivity]).
  - (* NOpenR *)
    split.
    + intros [Hevs H]. apply orel0x_MX in H as (m1 & H & ->). exists m1. split; [split; [exact Hevs| exact H]| reflexivity].
    + intros (m1 & [Hevs H] & ->). split; [exact Hevs|]. apply orel0x_MX. exists m1. split; [exact H| reflexivity].
  - (* NWrite *)
    split; [intros (k & Hk & He & -> & Hev); exists m; split; [exists k; split; [exact Hk| split; [exact He| split; [reflexivity| exact Hev]]]| reflexivity]
           | intros (m1 & (k & Hk & He & -> & Hev) & ->); exists k; split; [exact Hk| split; [exact He| split; [reflexivity| exact Hev]]]].
Qed.

(** * The facts at a model with a backing *)

Section IO.
Variable segs : list Segment.

(** Lib/Nodes' [node_facts] at [m], read through [ModelX.strip m]: the answers are the node's steps, each recording
    accesses in [AC]; the steps keep the VM frame and the stripped invariant; one model per answer. *)
Definition node_factsS (AC : word * nat -> Prop) (ms : machine_state) (m : Model) (n : node) : Prop :=
  exists x8, ms_svc_pending ms = Some x8 /\
  (forall eff m' evs, syscall_spec (sys_input segs ms x8) m (Ok eff m' evs) ->
     nstep n m (strip eff) m' evs /\ Forall AC (syscall_effect_accesses eff)) /\
  (forall rsp m' evs, nstep n m rsp m' evs ->
     exists eff, strip eff = rsp /\ syscall_spec (sys_input segs ms x8) m (Ok eff m' evs)) /\
  (~ syscall_spec (sys_input segs ms x8) m Unmodeled) /\
  (forall rsp m' evs, nstep n m rsp m' evs -> minv (sm m') /\ io_frame m m') /\
  (forall rsp m1 m2 evs1 evs2, nstep n m rsp m1 evs1 -> nstep n m rsp m2 evs2 -> m1 = m2).

Lemma facts_detS : forall AC ms m n x8 E m1 evs1,
  ms_svc_pending ms = Some x8 ->
  (forall o, syscall_spec (sys_input segs ms x8) m o <-> o = Ok E m1 evs1) ->
  (forall rsp m' evs, nstep n m rsp m' evs <-> (rsp = strip E /\ m' = m1 /\ evs = evs1)) ->
  Forall AC (syscall_effect_accesses E) -> minv (sm m1) -> io_frame m m1 ->
  node_factsS AC ms m n.
Proof.
  intros AC ms m n x8 E m1 evs1 Hsvc Hchar Hn HA Hm1 Hf1. exists x8. split; [exact Hsvc|].
  split; [|split; [|split; [|split]]].
  - intros eff m' evs Hsp. apply Hchar in Hsp. apply Ok_inj in Hsp as (-> & -> & ->).
    split; [apply Hn; repeat split; reflexivity| exact HA].
  - intros rsp m' evs Hns. apply Hn in Hns as (-> & -> & ->). exists E. split; [reflexivity|]. apply Hchar. reflexivity.
  - intros Hsp. apply Hchar in Hsp. discriminate Hsp.
  - intros rsp m' evs Hns. apply Hn in Hns as (-> & -> & ->). split; [exact Hm1| exact Hf1].
  - intros rsp ma mb evsa evsb Ha Hb. apply Hn in Ha as (_ & -> & _). apply Hn in Hb as (_ & -> & _). reflexivity.
Qed.

Lemma close_factsS : forall ms m fd,
  at_node segs (NClose fd) ms -> minv (sm m) -> node_factsS (io_acc (NClose fd) ms) ms m (NClose fd).
Proof.
  intros ms m fd (Hsvc & Hfd & Ha0) Hminv.
  assert (Hd : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 57)) m o <->
                         close_spec (Z_to_bv 64 fd) (sys_input segs ms (Z_to_bv 64 57)) m o).
  { intros o. rewrite syscall_spec_57 by reflexivity. rewrite in_a0_si, Ha0.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - apply (facts_detS _ ms m _ (Z_to_bv 64 57) (mkEffect (Z_to_bv 64 0) [] [])
             (with_fds (fd_remove (m_fds m) (Z_to_bv 64 fd)) m) []);
      [exact Hsvc | | | cbn; constructor | exact (minv_remove (sm m) fd Hminv Hfd) | apply io_frame_with_fds].
    + intros o. rewrite Hd. apply (close_outcome _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold eff0. rewrite strip_mkEffect. tauto.
  - apply (facts_detS _ ms m _ (Z_to_bv 64 57) (mkEffect (errno_ret EBADF) [] []) m []);
      [exact Hsvc | | | cbn; constructor | exact Hminv | apply io_frame_refl].
    + intros o. rewrite Hd. apply (close_ebadf_outcome _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma ioctl_factsS : forall ms m fd req,
  at_node segs (NIoctl fd req) ms -> minv (sm m) -> node_factsS (io_acc (NIoctl fd req) ms) ms m (NIoctl fd req).
Proof.
  intros ms m fd req (Hsvc & Hfd & Hreq & Ha0 & Ha1) Hminv. subst req.
  pose proof Hminv as (M0 & M1 & M2 & _).
  change (m_fds (sm m)) with (m_fds m) in M0, M1, M2.
  assert (Hl : exists c, fd_lookup (m_fds m) (Z_to_bv 64 fd) = Some (FdChannel c)).
  { assert (fd = 0 \/ fd = 1 \/ fd = 2) as [-> | [-> | ->]] by lia; eexists; eassumption. }
  destruct Hl as [e Hlk].
  apply (facts_detS _ ms m _ (Z_to_bv 64 29) (mkEffect (errno_ret ENOTTY) [] []) m []);
    [exact Hsvc | | | cbn; constructor | exact Hminv | apply io_frame_refl].
  - intros o. rewrite syscall_spec_29 by reflexivity. rewrite in_a0_si, in_a1_si, Ha0, Ha1.
    rewrite fd32_id by (rewrite unsigned_lit; lia).
    apply (ioctl_tty_outcome _ _ _ _ _ _ Hlk); [intros ? ?; discriminate|]. vm_compute. reflexivity.
  - intros rsp mo' evs. cbn [nstep]. unfold efferr, eff0. rewrite strip_mkEffect. tauto.
Qed.

Lemma set_tid_factsS : forall ms m,
  at_node segs NSetTid ms -> minv (sm m) -> node_factsS (io_acc NSetTid ms) ms m NSetTid.
Proof.
  intros ms m Hsvc Hminv.
  destruct (m_tid m) as [t0|] eqn:Htid.
  - apply (facts_detS _ ms m _ (Z_to_bv 64 96) (mkEffect t0 [] []) m []);
      [exact Hsvc | | | cbn; constructor | exact Hminv | apply io_frame_refl].
    + intros o. rewrite syscall_spec_96 by reflexivity. apply (set_tid_known_outcome _ _ _ _ Htid).
    + intros rsp mo' evs. cbn [nstep]. rewrite Htid. unfold eff0. rewrite strip_mkEffect. split.
      * intros (-> & t & -> & -> & ->). repeat split; reflexivity.
      * intros (-> & -> & ->). split; [reflexivity|]. exists t0. repeat split; reflexivity.
  - exists (Z_to_bv 64 96). split; [exact Hsvc|].
    assert (Hchar : forall o, syscall_spec (sys_input segs ms (Z_to_bv 64 96)) m o <->
              exists t, (0 < bv_unsigned t < PID_MAX_ENVELOPE) /\ o = Ok (mkEffect t [] []) (with_tid t m) []).
    { intros o. rewrite syscall_spec_96 by reflexivity. apply (set_tid_fresh_outcome _ _ _ Htid). }
    split; [|split; [|split; [|split]]].
    + intros eff mo' evs Hsp. apply Hchar in Hsp as (t & Ht & Hsp). apply Ok_inj in Hsp as (-> & -> & ->).
      split; [|cbn; constructor].
      cbn [nstep]. rewrite Htid. split; [reflexivity|]. exists t. rewrite strip_mkEffect. unfold eff0. auto.
    + intros rsp mo' evs Hn. cbn [nstep] in Hn. rewrite Htid in Hn. destruct Hn as (-> & t & -> & Ht & ->).
      exists (mkEffect t [] []). split; [reflexivity|]. apply Hchar. exists t. auto.
    + intros Hsp. apply Hchar in Hsp as (t & _ & Hsp). discriminate Hsp.
    + intros rsp mo' evs Hn. cbn [nstep] in Hn. rewrite Htid in Hn. destruct Hn as (-> & t & -> & Ht & ->).
      split; [exact Hminv| apply io_frame_with_tid].
    + intros rsp ma mb evsa evsb Ha Hb. cbn [nstep] in Ha, Hb. rewrite Htid in Ha, Hb.
      destruct Ha as (_ & ta & Ea & _ & ->). destruct Hb as (_ & tb & Eb & _ & ->).
      rewrite Ea in Eb. unfold eff0 in Eb. injection Eb as <-. reflexivity.
Qed.

(** write(2) on fd 1 / 2 (the dsl lineage's [NWrite]): Lib/Nodes' [write_check_spec] at [m]. *)
Lemma write_check_specS : forall ms m fd bs eff,
  at_node segs (NWrite fd bs) ms -> minv (sm m) ->
  check_syscall (sys_input segs ms (Z_to_bv 64 64)) eff m = write_check fd (areg ms 11) bs eff m.
Proof.
  intros ms m fd bs eff (Hsvc & Hfd & Ha0 & Ha2 & Hlen & Htop & Hrom & Hbs) Hminv.
  pose proof max_write_lt as (W1 & W2 & W3 & W4).
  destruct (std_chan32 (sm m) fd Hminv Hfd) as [Hl Hw]. change (m_fds (sm m)) with (m_fds m) in Hl.
  assert (Hrd : m_channel_reader m = true) by exact (minv_reader _ Hminv).
  rewrite check_syscall_write by (apply sysno_lit; lia); rewrite ?in_a0_si, ?in_a1_si, ?in_a2_si. unfold check_write.
  rewrite Ha0, Ha2, in_mem_si.
  rewrite Hl, Hw, Hrd.
  unfold modeled_rw_range. rewrite (access_okb_below (areg ms 11)) by (rewrite ?unsigned_lit by lia; lia).
  rewrite orb_true_r. cbn [negb].
  rewrite w_is0_lit by lia. replace (Z.of_nat (length bs) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold write_source. rewrite rw_count_clamp_small by (rewrite unsigned_lit by lia; lia). rewrite unsigned_lit by lia.
  rewrite <- (wa_unsigned_id (areg ms 11)).
  rewrite !(readable_bytes_bytes_in bs) by (first [eapply bytes_at_in; eassumption | lia]).
  replace (length bs =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  destruct eff as [ret ws zs us cs ci]; destruct ws; destruct zs; destruct us; destruct cs; cbv iota beta; try reflexivity.
  unfold write_check. cbv iota beta. unfold fault_in_first_copyb. rewrite Z.ltb_irrefl. cbn [andb]. rewrite andb_false_r.
  reflexivity.
Qed.

Lemma write_factsS : forall ms m fd bs,
  at_node segs (NWrite fd bs) ms -> minv (sm m) -> node_factsS (io_acc (NWrite fd bs) ms) ms m (NWrite fd bs).
Proof.
  intros ms m fd bs Hat Hminv. exists (Z_to_bv 64 64). split; [exact (proj1 Hat)|].
  pose proof max_write_lt as (W1 & W2 & W3 & W4). pose proof Hat as (_ & _ & _ & _ & Hlen & _).
  split; [|split; [|split; [|split]]].
  - intros eff mo' evs Hs. apply check_syscall_ok_iff in Hs. rewrite (write_check_specS _ _ _ _ _ Hat Hminv) in Hs.
    destruct (write_check_ok _ _ _ _ _ _ _ Hs) as [Hn Hci]. split; [exact Hn|].
    destruct Hn as (k & Hk & Heff & _ & _).
    destruct eff as [ret ws zs us cs ci]. cbn [strip] in Heff. unfold eff0 in Heff.
    injection Heff; intros; subst. cbn [eff_copyins eff_ret] in Hci. subst ci.
    unfold syscall_effect_accesses. cbn [eff_copyins eff_writes write_accesses app].
    constructor; [|constructor]. unfold io_acc, in_rng. cbn [fst snd]. rewrite unsigned_lit by lia. lia.
  - intros rsp mo' evs HP.
    destruct (write_check_complete fd (areg ms 11) bs rsp m mo' evs ltac:(lia) HP) as (effk & Hck & Hst).
    exists effk. split; [exact Hst|]. apply check_syscall_ok_iff. rewrite (write_check_specS _ _ _ _ _ Hat Hminv). exact Hck.
  - intros Hs. apply (check_syscall_complete_unmodeled _ _ (eff0 (Z_to_bv 64 0))) in Hs.
    rewrite (write_check_specS _ _ _ _ _ Hat Hminv) in Hs. exact (write_check_no_unmodeled _ _ _ _ _ Hs).
  - intros rsp mo' evs (k & _ & _ & -> & _). split; [exact Hminv| apply io_frame_refl].
  - intros rsp ma mb evsa evsb (ka & _ & _ & -> & _) (kb & _ & _ & -> & _). reflexivity.
Qed.

(** read(2) of a file descriptor (Lib/Nodes' [read_facts] at [m]). *)
Lemma delivered_acc : forall (a : Z) lo len (bs : list byte),
  0 <= a < 2^64 -> lo <= a -> a + Z.of_nat (length bs) <= lo + len ->
  Forall (in_rng lo len) (syscall_effect_accesses (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 a) bs) [])).
Proof.
  intros a lo len bs Ha H1 H2. unfold syscall_effect_accesses. cbn [eff_copyins eff_writes app].
  unfold delivered_writes. destruct bs as [|b bs']; cbn [write_accesses]; repeat constructor;
    unfold in_rng; cbn [fst snd]; rewrite unsigned_lit by lia; cbn [length] in *; lia.
Qed.

Lemma read_factsS : forall ms m fd buf count,
  at_node segs (NRead fd buf count) ms -> minv (sm m) -> nsafe (NRead fd buf count) (sm m) ->
  node_factsS (io_acc (NRead fd buf count) ms) ms m (NRead fd buf count).
Proof.
  intros ms m fd buf count (Hsvc & Hfd & Ha0 & Ha1 & Ha2 & Hcnt & Hbuf & W) Hminv Hsafe.
  pose proof W as (Hb0 & Hc0 & _).
  set (i := sys_input segs ms (Z_to_bv 64 63)).
  assert (Hsp : forall o, syscall_spec i m o <-> read_spec (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i m o).
  { intros o. subst i. rewrite syscall_spec_63 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha1, Ha2.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hacc : access_okb (Z_to_bv 64 buf) (bv_unsigned (Z_to_bv 64 count)) = true).
  { apply access_okb_wr; unfold TASK_SIZE; lia. }
  assert (Hcu : bv_unsigned (Z_to_bv 64 count) = count) by (rewrite unsigned_lit; lia).
  cbn [nsafe] in Hsafe. change (m_fds (sm m)) with (m_fds m) in Hsafe.
  destruct (fd_lookup (m_fds m) (Z_to_bv 64 fd)) as [e|] eqn:Hlk.
  - destruct (minv_fd_cases (sm m) _ _ Hminv Hlk) as [(c & -> & Hk) | [(dp & ->) | [(p & off & ->) | [(rd & ->) | (rd & ->)]]]];
      try contradiction.
    + exfalso. rewrite unsigned_lit in Hk by lia. lia.
    + apply (facts_detS _ ms m _ (Z_to_bv 64 63) (mkEffect (errno_ret EISDIR) [] []) m []);
        [exact Hsvc | | | cbn; constructor | exact Hminv | apply io_frame_refl].
      * intros o. fold i. rewrite Hsp. apply (read_dir_outcome _ _ _ _ _ _ _ Hlk Hacc).
      * intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
    + destruct (rw_pos_einvalb off count) eqn:Hpos.
      * apply (facts_detS _ ms m _ (Z_to_bv 64 63) (mkEffect (errno_ret EINVAL) [] []) m []);
          [exact Hsvc | | | cbn; constructor | exact Hminv | apply io_frame_refl].
        -- intros o. fold i. rewrite Hsp. apply (read_file_einval_outcome _ _ _ _ _ _ p off Hlk Hacc).
           rewrite Hcu. exact Hpos.
        -- intros rsp mo' evs. cbn [nstep]. rewrite Hlk, Hpos. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
      * set (d := fs_ino_data (m_fs m) p).
        set (bs := file_read d off (Z_to_bv 64 count)).
        assert (Hcl : Z_to_bv 64 (rw_count_clamp (Z_to_bv 64 count)) = Z_to_bv 64 count).
        { rewrite rw_count_clamp_small by (unfold MAX_RW_COUNT; rewrite unsigned_lit; lia).
          apply Z_to_bv_bv_unsigned. }
        assert (Hlen : Z.of_nat (length bs) <= count).
        { subst bs. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
        destruct (wr_at_read_bytes_map segs ms buf count (len_word bs) W) as [w Hw].
        { unfold len_word. rewrite unsigned_lit; lia. }
        assert (Hpos' : rw_pos_einvalb off (bv_unsigned (Z_to_bv 64 count)) = false) by (rewrite Hcu; exact Hpos).
        apply (facts_detS _ ms m _ (Z_to_bv 64 63) (mkEffect (len_word bs) (delivered_writes (Z_to_bv 64 buf) bs) [])
                 (with_fds (fd_insert (m_fds m) (Z_to_bv 64 fd) (FdFile p (off + len_word bs)%bv)) m) []);
          [exact Hsvc | | | | exact (minv_update_file (sm m) _ _ _ _ Hminv Hlk) | apply io_frame_with_fds].
        -- intros o. fold i. rewrite Hsp.
           pose proof (read_file_outcome (Z_to_bv 64 fd) (Z_to_bv 64 buf) (Z_to_bv 64 count) i m o p off d w
                         Hlk Hacc Hpos' eq_refl) as R.
           rewrite Hcl in R. apply R. subst i. rewrite in_wmem_si. exact Hw.
        -- intros rsp mo' evs. cbn [nstep]. rewrite Hlk, Hpos. rewrite strip_mkEffect. fold d. fold bs. tauto.
        -- unfold io_acc. apply delivered_acc; lia.
  - apply (facts_detS _ ms m _ (Z_to_bv 64 63) (mkEffect (errno_ret EBADF) [] []) m []);
      [exact Hsvc | | | cbn; constructor | exact Hminv | apply io_frame_refl].
    + intros o. fold i. rewrite Hsp. apply (read_ebadf_outcome _ _ _ _ _ _ Hlk).
    + intros rsp mo' evs. cbn [nstep]. rewrite Hlk. rewrite strip_mkEffect. unfold efferr, eff0. tauto.
Qed.

(** writev(2) on fd 1 / 2 (Lib/Nodes' [writev_facts] at [m]).  The array and each non-empty buffer lie in ranges
    of a caller's predicate [Q] (the ASan footprint); every access lies in one of them. *)
Lemma entry_acc : forall mp (x lo len : Z),
  0 <= lo -> lo <= x -> x + 16 <= lo + len -> lo + len < 2^64 ->
  Forall (in_rng lo len) (iovec_entry_accesses mp (wa x)).
Proof.
  intros mp x lo len H0 H1 H2 H3. unfold iovec_entry_accesses.
  destruct (read_u64 mp (wa x + 8)); [destruct (read_u64 mp (wa x))|]; repeat constructor;
    unfold in_rng; cbn [fst snd]; rewrite ?wa_add; change (bv_unsigned (8%bv : word)) with 8;
    rewrite wa_unsigned by lia; lia.
Qed.

Lemma copy_acc : forall mp k (x lo len : Z),
  0 <= lo -> lo <= x -> x + 16 * Z.of_nat k <= lo + len -> lo + len < 2^64 ->
  Forall (in_rng lo len) (copy_iovecs_accesses mp (wa x) k).
Proof.
  intros mp k. induction k as [|k IH]; intros x lo len H0 H1 H2 H3; cbn [copy_iovecs_accesses]; [constructor|].
  apply Forall_app. split; [apply entry_acc; lia|].
  destruct (read_iovec_entry mp (wa x)); try constructor.
  rewrite wa_add. change (bv_unsigned (16%bv : word)) with 16. apply IH; lia.
Qed.

Lemma import_acc : forall mp (a : word) k,
  bv_unsigned a + 16 * Z.of_nat k <= 0x800000000000 -> (1 <= k <= 1024)%nat ->
  Forall (in_rng (bv_unsigned a) (16 * Z.of_nat k)) (import_iovecs_accesses mp a (Z_to_bv 64 (Z.of_nat k))).
Proof.
  intros mp a k Ha Hk. pose proof (bv_unsigned_in_range 64 a) as Hr.
  set (x := bv_unsigned a) in *.
  replace a with (wa x) by (subst x; apply wa_unsigned_id).
  unfold import_iovecs_accesses.
  destruct (bv_eqb (Z_to_bv 64 (Z.of_nat k)) (Z_to_bv 64 1)) eqn:E1.
  - apply bv_eqb_eq in E1. apply (f_equal bv_unsigned) in E1. rewrite !unsigned_lit in E1 by lia.
    destruct (negb _); [constructor|]. apply entry_acc; lia.
  - destruct (bv_eqb (Z_to_bv 64 (Z.of_nat k)) (Z_to_bv 64 0)); [constructor|].
    destruct (IOV_MAX <? _); [constructor|]. destruct (negb _); [constructor|].
    rewrite word_to_nat_of_nat by lia. apply copy_acc; lia.
Qed.

Lemma prefix_acc : forall (Q : Z -> Z -> Prop) iovs bufs,
  Forall2 (fun (iov : word * word) (bs : list byte) => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
             (bs = [] \/ Q (bv_unsigned (fst iov)) (Z.of_nat (length bs)))) iovs bufs ->
  Z.of_nat (length (concat bufs)) < 2^64 ->
  forall k, Forall (fun ac => exists lo len, Q lo len /\ in_rng lo len ac) (iov_prefix_accesses iovs k).
Proof.
  intros Q iovs bufs HF. induction HF as [| [base len] bs iovs bufs (Hl & HR) HF IH]; intros Htot k.
  - destruct k; constructor.
  - cbn [concat] in Htot. rewrite length_app in Htot. cbn [fst snd] in *.
    destruct k as [|k']; cbn [iov_prefix_accesses]; [constructor|].
    subst len. rewrite word_to_nat_bounded_eq_min, word_to_nat_of_nat by lia.
    destruct (Nat.eqb_spec (Nat.min (length bs) (S k')) 0) as [E|E].
    + apply IH. lia.
    + destruct HR as [-> | HR]; [exfalso; apply E; reflexivity|].
      constructor; [| apply IH; lia]. exists (bv_unsigned base), (Z.of_nat (length bs)). split; [exact HR|].
      unfold in_rng. cbn [fst snd]. lia.
Qed.

Lemma writev_factsS : forall (Q : Z -> Z -> Prop) ms m fd bufs iovs,
  ms_svc_pending ms = Some (Z_to_bv 64 66) -> (fd = 1 \/ fd = 2) -> areg ms 10 = Z_to_bv 64 fd ->
  areg ms 12 = Z_to_bv 64 (Z.of_nat (length bufs)) -> (1 <= length bufs <= 1024)%nat ->
  Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT -> ms_rom ms = seg_rom segs ->
  bv_unsigned (areg ms 11) + 16 * Z.of_nat (length bufs) <= 0x800000000000 ->
  bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs /\
                         (bs = [] \/ Q (bv_unsigned (fst iov)) (Z.of_nat (length bs)))) iovs bufs ->
  Q (bv_unsigned (areg ms 11)) (16 * Z.of_nat (length bufs)) ->
  minv (sm m) ->
  node_factsS (fun ac => exists lo len, Q lo len /\ in_rng lo len ac) ms m (NWritev fd bufs).
Proof.
  intros Q ms m fd bufs iovs Hsvc Hfd Ha0 Ha2 Hcnt Htot Hrom Hiotop Hiov HFQ HQa Hminv.
  assert (Hbufs : Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs).
  { eapply Forall2_impl; [| exact HFQ]. cbn. intros a b (X & X2 & Y & _). auto. }
  assert (HFP : Forall2 (fun (iov : word * word) (bs : list byte) => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
             (bs = [] \/ Q (bv_unsigned (fst iov)) (Z.of_nat (length bs)))) iovs bufs).
  { eapply Forall2_impl; [| exact HFQ]. cbn. intros a b (X & _ & _ & Y). auto. }
  unfold MAX_RW_COUNT in Htot.
  destruct (iovs_ok_of_at segs _ _ _ Hrom Hbufs ltac:(lia)) as [Hok HlenT].
  pose proof (Forall2_length Hbufs) as Hleq.
  destruct (std_chan (sm m) fd Hminv Hfd) as [Hfdl Hw]. change (m_fds (sm m)) with (m_fds m) in Hfdl.
  set (i := sys_input segs ms (Z_to_bv 64 66)).
  set (bs := concat bufs).
  assert (Hsp : forall o, syscall_spec i m o <->
            writev_spec (Z_to_bv 64 fd) (areg ms 11) (Z_to_bv 64 (Z.of_nat (length iovs))) i m o).
  { intros o. subst i. rewrite syscall_spec_66 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0, Ha2, Hleq.
    rewrite fd32_id by (rewrite unsigned_lit; lia). reflexivity. }
  assert (Hcnt32 : iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))) = Z_to_bv 64 (Z.of_nat (length iovs))).
  { unfold iovcnt32, abi_low32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. }
  assert (Himp : import_iovecs (in_mem i) (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs)))) = ImpOk iovs).
  { rewrite Hcnt32. subst i. rewrite in_mem_si. rewrite <- (wa_unsigned_id (areg ms 11)).
    pose proof (bytes_at_in _ _ _ _ Hrom Hiov) as Hin.
    apply (import_iovecs_bytes_in iovs bufs); [exact Hin| exact HlenT| lia | unfold TASK_SIZE; lia | unfold MAX_RW_COUNT; lia]. }
  assert (Htotal : iovs_total iovs = Z.of_nat (length bs)) by (subst bs; eapply iovs_total_ok; exact Hok).
  assert (Hg : gather_iovecs (in_mem i) iovs = Some bs) by (subst i bs; rewrite in_mem_si; apply gather_iovecs_ok; exact Hok).
  set (CA := import_iovecs_accesses (in_mem i) (areg ms 11) (iovcnt32 (Z_to_bv 64 (Z.of_nat (length iovs))))).
  assert (HCA : Forall (fun ac => exists lo len, Q lo len /\ in_rng lo len ac) CA).
  { subst CA. rewrite Hcnt32. rewrite <- Hleq in HQa, Hiotop.
    pose proof (import_acc (in_mem i) (areg ms 11) (length iovs) Hiotop ltac:(lia)) as HA.
    eapply Forall_impl; [| exact HA]. intros ac Hac. exists (bv_unsigned (areg ms 11)), (16 * Z.of_nat (length iovs)).
    split; [exact HQa| exact Hac]. }
  destruct bs as [|b0 bs'] eqn:Ebs.
  - apply (facts_detS _ ms m _ (Z_to_bv 64 66) (with_copyins CA (mkEffect (Z_to_bv 64 0) [] [])) m []);
      [exact Hsvc | | | | exact Hminv | apply io_frame_refl].
    + intros o. fold i. rewrite Hsp.
      apply (writev_chan_zero_outcome _ _ _ i m o (Z_to_bv 64 fd) iovs Hfdl Hw Himp).
      rewrite Htotal. reflexivity.
    + intros rsp mo' evs. cbn [nstep]. fold bs. rewrite Ebs. rewrite strip_with_copyins, strip_mkEffect. unfold eff0.
      split.
      * intros [-> [(_ & -> & ->) | (k & Hk & _)]]; [repeat split; reflexivity| cbn in Hk; lia].
      * intros (-> & -> & ->). split; [reflexivity|]. left. repeat split; reflexivity.
    + unfold syscall_effect_accesses. cbn [with_copyins eff_copyins eff_writes write_accesses]. rewrite !app_nil_r. exact HCA.
  - rewrite <- Ebs in *.
    assert (Hbs1 : (1 <= Z.of_nat (length bs))) by (rewrite Ebs; cbn [length]; lia).
    assert (Hchar : forall o, syscall_spec i m o <->
              exists k, (1 <= k <= length bs)%nat /\
                o = Ok (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k))
                       m (map (WriteEv (Z_to_bv 64 fd)) (firstn k bs))).
    { intros o. rewrite Hsp.
      apply (writev_chan_outcome _ _ _ i m o (Z_to_bv 64 fd) iovs bs Hfdl Hw (minv_reader (sm m) Hminv) Himp);
        [|exact Hg|exact Hbs1].
      rewrite Htotal. unfold MAX_RW_COUNT. subst bs. lia. }
    exists (Z_to_bv 64 66). split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
    + intros eff mo' evs Hs. apply Hchar in Hs as (k & Hk & Hs). apply Ok_inj in Hs as (-> & -> & ->).
      split.
      * cbn [nstep]. fold bs. split; [reflexivity|]. right. exists k. split; [exact Hk|]. split; reflexivity.
      * unfold syscall_effect_accesses. cbn [eff_copyins eff_writes write_accesses]. rewrite app_nil_r.
        apply Forall_app. split; [exact HCA|]. apply (prefix_acc Q iovs bufs HFP). subst bs. lia.
    + intros rsp mo' evs [-> [(Hnil & _) | (k & Hk & -> & ->)]].
      { exfalso. fold bs in Hnil. rewrite Ebs in Hnil. discriminate. }
      exists (mkEffectU (Z_to_bv 64 (Z.of_nat k)) [] [] [] [] (CA ++ iov_prefix_accesses iovs k)).
      split; [reflexivity|]. apply Hchar. exists k. fold bs in Hk. split; [exact Hk| reflexivity].
    + intros Hs. apply Hchar in Hs as (k & _ & Hs). discriminate Hs.
    + intros rsp mo' evs [-> _]. split; [exact Hminv| apply io_frame_refl].
    + intros rsp ma mb evsa evsb [-> _] [-> _]. reflexivity.
Qed.

(** The at_node fact of writev from its parts (the order of Lib/Nodes' [at_node]). *)
Lemma at_node_writev_intro : forall ms fd bufs iovs,
  ms_svc_pending ms = Some (Z_to_bv 64 66) -> (fd = 1 \/ fd = 2) -> areg ms 10 = Z_to_bv 64 fd ->
  areg ms 12 = Z_to_bv 64 (Z.of_nat (length bufs)) -> (1 <= length bufs <= 1024)%nat ->
  Z.of_nat (length (concat bufs)) <= MAX_RW_COUNT -> ms_rom ms = seg_rom segs ->
  bv_unsigned (areg ms 11) + 16 * Z.of_nat (length bufs) <= 0x800000000000 ->
  bytes_at segs (ms_mem ms) (bv_unsigned (areg ms 11)) (iovec_bytes iovs) ->
  Forall2 (fun iov bs => snd iov = Z_to_bv 64 (Z.of_nat (length bs)) /\
                         bv_unsigned (fst iov) + Z.of_nat (length bs) <= 0x800000000000 /\
                         bytes_at segs (ms_mem ms) (bv_unsigned (fst iov)) bs) iovs bufs ->
  at_node segs (NWritev fd bufs) ms.
Proof.
  intros ms fd bufs iovs H1 H2 H3 H4 H5 H6 H7 H8 H9 H10. cbn [at_node].
  repeat (split; [assumption|]). exists iovs. split; assumption.
Qed.

(** openat(AT_FDCWD, path, O_RDONLY) of the driver ([NOpenR]): the copy-ins of every accepted answer. *)
Lemma getname_refusals_ok : forall i lead pathp eff m c m' evs,
  check_getname_refusals i lead pathp eff m c = CheckOk m' evs ->
  c = CheckOk m' evs \/ (exists r ci, eff = mkEffectU r [] [] [] [] ci /\ In ci (getname_alloc_reads lead (in_mem i) pathp)).
Proof.
  intros i lead pathp eff m c m' evs H. unfold check_getname_refusals in H.
  destruct c as [m1 e1| |]; [left; exact H| |discriminate]. right.
  destruct eff as [r ws zs us cs ci]; destruct ws, zs, us, cs; try discriminate.
  destruct (errno_ret_in getname_errnos r && getname_alloc_readsb i lead pathp ci) eqn:E; [|discriminate].
  apply andb_prop in E as [_ E]. apply getname_alloc_readsb_true in E. exists r, ci. auto.
Qed.

Lemma openat_copyins_cases : forall i dirfd pathp flags eff m m' evs,
  check_openat i dirfd pathp flags eff m = CheckOk m' evs ->
  eff_copyins eff = [(pathp, cstr_access_len_aux (in_mem i) pathp path_max)] \/ eff_copyins eff = [] \/
  (getname_recopies (in_mem i) pathp = true /\ eff_copyins eff = [(pathp, embedded_name_max)]).
Proof.
  intros i dirfd pathp flags eff m m' evs H. unfold check_openat in H.
  apply getname_refusals_ok in H as [H | (r & ci & -> & Hin)].
  - destruct (negb (modeled_open_flags flags)); [discriminate H|]. cbv zeta in H.
    apply check_copyins_after_ok_iff in H as [Hr _]. left. exact Hr.
  - (*     speed (         , SUPERSEDES         ): the case on getname_recopies BEFORE Hin is taken apart. Taking apart
       `In ci (getname_alloc_reads ..)` while it still held `if getname_recopies .. then ..` made the kernel unwind
       read_cstr_aux's fuel (embedded_name_max = 4064) at Qed: ~25-34 s (k58 / k61 / k62       ) *)
    cbn [eff_copyins]. revert Hin. unfold getname_alloc_reads.
    destruct (getname_recopies (in_mem i) pathp) eqn:Er; intros [<- | Hin];
      [right; left; reflexivity| | right; left; reflexivity| destruct Hin].
    destruct Hin as [<- | []]. right; right. auto.
Qed.

Lemma cstr_access_len_le : forall path mp fuel (x : Z),
  bytes_in mp x (path ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) path ->
  (cstr_access_len_aux mp (wa x) fuel <= S (length path))%nat.
Proof.
  induction path as [|b q IH]; intros mp fuel x Hb Hnz; destruct fuel as [|fuel]; cbn [cstr_access_len_aux]; try lia.
  - destruct (negb (access_okb (wa x) 1)); [lia|]. cbn [app] in Hb. apply bytes_in_cons in Hb as [Hb _]. rewrite Hb.
    rewrite bv_eqb_refl. cbn [length]. lia.
  - destruct (negb (access_okb (wa x) 1)); [lia|]. cbn [app] in Hb. apply bytes_in_cons in Hb as [Hb Hq]. rewrite Hb.
    assert (Hne : bv_eqb b (Z_to_bv 8 0) = false).
    { destruct (bv_eqb b (Z_to_bv 8 0)) eqn:E; [|reflexivity]. apply bv_eqb_eq in E. subst.
      exfalso. apply Hnz. left. reflexivity. }
    rewrite Hne. rewrite wa_succ. cbn [length]. apply le_n_S. apply IH; [exact Hq|].
    intros Hi. apply Hnz. right. exact Hi.
Qed.

Lemma recopies_le : forall path mp (x : Z),
  bytes_in mp x (path ++ [Z_to_bv 8 0]) -> ~ In (Z_to_bv 8 0) path -> x + Z.of_nat (length path) < TASK_SIZE ->
  getname_recopies mp (wa x) = true -> (embedded_name_max <= length path)%nat.
Proof.
  intros path mp x Hb Hnz Hx H.
  destruct (Nat.le_gt_cases embedded_name_max (length path)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  (*     speed (         , SUPERSEDES         ): revert H and unfold getname_recopies on the goal. `unfold ..
     in H` then `rewrite .. in H` made the kernel convert H's type across the unfold at Qed: 26-29 s (k59        R6 vs
     R7 / R8: 0.001 s) *)
  revert H. unfold getname_recopies.
  rewrite (read_cstr_aux_bytes_in path embedded_name_max mp x); [discriminate| lia | exact Hnz | exact Hx | exact Hb].
Qed.

Lemma open_r_acc : forall ms m path eff mo' evs,
  at_node segs (NOpenR path) ms ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 56)) m (Ok eff mo' evs) -> eff_writes eff = [] ->
  Forall (io_acc (NOpenR path) ms) (syscall_effect_accesses eff).
Proof.
  intros ms m path eff mo' evs (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo) Hs Hw.
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  apply check_syscall_ok_iff in Hs. rewrite check_syscall_openat in Hs by (apply sysno_lit; lia).
  rewrite in_a1_si in Hs.
  unfold syscall_effect_accesses. rewrite Hw. cbn [write_accesses]. rewrite app_nil_r.
  pose proof (bv_unsigned_in_range 64 (areg ms 11)) as Hr.
  unfold io_acc.
  destruct (openat_copyins_cases _ _ _ _ _ _ _ _ Hs) as [-> | [-> | (Hrc & ->)]].
  - constructor; [|constructor]. unfold in_rng. cbn [fst snd]. split; [lia|]. rewrite in_mem_si.
    pose proof (cstr_access_len_le path (ms_read_byte ms) path_max (bv_unsigned (areg ms 11)) Hin Hnz) as L.
    rewrite wa_unsigned_id in L. lia.
  - constructor.
  - constructor; [|constructor]. unfold in_rng. cbn [fst snd]. split; [lia|].
    rewrite in_mem_si in Hrc. rewrite <- (wa_unsigned_id (areg ms 11)) in Hrc.
    pose proof (recopies_le path _ _ Hin Hnz ltac:(rewrite TASK_SIZE_val; lia) Hrc). lia.
Qed.

(** Lib/Nodes' [open_r_facts] at [m]. *)
Lemma open_r_factsS : forall ms m path,
  at_node segs (NOpenR path) ms -> minv (sm m) -> m_halted m = None -> nsafe (NOpenR path) (sm m) ->
  node_factsS (io_acc (NOpenR path) ms) ms m (NOpenR path).
Proof.
  intros ms m path Hat Hminv Hh Hns. pose proof Hat as (Hsvc & Ha0 & Hfl & Hnz & Hrom & Hp & Hlo).
  pose proof (bytes_at_in _ _ _ _ Hrom Hp) as Hin.
  set (i := sys_input segs ms (Z_to_bv 64 56)).
  assert (Hsp : forall o, syscall_spec i m o <-> openat_spec AT_FDCWD32 (areg ms 11) (areg ms 12) i m o).
  { intros o. subst i. rewrite syscall_spec_56 by reflexivity. rewrite in_a0_si, in_a1_si, in_a2_si, Ha0.
    rewrite AT_FDCWD32_eq. reflexivity. }
  assert (Hmem : in_mem i = ms_read_byte ms) by reflexivity.
  rewrite <- (wa_unsigned_id (areg ms 11)) in Hsp.
  assert (Hacc : forall eff mo' evs, syscall_spec i m (Ok eff mo' evs) -> nstep (NOpenR path) m (strip eff) mo' evs ->
            Forall (io_acc (NOpenR path) ms) (syscall_effect_accesses eff)).
  { intros eff mo' evs Hs (_ & Hr). apply (open_r_acc ms m path eff mo' evs Hat Hs).
    exact (orel0x_writes _ _ _ _ Hr). }
  assert (Hdet : forall rsp m1 m2 evs1 evs2, nstep (NOpenR path) m rsp m1 evs1 -> nstep (NOpenR path) m rsp m2 evs2 ->
            m1 = m2).
  { intros rsp m1 m2 evs1 evs2 (_ & H1) (_ & H2). destruct (orel0x_cases path) as [(Hne & Hl) | Hs].
    - apply orel0x_plain in H1; [|exact Hne|exact Hl]. apply orel0x_plain in H2; [|exact Hne|exact Hl].
      exact (orel0_det path m rsp m1 m2 Hminv H1 H2).
    - destruct (orel0x_short path m rsp m1 Hs H1) as [-> _]. destruct (orel0x_short path m rsp m2 Hs H2) as [-> _].
      reflexivity. }
  destruct Hns as [Hshort | (Hne & Hlen & Hpfd & Hsafe & Hfree)].
  - assert (HE : exists E, ((read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrTooLong /\ E = ENAMETOOLONG)
                           \/ (read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk [] /\ E = ENOENT))
                          /\ forall rsp mo', orel0x path m rsp mo' <-> oshort E m rsp mo').
    { destruct (Nat.leb_spec0 path_max (length path)) as [Hlong|Hl].
      - exists ENAMETOOLONG. split.
        + left. split; [|reflexivity]. unfold read_cstr. rewrite Hmem.
          apply (read_cstr_aux_toolong_bytes_in path_max path);
            [exact Hlong|exact Hnz|intros _; unfold TASK_SIZE; lia|].
          apply bytes_in_app in Hin as [Hin' _]. exact Hin'.
        + intros rsp mo'. unfold orel0x.
          replace (path_max <=? length path)%nat with true by (symmetry; apply Nat.leb_le; exact Hlong). reflexivity.
      - destruct Hshort as [-> | Hl']; [|lia]. exists ENOENT. split.
        + right. split; [|reflexivity]. unfold read_cstr. rewrite Hmem.
          apply (read_cstr_aux_bytes_in [] path_max);
            [apply Nat.ltb_lt; reflexivity|exact Hnz|unfold TASK_SIZE; lia|exact Hin].
        + intros rsp mo'. reflexivity. }
    destruct HE as (E & HE & Hrel).
    exists (Z_to_bv 64 56). split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
    + intros eff mo' evs H. pose proof H as H0. apply Hsp in H.
      destruct (openat_short_sound _ _ _ i m E Hfl HE _ _ _ H) as [-> Hr].
      assert (Hn : nstep (NOpenR path) m (strip eff) mo' []).
      { cbn [nstep]. split; [reflexivity|]. exact (proj2 (Hrel _ _) Hr). }
      split; [exact Hn| exact (Hacc _ _ _ H0 Hn)].
    + intros rsp mo' evs (-> & Hr). apply (proj1 (Hrel _ _)) in Hr.
      destruct (openat_short_complete AT_FDCWD32 _ _ i m E Hfl HE _ _ Hr) as (eff & <- & H).
      exists eff. split; [reflexivity|]. apply Hsp. exact H.
    + intros H. apply Hsp in H. exact (openat_short_modeled _ _ _ i m E Hfl HE H).
    + intros rsp mo' evs (_ & Hr). apply (proj1 (Hrel _ _)) in Hr. destruct Hr as [_ ->].
      split; [exact Hminv| apply io_frame_refl].
    + exact Hdet.
  - pose proof Hsafe as Hsafe0.
    change (m_fds (sm m)) with (m_fds m) in Hfree. change (ores_of 0 (sm m) path) with (ores_of 0 m path) in Hsafe.
    assert (Hc : read_cstr (in_mem i) (wa (bv_unsigned (areg ms 11))) = CstrOk path).
    { unfold read_cstr. rewrite Hmem. apply (read_cstr_aux_bytes_in path path_max); [lia|exact Hnz|unfold TASK_SIZE; lia|exact Hin]. }
    assert (Hw : oword 0 = true) by reflexivity.
    pose proof Hsafe as Hmodl.
    assert (Hrel : forall rsp mo', orel0x path m rsp mo' <-> orel 0 path m rsp mo')
      by (intros rsp mo'; apply orel0x_plain; assumption).
    exists (Z_to_bv 64 56). split; [exact Hsvc|]. split; [|split; [|split; [|split]]].
    + intros eff mo' evs H. pose proof H as H0. apply Hsp in H.
      destruct (openat_o_sound _ _ _ _ _ _ _ eq_refl Hfl Hw Hc Hne Hpfd Hfree _ _ _ H) as [-> Hr].
      assert (Hn : nstep (NOpenR path) m (strip eff) mo' []).
      { cbn [nstep]. split; [reflexivity| exact (proj2 (Hrel _ _) Hr)]. }
      split; [exact Hn| exact (Hacc _ _ _ H0 Hn)].
    + intros rsp mo' evs (-> & Hr). apply (proj1 (Hrel _ _)) in Hr.
      destruct (openat_o_complete _ _ _ _ _ _ _ eq_refl Hfl Hw Hc Hne Hpfd Hfree _ _ Hmodl Hr) as (eff & <- & H).
      exists eff. split; [reflexivity|]. apply Hsp. exact H.
    + intros H. apply Hsp in H. exact (openat_o_modeled _ _ _ _ _ _ _ eq_refl Hfl Hw Hc Hne Hpfd Hfree Hmodl H).
    + intros rsp mo' evs (_ & Hr). pose proof (orel0x_io_frame _ _ _ _ Hr) as Hfr.
      apply (proj1 (Hrel _ _)) in Hr.
      assert (Hr' : orel 0 path (sm m) rsp (sm mo')) by (apply orel0_sm; exists mo'; split; [exact Hr| reflexivity]).
      split; [exact (proj2 (orel0_minv path (sm m) rsp (sm mo') Hminv Hh Hsafe0 Hr'))| exact Hfr].
    + exact Hdet.
Qed.

End IO.
