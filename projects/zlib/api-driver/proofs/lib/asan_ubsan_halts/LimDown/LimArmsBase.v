(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimArmsBase — the walk's extensions for the arms that are frames

    The port of [VdsoCommuteArms.v]'s helpers to [LimBase.with_lim]: the
    pathname walk's refusals, which read their arm negatively and are
    therefore proved at one model ([lim_at]), and the write family's
    transformers.  The projection kept is the whole VM state ([m_vm]): none
    of these arms touches it. *)

From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Monad Specs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase LimFrame.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

Notation lfv := (lim_frame m_vm).

Definition lim_at (Pr : SyscallInput -> Model -> Sys SyscallEffect) : Prop :=
  forall L i m o, Pr i m i m o ->
    opres m_vm (m_vm m) o /\ Pr i (with_lim L m) i (with_lim L m) (outcome_with_lim L o).

Local Lemma bind_input_iff {A} (k : SyscallInput -> Sys A) : forall i m o,
  bind input k i m o <-> k i i m o.
Proof.
  intros i m o. unfold bind, input. destruct o as [x m2 evs|]; split.
  - intros (x0 & m1 & evs1 & evs2 & H1 & H2 & H3).
    injection H1 as -> -> ->. cbn in H3. subst evs. exact H2.
  - intros H. exists i, m, [], evs. split; [reflexivity|].
    split; [exact H | reflexivity].
  - intros [H | (x0 & m1 & evs1 & H1 & H2)]; [discriminate|].
    injection H1 as -> -> ->. exact H2.
  - intros H. right. exists i, m, []. split; [reflexivity | exact H].
Qed.

Local Lemma reads_iff (Pr : SyscallInput -> Model -> Sys SyscallEffect) :
  forall i m o, (i0 <- input ;; m0 <- get_model ;; Pr i0 m0) i m o <-> Pr i m i m o.
Proof.
  intros i m o.
  rewrite (bind_input_iff (fun i0 => m0 <- get_model ;; Pr i0 m0)).
  exact (bind_get_model (fun m0 => Pr i m0) i m o).
Qed.

Lemma lim_frame_of_at : forall Pr, lim_at Pr ->
  lfv (i <- input ;; m <- get_model ;; Pr i m).
Proof.
  intros Pr HP L i m o H.
  apply (proj1 (reads_iff Pr i m o)) in H.
  destruct (HP L i m o H) as [Ho Hc]. split; [exact Ho|].
  apply (proj2 (reads_iff Pr i (with_lim L m) (outcome_with_lim L o))). exact Hc.
Qed.

Lemma lim_at_of_frame : forall Pr,
  lfv (i <- input ;; m <- get_model ;; Pr i m) -> lim_at Pr.
Proof.
  intros Pr HP L i m o H.
  apply (proj2 (reads_iff Pr i m o)) in H.
  destruct (HP L i m o H) as [Ho Hc]. split; [exact Ho|].
  exact (proj1 (reads_iff Pr i (with_lim L m) (outcome_with_lim L o)) Hc).
Qed.

(** Back from a raised limit, at one model. *)
Lemma lim_at_back : forall Pr, lim_at Pr -> forall L i m o,
  Pr i (with_lim L m) i (with_lim L m) o ->
  Pr i m i m (outcome_with_lim (mlim m) o).
Proof.
  intros Pr HP L i m o H.
  pose proof (proj2 (HP (mlim m) i (with_lim L m) o H)) as H'.
  unfold mlim in *. rewrite with_lim_back in H'. exact H'.
Qed.

Lemma lim_frame_back_any {A} : forall (c : Sys A), lfv c -> forall L i m o,
  c i (with_lim L m) o -> c i m (outcome_with_lim (mlim m) o).
Proof.
  intros c HP L i m o H.
  pose proof (proj2 (HP (mlim m) i (with_lim L m) o H)) as H'.
  unfold mlim in *. rewrite with_lim_back in H'. exact H'.
Qed.

Lemma walk_reached_with_lim : forall md i L m pathp,
  walk_reached md i (with_lim L m) pathp = walk_reached md i m pathp.
Proof.
  intros. unfold walk_reached.
  change (m_fs (with_lim L m)) with (m_fs m).
  change (m_cwd (with_lim L m)) with (m_cwd m).
  reflexivity.
Qed.

Lemma lim_at_walk_refusals : forall md (pathp : word) Pr, lim_at Pr ->
  lim_at (fun i m => walk_refusals md pathp (Pr i m)).
Proof.
  intros md pathp Pr HP L i m o [H | (Hnu & es & e & Hw & Hin & -> & Hnot)].
  - destruct (HP L i m o H) as [Ho Hc]. split; [exact Ho | left; exact Hc].
  - split; [reflexivity|]. right. split.
    + intro Hu. apply Hnu. exact (lim_at_back Pr HP L i m Unmodeled Hu).
    + exists es, e. split; [rewrite walk_reached_with_lim; exact Hw|].
      split; [exact Hin|]. split; [reflexivity|].
      intros m1 evs1 Hs. apply (Hnot (with_lim (mlim m) m1) evs1).
      exact (lim_at_back Pr HP L i m _ Hs).
Qed.

Lemma lim_at_getname_refusals :
  forall (lead : list (word * nat)) (pathp : word) Pr, lim_at Pr ->
  lim_at (fun i m => getname_refusals lead pathp (Pr i m)).
Proof.
  intros lead pathp Pr HP L i m o [H | (Hnu & reads & e & Hr & Hin & -> & Hnot)].
  - destruct (HP L i m o H) as [Ho Hc]. split; [exact Ho | left; exact Hc].
  - split; [reflexivity|]. right. split.
    + intro Hu. apply Hnu. exact (lim_at_back Pr HP L i m Unmodeled Hu).
    + exists reads, e. split; [exact Hr|]. split; [exact Hin|]. split; [reflexivity|].
      intros m1 evs1 Hs. apply (Hnot (with_lim (mlim m) m1) evs1).
      exact (lim_at_back Pr HP L i m _ Hs).
Qed.

Lemma lc_getname_refusals :
  forall (lead : list (word * nat)) (pathp : word) (c : Sys SyscallEffect),
  lfv c -> lfv (getname_refusals lead pathp c).
Proof.
  intros lead pathp c Hc L i m o [H | (Hnu & reads & e & Hr & Hin & -> & Hnot)].
  - destruct (Hc L i m o H) as [Ho Hc']. split; [exact Ho | left; exact Hc'].
  - split; [reflexivity|]. right. split.
    + intro Hu. apply Hnu. exact (lim_frame_back_any c Hc L i m Unmodeled Hu).
    + exists reads, e. split; [exact Hr|]. split; [exact Hin|]. split; [reflexivity|].
      intros m1 evs1 Hs. apply (Hnot (with_lim (mlim m) m1) evs1).
      exact (lim_frame_back_any c Hc L i m _ Hs).
Qed.

Lemma lim_at_record_copyins : forall (Lr : SyscallInput -> list (word * nat)) Pr,
  lim_at Pr -> lim_at (fun i m => record_copyins (Lr i) (Pr i m)).
Proof.
  intros Lr Pr HP L i m o H. unfold record_copyins, bind, pure in *.
  destruct o as [y m2 evs|].
  - destruct H as (x & m1 & evs1 & evs2 & Hx & Hy & ->).
    injection Hy as -> -> ->.
    destruct (HP L i m _ Hx) as [Ho Hc].
    split; [exact Ho|].
    exists x, (with_lim L m1), evs1, []. split; [exact Hc|].
    split; reflexivity.
  - split; [exact I|].
    destruct H as [H | (x & m1 & evs1 & Hx & Hy)];
      [left; exact (proj2 (HP L i m Unmodeled H)) | discriminate Hy].
Qed.

Lemma lim_at_if : forall (b : bool) Pr Q, lim_at Pr -> lim_at Q ->
  lim_at (fun i m => if b then Pr i m else Q i m).
Proof. intros b Pr Q HP HQ. destruct b; assumption. Qed.

Lemma lim_at_if_input : forall (b : SyscallInput -> bool) Pr Q,
  lim_at Pr -> lim_at Q ->
  lim_at (fun i m => if b i then Pr i m else Q i m).
Proof. intros b Pr Q HP HQ L i m o. destruct (b i); [apply HP|apply HQ]. Qed.

Lemma lim_at_const : forall c, lfv c -> lim_at (fun _ _ => c).
Proof. intros c Hc L i m o H. exact (Hc L i m o H). Qed.

Lemma lim_at_if_fds : forall (b : SyscallInput -> list (word * FdEntry) -> bool) Pr Q,
  lim_at Pr -> lim_at Q ->
  lim_at (fun i m => if b i (m_fds m) then Pr i m else Q i m).
Proof.
  intros b Pr Q HP HQ L i m o H. cbv beta in H |- *.
  change (m_fds (with_lim L m)) with (m_fds m).
  destruct (b i (m_fds m)); [exact (HP L i m o H) | exact (HQ L i m o H)].
Qed.

Lemma lim_at_unused_fd_none : lim_at (fun _ m => unused_fd_none_spec m).
Proof.
  intros L i m o H. cbv beta in H |- *. unfold unused_fd_none_spec in *.
  change (m_nofile (with_lim L m)) with (m_nofile m).
  change (m_fds (with_lim L m)) with (m_fds m).
  destruct (bv_unsigned (m_nofile m) <=? bv_unsigned (alloc_fd (m_fds m)) + 1)%Z.
  - exact (lc_err_ret m_vm EMFILE L i m o H).
  - exact (lc_unmodeled m_vm L i m o H).
Qed.

Ltac lim_at_walk :=
  apply lim_frame_of_at;
  repeat first
    [ apply lim_at_getname_refusals
    | apply lim_at_walk_refusals
    | apply lim_at_record_copyins
    | apply lim_at_if
    | apply lim_at_if_input
    | (apply lim_at_const; solve [lim_walk]) ];
  apply lim_at_of_frame; lim_walk.

(* -------------------------------------------------------------------------
   The write family's transformers
   ------------------------------------------------------------------------- *)

Lemma lc_tr_write_fault_extend : forall fs p off u,
  write_fault_extend fs p off = Some u -> lim_frame_tr m_vm u.
Proof.
  intros fs p off u H. unfold write_fault_extend in H. cbv zeta in H.
  destruct (negb (modeled_zero_fill (bv_unsigned off) (fs_ino_data fs p)));
    [discriminate H|].
  injection H as <-. intros c Hc. lim_walk.
Qed.

Lemma lc_tr_write_fault_keep : lim_frame_tr m_vm write_fault_keep.
Proof. intros c Hc. exact Hc. Qed.

Lemma lc_write_file_tail : forall mp buf count fault place,
  (forall u, fault = Some u -> lim_frame_tr m_vm u) ->
  (forall bs u, place bs = Some u -> lim_frame_tr m_vm u) ->
  lfv (write_file_tail mp buf count fault place).
Proof.
  intros mp buf count fault place Hf Hp. unfold write_file_tail.
  destruct (negb (w_is0 count) &&
            Nat.eqb (length (write_source mp buf count)) 0)%bool.
  - destruct fault as [u|] eqn:E.
    + exact (Hf u eq_refl _ (lc_err_ret m_vm EFAULT)).
    + apply lc_unmodeled.
  - assert (Hd : lfv
      match place (write_source mp buf count) with
      | None => unmodeled
      | Some upd => upd (write_ledger buf count (write_source mp buf count))
      end).
    { destruct (place (write_source mp buf count)) as [u|] eqn:E.
      - apply (Hp _ u E). unfold write_ledger. lim_walk.
      - apply lc_unmodeled. }
    destruct (w_is0 count); [| exact Hd].
    unfold access_ok_zero. lim_walk.
Qed.

Lemma lc_writev_file_arm : forall mp iov iovcnt off room fault place,
  (forall u, fault = Some u -> lim_frame_tr m_vm u) ->
  (forall bs u, place bs = Some u -> lim_frame_tr m_vm u) ->
  lfv (writev_file_arm mp iov iovcnt off room fault place).
Proof.
  intros mp iov iovcnt off room fault place Hf Hp. unfold writev_file_arm.
  apply lc_record_copyins.
  destruct (import_iovecs mp iov (iovcnt32 iovcnt)) as [iovs0 | |];
    [| apply lc_err_ret | apply lc_err_ret].
  cbn zeta.
  destruct (Z.eqb (iovs_total (cap_iovecs iovs0)) 0); [apply lc_ret_only|].
  destruct (rw_pos_einvalb off (iovs_total (cap_iovecs iovs0)));
    [apply lc_err_ret|].
  destruct (match room with None => false | Some r => (r <=? 0)%Z end);
    [apply lc_err_ret|].
  set (bs := match room with
             | None => writev_gathered mp iovs0
             | Some r => writev_cut r (writev_gathered mp iovs0)
             end).
  destruct (Nat.eqb (length bs) 0).
  - destruct fault as [u|] eqn:E.
    + exact (Hf u eq_refl _ (lc_err_ret m_vm EFAULT)).
    + unfold writev_buf_gap; lim_walk.
  - destruct (place bs) as [u|] eqn:E.
    + destruct (addr_is_error_b (len_word bs));
        [unfold writev_buf_gap; lim_walk|].
      apply (Hp _ u E). unfold writev_ledger. lim_walk.
    + unfold writev_buf_gap; lim_walk.
Qed.

Ltac lim_tr_from_eq :=
  match goal with
  | H : _ = Some ?u |- lim_frame_tr _ ?u =>
      repeat first
        [ discriminate H
        | match type of H with
          | ?f _ = _ => progress unfold f in H
          | ?f _ _ = _ => progress unfold f in H
          | ?f _ _ _ = _ => progress unfold f in H
          | ?f _ _ _ _ = _ => progress unfold f in H
          | ?f _ _ _ _ _ = _ => progress unfold f in H
          | context [if ?b then _ else _] => destruct b
          | context [match ?x with _ => _ end] => destruct x
          end ];
      injection H as <-;
      let c := fresh "c" in let Hc := fresh "Hc" in
      intros c Hc; lim_walk
  end.

Ltac lim_rw_step :=
  match goal with
  | |- lim_frame _ (write_file_tail _ _ _ _ _) =>
      apply lc_write_file_tail; intros; cbn beta zeta in *
  | |- lim_frame _ (writev_file_arm _ _ _ _ _ _ _) =>
      apply lc_writev_file_arm; intros; cbn beta zeta in *
  | H : write_fault_extend _ _ _ = Some ?u |- lim_frame_tr _ ?u =>
      exact (lc_tr_write_fault_extend _ _ _ _ H)
  | |- lim_frame_tr _ _ => lim_tr_from_eq
  | H : _ = Some ?u |- lim_frame _ (?u _) =>
      let T := fresh "Htr" in
      assert (T : lim_frame_tr m_vm u) by lim_tr_from_eq; apply T
  | |- lim_frame _ (match ?x with _ => _ end) => destruct x eqn:?
  end.

Ltac lim_rw_walk := intros; repeat (cbn beta zeta iota; first [lim_rw_step | lim_step]).

Ltac lim_extra_step ::= lim_rw_step.

(** The same constructs met inside a two-program walk, where both programs
    are the same term: prove the frame and lift it. *)
Ltac lim_extra_step2 ::=
  match goal with
  | |- lim2 _ _ _ ?c ?c' =>
      constr_eq c c';
      lazymatch c with
      | write_file_tail _ _ _ _ _ => idtac
      | writev_file_arm _ _ _ _ _ _ _ => idtac
      | ?u _ => is_var u
      end;
      apply l2_of_frame; solve [lim_rw_walk]
  end.
