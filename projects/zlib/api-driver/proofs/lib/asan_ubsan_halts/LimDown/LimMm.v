(* SPDX-License-Identifier: MIT *)
(** * LimDown.LimMm — the memory arms: their constructions commute with
    [with_lim], their budget gates are monotone in the limit, and the arms
    are monotone ([lim_mono]) or frames. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs.
From LinuxProcessSemantics Require Import LinuxProcessSem.Vdso.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import VmMapsDisjoint.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_halts.LimDown Require Import LimBase LimFrame.
Import ListNotations.
Open Scope bv_scope.
Open Scope sys_scope.

(* =========================================================================
   Constructions
   ========================================================================= *)

Lemma forget_vm_ranges_with_lim : forall rs L m,
  forget_vm_ranges rs (with_lim L m) = with_lim L (forget_vm_ranges rs m).
Proof.
  induction rs as [|[a n] rs IH]; intros L m; [reflexivity|].
  cbn [forget_vm_ranges]. rewrite <- IH. reflexivity.
Qed.

Lemma with_brk_next_with_lim : forall L m req r,
  with_brk_next (with_lim L m) req r = with_lim L (with_brk_next m req r).
Proof.
  intros L m req r. unfold with_brk_next. cbn zeta.
  change (m_vmmaps (with_lim L m)) with (lim_vm L (m_vmmaps m)).
  change (vm_brk (lim_vm L (m_vmmaps m))) with (vm_brk (m_vmmaps m)).
  change (with_vmmaps (brk_model_next (lim_vm L (m_vmmaps m)) req r) (with_lim L m))
    with (with_lim L (with_vmmaps (brk_model_next (m_vmmaps m) req r) m)).
  apply forget_vm_ranges_with_lim.
Qed.

Lemma with_mmap_backing_with_lim : forall flags a n L m,
  with_mmap_backing flags a n (with_lim L m) = with_lim L (with_mmap_backing flags a n m).
Proof. intros. unfold with_mmap_backing. destruct (mmap_noreserve_b flags); reflexivity. Qed.

Lemma with_mmap_replacement_with_lim : forall flags a n L m,
  with_mmap_replacement flags a n (with_lim L m)
  = with_lim L (with_mmap_replacement flags a n m).
Proof.
  intros. unfold with_mmap_replacement.
  change (vm_forget_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n) (with_lim L m))
    with (with_lim L (vm_forget_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n) m)).
  apply with_mmap_backing_with_lim.
Qed.

Lemma mlim_forget_vm_ranges : forall rs m, mlim (forget_vm_ranges rs m) = mlim m.
Proof. intros. unfold mlim. rewrite vmm_forget_ranges. reflexivity. Qed.

Lemma mlim_with_brk_next : forall m req r, mlim (with_brk_next m req r) = mlim m.
Proof. intros. unfold mlim. rewrite vmm_brk_next. reflexivity. Qed.

Lemma mlim_with_mmap_backing : forall flags a n m,
  mlim (with_mmap_backing flags a n m) = mlim m.
Proof. intros. unfold mlim. rewrite vmm_mmap_backing. reflexivity. Qed.

Lemma mlim_with_mmap_replacement : forall flags a n m,
  mlim (with_mmap_replacement flags a n m) = mlim m.
Proof. intros. unfold mlim. rewrite vmm_mmap_replacement. reflexivity. Qed.

(* =========================================================================
   Gates
   ========================================================================= *)

Lemma vbwl_mono : forall M L, (mlim M <= L)%Z ->
  vm_backing_within_limit M = true -> vm_backing_within_limit (with_lim L M) = true.
Proof.
  unfold vm_backing_within_limit, mlim. intros M L HL H.
  change (vm_backing_used (with_lim L M)) with (vm_backing_used M).
  change (vm_limit (m_vmmaps (with_lim L M))) with L.
  rewrite Z.leb_le in *. exact (Z.le_trans _ _ _ H HL).
Qed.

Lemma brk_r_ok_mono : forall m req r L, (mlim m <= L)%Z ->
  brk_r_ok m req r = true -> brk_r_ok (with_lim L m) req r = true.
Proof.
  intros m req r L HL H. unfold brk_r_ok, brk_grow_ok, brk_budget_ok in *. lim_unwrap.
  unfold mlim in HL.
  set (u := (vm_backing_used m + brk_grow_bytes (m_vmmaps m) r)%Z) in *.
  assert (Hb : (u <=? vm_limit (m_vmmaps m))%Z = true -> (u <=? L)%Z = true)
    by (rewrite !Z.leb_le; intro Hu; exact (Z.le_trans _ _ _ Hu HL)).
  revert H Hb. generalize (u <=? vm_limit (m_vmmaps m))%Z (u <=? L)%Z.
  intros b1 b2 H Hb.
  destruct b1; [rewrite (Hb eq_refl); exact H|].
  destruct b2; [|exact H].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         end; rewrite ?andb_true_r, ?andb_false_r in *; try reflexivity; try exact H;
    try discriminate H.
Qed.

Lemma mmap_noreserve_backed_ok_mono : forall flags m nZ L, (mlim m <= L)%Z ->
  mmap_noreserve_backed_ok flags m nZ = true ->
  mmap_noreserve_backed_ok flags (with_lim L m) nZ = true.
Proof.
  intros flags m nZ L HL H. unfold mmap_noreserve_backed_ok in *.
  destruct (mmap_noreserve_b flags); [reflexivity|].
  lim_unwrap. unfold mlim in HL. rewrite Z.leb_le in *. exact (Z.le_trans _ _ _ H HL).
Qed.

Lemma mmap_fixed_rw_budget_ok_mono : forall flags m addr n L, (mlim m <= L)%Z ->
  mmap_fixed_rw_budget_ok flags m addr n = true ->
  mmap_fixed_rw_budget_ok flags (with_lim L m) addr n = true.
Proof.
  intros flags m addr n L HL H. unfold mmap_fixed_rw_budget_ok in *.
  change (with_vmmaps (mmap_fixed_rw_next (m_vmmaps (with_lim L m)) addr n) (with_lim L m))
    with (with_lim L (with_vmmaps (mmap_fixed_rw_next (m_vmmaps m) addr n) m)).
  rewrite with_mmap_replacement_with_lim.
  apply vbwl_mono; [rewrite mlim_with_mmap_replacement; exact HL | exact H].
Qed.

Lemma mmap_fixed_rw_span_budget_ok_mono : forall flags m addr n L, (mlim m <= L)%Z ->
  mmap_fixed_rw_span_budget_ok flags m addr n = true ->
  mmap_fixed_rw_span_budget_ok flags (with_lim L m) addr n = true.
Proof.
  intros flags m addr n L HL H. unfold mmap_fixed_rw_span_budget_ok in *.
  change (with_vmmaps (mmap_fixed_rw_span_next (m_vmmaps (with_lim L m)) addr n) (with_lim L m))
    with (with_lim L (with_vmmaps (mmap_fixed_rw_span_next (m_vmmaps m) addr n) m)).
  rewrite with_mmap_replacement_with_lim.
  apply vbwl_mono; [rewrite mlim_with_mmap_replacement; exact HL | exact H].
Qed.

Lemma mprotect_budget_ok_mono : forall m addr n L, (mlim m <= L)%Z ->
  mprotect_budget_ok m addr n = true -> mprotect_budget_ok (with_lim L m) addr n = true.
Proof.
  intros m addr n L HL H. unfold mprotect_budget_ok in *.
  change (mprotect_model_next (with_lim L m) addr n)
    with (with_lim L (mprotect_model_next m addr n)).
  apply vbwl_mono; [exact HL | exact H].
Qed.

Lemma mremap_model_next_with_lim : forall L m old old_n dst new_n,
  mremap_model_next (with_lim L m) old old_n dst new_n
  = with_lim L (mremap_model_next m old old_n dst new_n).
Proof. reflexivity. Qed.

Lemma mremap_final_budget_b_mono : forall m old old_n dst new_n L, (mlim m <= L)%Z ->
  mremap_final_budget_b m old old_n dst new_n = true ->
  mremap_final_budget_b (with_lim L m) old old_n dst new_n = true.
Proof.
  intros m old old_n dst new_n L HL H. unfold mremap_final_budget_b in *.
  rewrite mremap_model_next_with_lim.
  apply vbwl_mono; [exact HL | exact H].
Qed.

Lemma mremap_dst_ok_mono : forall m old_nZ new_nZ old old_n dst new_n L, (mlim m <= L)%Z ->
  mremap_dst_ok m old_nZ new_nZ old old_n dst new_n ->
  mremap_dst_ok (with_lim L m) old_nZ new_nZ old old_n dst new_n.
Proof.
  intros m old_nZ new_nZ old old_n dst new_n L HL [Hp Hf]. split; [exact Hp|].
  unfold mremap_fresh_b in *. cbv zeta in *.
  apply andb_true_iff in Hf as [Hf1 Hf2]. apply andb_true_iff. split; [exact Hf1|].
  exact (mremap_final_budget_b_mono _ _ _ _ _ _ HL Hf2).
Qed.

(* =========================================================================
   The hooks, and the monotone walk
   ========================================================================= *)

Ltac lim_extra_eq ::=
  repeat match goal with
  | |- context [with_brk_next (with_lim _ _) _ _] => rewrite with_brk_next_with_lim
  | |- context [forget_vm_ranges _ (with_lim _ _)] => rewrite forget_vm_ranges_with_lim
  | |- context [with_mmap_replacement _ _ _ (with_lim _ _)] =>
      rewrite with_mmap_replacement_with_lim
  | |- context [with_mmap_backing _ _ _ (with_lim _ _)] => rewrite with_mmap_backing_with_lim
  end.

Ltac lim_reads_limit h ::=
  match h with
  | vm_backing_within_limit => idtac | materialize_model_accesses => idtac
  | brk_budget_ok => idtac | brk_grow_ok => idtac | brk_r_ok => idtac
  | brk_budget_refused_b => idtac
  | mmap_noreserve_backed_ok => idtac | mmap_fixed_rw_budget_ok => idtac
  | mmap_fixed_rw_span_budget_ok => idtac | mmap_budget_refused_b => idtac
  | mprotect_budget_ok => idtac | mprotect_budget_refused_b => idtac
  | mremap_final_budget_b => idtac | mremap_inplace_grow_b => idtac
  | mremap_fresh_b => idtac | mremap_dst_ok => idtac | mremap_move_budget_b => idtac
  | mremap_budget_refused_b => idtac
  end.

Ltac lim_pres_rw ::=
  unfold mlim; rewrite ?vmm_forget_ranges, ?vmm_brk_next, ?vmm_mmap_backing, ?vmm_mmap_replacement,
          ?vmm_mmap_destroyed, ?vmm_vmmaps, ?vmm_backing, ?vmm_forget_range,
          ?vmm_mremap_next, ?vmm_resize_backing, ?vmm_madvise_next.

Ltac lim_gate1 H :=
  first
    [ exact_syn H
    | lazymatch type of H with
      | brk_r_ok _ _ _ = true => refine (brk_r_ok_mono _ _ _ _ _ H); assumption
      | mmap_noreserve_backed_ok _ _ _ = true =>
          refine (mmap_noreserve_backed_ok_mono _ _ _ _ _ H); assumption
      | mmap_fixed_rw_budget_ok _ _ _ _ = true =>
          refine (mmap_fixed_rw_budget_ok_mono _ _ _ _ _ _ H); assumption
      | mmap_fixed_rw_span_budget_ok _ _ _ _ = true =>
          refine (mmap_fixed_rw_span_budget_ok_mono _ _ _ _ _ _ H); assumption
      | mprotect_budget_ok _ _ _ = true =>
          refine (mprotect_budget_ok_mono _ _ _ _ _ H); assumption
      | mremap_final_budget_b _ _ _ _ _ = true =>
          refine (mremap_final_budget_b_mono _ _ _ _ _ _ _ H); assumption
      | mremap_dst_ok _ _ _ _ _ _ _ =>
          refine (mremap_dst_ok_mono _ _ _ _ _ _ _ _ _ H); assumption
      end
    | lim_unwrap; exact H ].

Ltac lim_gate H ::=
  first [ lim_gate1 H
        | let H1 := fresh "HP" in let H2 := fresh "HP" in
          destruct H as [H1 H2]; split; [lim_gate1 H1 | lim_gate1 H2] ].

Ltac lim_mono_step :=
  match goal with
  | |- lim_mono _ (if ?b then _ else _) => destruct b
  | |- lim_mono _ (bind get_model _) =>
      apply lm_bind_get_model_dep; intros;
      repeat (cbn beta zeta iota; first [ progress lim_unwrap | lim_step2 ])
  | |- lim_mono _ (alt _ _) => apply lm_alt
  | |- lim_mono _ _ => solve [ apply lm_of_frame; lim_walk ]
  | |- lim_mono _ ?c => let h := lim_head c in progress unfold h
  end.

Ltac lim_mono_walk := intros; repeat (cbn beta zeta iota; lim_mono_step).

Lemma lm_brk_spec : forall req, lim_mono mlim (brk_spec req).
Proof. intros; unfold brk_spec; lim_mono_walk. Qed.

Lemma lm_mprotect_spec : forall addr len prot, lim_mono mlim (mprotect_spec addr len prot).
Proof. intros; unfold mprotect_spec; lim_mono_walk. Qed.

Lemma lm_mremap_spec : forall old old_size new_size flags,
  lim_mono mlim (mremap_spec old old_size new_size flags).
Proof.
  intros; unfold mremap_spec.
  destruct (negb (Z.eqb (bv_unsigned flags) MREMAP_MAYMOVE)); [lim_mono_walk|].
  destruct (negb (Z.eqb (bv_unsigned old mod page_size) 0)); [lim_mono_walk|].
  destruct (page_align_is0_b new_size); [lim_mono_walk|].
  destruct (TASK_SIZE <? page_round_up_Z (bv_unsigned new_size))%Z; [lim_mono_walk|].
  destruct (page_align_is0_b old_size); lim_mono_walk.
Qed.

Lemma lm_mmap_spec : forall addr len prot flags fd off,
  lim_mono mlim (mmap_spec addr len prot flags fd off).
Proof.
  intros; unfold mmap_spec.
  destruct (negb (mmap_off_aligned_b off)); [lim_mono_walk|].
  destruct (negb (mmap_anon_b flags)); [lim_mono_walk|].
  destruct (w_is0 len); [lim_mono_walk|].
  destruct (mmap_modeled_b prot flags off); [lim_mono_walk|].
  destruct (mmap_noaccess_b prot flags off); [lim_mono_walk|].
  destruct (mmap_fixed_noaccess_b prot flags off); [lim_mono_walk|].
  destruct (mmap_fixed_rw_b prot flags off); [lim_mono_walk|].
  destruct (mmap_noreplace_noaccess_b prot flags off); [lim_mono_walk|].
  destruct (mmap_noreplace_rw_b prot flags off); lim_mono_walk.
Qed.

Lemma lc_munmap_spec : forall addr len, lim_frame mlim (munmap_spec addr len).
Proof. intros; unfold munmap_spec; lim_walk. Qed.

Lemma lc_madvise_spec : forall addr len advice, lim_frame mlim (madvise_spec addr len advice).
Proof. intros; unfold madvise_spec; lim_walk. Qed.
