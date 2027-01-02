(* SPDX-License-Identifier: MIT *)
(* LPS new: normalize resource observations, retain native syscall guards. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From LinuxProcessSemantics.Common Require Import PropExec MmapSim AllocSim.
Import ListNotations.
Open Scope Z_scope.

Definition mapped_blocks m := vm_maps (m_vmmaps m).
Definition map_region := mmap_model.
Definition release_region := munmap_model.
Definition resize_break := brk_model.

(* Consumers carry this proposition, rather than unfolding placement policy. *)
Definition placement_supported (ms : machine_state) (m : Model) : Prop := place_declined_b (m_kernel m) (m_vmmaps m) (ms_gpr ms 0)
  (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false.
Definition mapping_granted ms m a : Prop :=
  mmap_args_ok ms /\ placement_supported ms m /\
  grant_ok (ms_gpr ms 0) m a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true.

Theorem map_syscall_sound segs ms x8 m a :
  bv_unsigned x8 = 222 -> mapping_granted ms m a ->
  syscall_spec (sys_input segs ms x8) m
    (Ok (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])
        (map_region a (page_round_up (ms_gpr ms 1)) m) []).
Proof.
  intros Hno (Ha & Hsupported & Hg).
  exact (mmap_succ_ok segs ms x8 m a Hno Ha Hsupported Hg).
Qed.

Lemma map_records_region a n m : mapped_blocks (map_region a n m) = (a,n) :: mapped_blocks m.
Proof. reflexivity. Qed.

Theorem release_syscall_sound segs ms x8 m :
  bv_unsigned x8 = 215 -> munmap_args_ok ms m ->
  syscall_spec (sys_input segs ms x8) m
    (Ok (munmap_eff ms)
      (release_region (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) m) []).
Proof. apply munmap_ok. Qed.

(* A permitted success is not a proof that every allowed outcome succeeds. *)
Definition release_refusal_allowed (errno : Z) : Prop := In errno munmap_errnos.
Theorem release_refusal_sound segs ms x8 m errno :
  bv_unsigned x8 = 215 -> munmap_args_ok ms m -> release_refusal_allowed errno ->
  syscall_spec (sys_input segs ms x8) m (Ok (mkEffect (errno_ret errno) [] []) m []).
Proof. intros Hno Ha He. exact (munmap_fail_ok segs ms x8 m errno Hno Ha He). Qed.

Theorem resize_break_sound segs ms x8 m r :
  bv_unsigned x8 = 214 -> brk_resolution_ok m (ms_gpr ms 0) r ->
  syscall_spec (sys_input segs ms x8) m
    (Ok (mkEffectU r [] (brk_zeros (ms_gpr ms 0) r (vm_brk (m_vmmaps m)))
      (brk_unmaps r (vm_brk (m_vmmaps m))) [] [])
      (resize_break (ms_gpr ms 0) r m) []).
Proof. apply brk_ok_intro. Qed.

(* This is the exact-mapping case used by the allocator ledger. Partial unmaps
   deliberately do not satisfy this interface unless their own facts prove it. *)
Definition exact_release (a n : word) (blocks : list (word * word)) : Prop :=
  0 < bv_unsigned n /\
  (forall b s, In (b,s) blocks -> 0 < bv_unsigned s) /\
  (forall b s, In (b,s) blocks -> b = a -> s = n) /\
  (forall b s, In (b,s) blocks -> b <> a ->
     bv_unsigned b + bv_unsigned s <= bv_unsigned a \/
     bv_unsigned a + bv_unsigned n <= bv_unsigned b).

Theorem release_exact_mapping a n m :
  exact_release a n (mapped_blocks m) ->
  mapped_blocks (release_region a n m) = map_remove (mapped_blocks m) a.
Proof.
  intros (Hn & Hpos & Hunique & Hdisj).
  change (maps_subtract (mapped_blocks m) (bv_unsigned a)
    (bv_unsigned a + bv_unsigned n) = map_remove (mapped_blocks m) a).
  apply maps_subtract_exact; assumption.
Qed.

Lemma map_remove_absent blocks a :
  (forall b s, In (b,s) blocks -> b <> a) -> map_remove blocks a = blocks.
Proof.
  induction blocks as [|[b s] rest IH]; intros H; [reflexivity|].
  assert (Hba : b <> a) by (apply (H b s); left; reflexivity).
  assert (Hb : bv_eqb b a = false).
  { destruct (bv_eqb b a) eqn:E; [apply bv_eqb_eq in E; contradiction|reflexivity]. }
  unfold map_remove in *. cbn [List.filter fst]. rewrite Hb. cbn [negb].
  f_equal. apply IH. intros b' s' HI. apply (H b' s'); right; exact HI.
Qed.

Theorem map_then_release_balanced a n before :
  exact_release a n (mapped_blocks (map_region a n before)) ->
  (forall b s, In (b,s) (mapped_blocks before) -> b <> a) ->
  mapped_blocks (release_region a n (map_region a n before)) = mapped_blocks before.
Proof.
  intros HE Hfresh. rewrite (release_exact_mapping a n _ HE), map_records_region.
  unfold map_remove at 1. cbn [List.filter fst].
  assert (E : bv_eqb a a = true) by (unfold bv_eqb; apply Z.eqb_refl).
  rewrite E. cbn [negb].
  apply map_remove_absent, Hfresh.
Qed.

(* Budget charging changed between versions; its definition is kept here. *)
Definition break_charge (h : VmMaps) (r : word) : Z := brk_grow_bytes h r.
Lemma break_charge_aligned h r :
  bv_unsigned (vm_brk h) mod page_size = 0 ->
  bv_unsigned r mod page_size = 0 ->
  bv_unsigned (vm_brk h) <= bv_unsigned r ->
  break_charge h r = bv_unsigned r - bv_unsigned (vm_brk h).
Proof.
  intros Hold Hnew Hle. unfold break_charge, brk_grow_bytes.
  rewrite !page_round_up_Z_aligned by
    (try assumption; pose proof (u64_range r); pose proof (u64_range (vm_brk h)); lia).
  apply Z.max_r. lia.
Qed.

Definition vm_boundary_checked :=
  (map_syscall_sound, map_records_region, release_syscall_sound, release_refusal_sound,
   resize_break_sound, release_exact_mapping, map_then_release_balanced, break_charge_aligned).
Print Assumptions vm_boundary_checked.
