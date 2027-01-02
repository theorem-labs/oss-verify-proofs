(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Lib.NodesAmmFO — the memory-management outcomes of [Lib.NodesA_mm] at the release spec, filtered

    [Lib.NodesA_mm] builds the ASan runtime's mmap / munmap nodes from a characterisation of
    [syscall_spec]: under lps patch 04 an anonymous or fixed mapping that the model can serve had the
    grant as its only outcome.  The release spec offers the errnos beside every grant (and, for a
    MAP_FIXED over live memory, an errno that destroys the range); at the filtered step
    [Run.sstep_cfg rz_cfg] such a refusal is spurious as soon as a grant exists.  This file
    states the outcomes at the release spec through the executable checks ([mmap34_check],
    [fixedrw_check], munmap's [MmapSim.munmap_check_modeled]), the grant, the case split on any outcome,
    and that an errno beside a grant is spurious; [node_ok_spec_fo] is [Lib.NodesA_mm.node_ok_mm] over
    the filtered step, whose converse covers the outcomes that are not spurious refusals. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Mprotect.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Placement.   (*          the 7706 placement rule *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.FO.FOCore Core.FO.FOStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.FO.RzCfg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec Core.MmapSim Core.AllocSim
  Asan.AS.ShapeAlg Asan.AS.AgentLib Asan.AS.RefNodes Asan.AS.AsanCeil Asan.AS.NodesFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* The mmap gates of flags with core 34 and 50 (copies of AS.AsanNodesMmLib.mmap_gates_core34 and
   AS.AsanNodesLibE.mmap_gates_core50: requiring AsanNodesMmLib would bring its global
   [Zify.zify_convert_to_euclidean_division_equations_flag] setting into every file that requires this one). *)
Lemma gates_core34 : forall flags,
  mmap_flags_core flags = 34 ->
  mmap_modeled_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = true
  /\ mmap_modeled_b (Z_to_bv 64 0) flags (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b (Z_to_bv 64 0) flags (Z_to_bv 64 0) = true.
Proof.
  intros flags Hc. unfold mmap_modeled_b, mmap_noaccess_b. rewrite Hc.
  repeat split; vm_compute; reflexivity.
Qed.

Lemma gates_core50 : forall flags prot,
  mmap_flags_core flags = 50 ->
  mmap_modeled_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_noaccess_b prot flags (Z_to_bv 64 0) = false
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 0) flags (Z_to_bv 64 0) = true
  /\ mmap_fixed_noaccess_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = false
  /\ mmap_fixed_rw_b (Z_to_bv 64 3) flags (Z_to_bv 64 0) = true.
Proof.
  intros flags prot Hc. unfold mmap_modeled_b, mmap_noaccess_b, mmap_fixed_noaccess_b, mmap_fixed_rw_b.
  rewrite Hc. repeat split; try (vm_compute; reflexivity).
  all: destruct (bv_unsigned prot =? _)%Z; vm_compute; reflexivity.
Qed.

(*         (lps         , #2049): an anonymous mmap is granted only at the address of the Linux placement rule
   [Placement.linux_place_is] (and answered unmodeled where [place_declined_b] holds).  That address passes the
   old any-free-address guard [grant_ok_na_pin]. *)
Lemma page_round_up_pos_al : forall len, 0 < len ->
  0 < page_round_up_Z len /\ page_round_up_Z len mod page_size = 0.
Proof.
  intros len Hl. split.
  - pose proof (Placement.page_round_up_Z_ge len). lia.
  - apply Placement.page_round_up_Z_aligned.
Qed.

Lemma place_pin : forall mo hint nZ (a : word),
  0 < nZ -> nZ mod page_size = 0 ->
  Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ a = true ->
  grant_ok_na_pin mo a nZ = true.
Proof.
  intros mo hint nZ a Hp Ha H.
  destruct (Placement.linux_place_is_admissible _ _ _ _ _ Hp Ha H) as (H1 & H2 & H3 & H4).
  unfold grant_ok_na_pin. rewrite (proj2 (Z.eqb_eq _ _) H1), (proj2 (Z.ltb_lt _ _) H2), (proj2 (Z.leb_le _ _) H3), H4.
  reflexivity.
Qed.

Section NodesAmmFO.
Variable segs : list Segment.

(** [Lib.NodesA_mm.node_ok_mm] over the filtered step: the successors are the listed outcomes, none of
    them a spurious refusal; every other outcome of the spec is a spurious refusal that keeps the
    process running. *)
Lemma node_ok_spec_fo : forall ms mo x8 (I : Type) (eff : I -> SyscallEffect) (mdl : I -> Model),
  m_halted mo = None -> ms_svc_pending ms = Some x8 ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) [])) ->
  (forall o, syscall_spec (sys_input segs ms x8) mo o ->
     (exists i, o = Ok (eff i) (mdl i) [])
     \/ (exists e m', o = Ok e m' [] /\ m_halted m' = None
                      /\ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e)) ->
  (forall i, ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo (eff i)) ->
  (forall i, syscall_effect_accesses (eff i) = []) ->
  (forall i, m_halted (mdl i) = None) ->
  ShapeAlg.node_ok segs (mkCfg ms mo) I (fun _ => [])
    (fun i => mkCfg (advance_past_svc (apply_effect ms (eff i))) (mdl i)).
Proof.
  intros ms mo x8 I eff mdl Hh Hsvc Hsound Hcompl Hns Hacc Hnh.
  apply (node_chk_fo segs ms mo x8 I eff mdl (fun _ => []) Hh Hsvc).
  - intros i. apply check_syscall_ok_iff. exact (Hsound i).
  - exact Hns.
  - intros e m' ev Hc Hn. apply check_syscall_ok_iff in Hc.
    destruct (Hcompl _ Hc) as [(i & Ei) | (e' & m'' & Ei & _ & Hsp)]; injection Ei as Ee Em Ev; subst.
    + exists i. repeat split.
    + contradiction.
  - intros e Hc. apply check_syscall_err_iff in Hc.
    destruct (Hcompl _ Hc) as [(i & Ei) | (e' & m'' & Ei & _)]; discriminate Ei.
  - intros e m' ev Hc. apply check_syscall_ok_iff in Hc.
    destruct (Hcompl _ Hc) as [(i & Ei) | (e' & m'' & Ei & Hh'' & _)]; injection Ei as Ee Em Ev; subst;
      [exact (Hnh i) | exact Hh''].
  - exact Hacc.
Qed.

(** A placement below the allocation top is not an errno answer. *)
Lemma pin_errno_false : forall mo (a : word) nZ,
  0 <= nZ -> grant_ok_na_pin mo a nZ = true -> errno_ret_in mmap_errnos a = false.
Proof.
  intros mo a nZ HnZ Hg. unfold grant_ok_na_pin in Hg.
  apply andb_prop in Hg as [Hg _]. apply andb_prop in Hg as [_ Htop]. apply Z.leb_le in Htop.
  apply errno_ret_in_below; [reflexivity|].
  alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

Lemma fixed_errno_false : forall mo (addr : word) (len : Z),
  0 < len -> bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps mo) ->
  errno_ret_in mmap_errnos addr = false.
Proof.
  intros mo addr len Hlen Htop. pose proof (page_round_up_Z_bounds len ltac:(lia)).
  apply errno_ret_in_below; [reflexivity|].
  alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

Lemma Z_to_bv_222_no : bv_unsigned (Z_to_bv 64 222) = 222.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------------------------------
   An anonymous private read-write mapping (prot 3, flags 34), no address hint required
   ------------------------------------------------------------------------------------------------ *)

(** [Lib.NodesA_mm.grant_ok34] and [Lib.NodesA_mm.mdl_mmap_rw], spelled out (the same bodies). *)
Definition g34 (mo : Model) (nZ : Z) (a : word) : Prop :=
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z
  /\ (bv_unsigned a + nZ <= alloc_top (m_vmmaps mo))%Z
  /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a (Z_to_bv 64 nZ) = true
  /\ mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true.

Definition mdl34 (mo : Model) (a n : word) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps mo)) ((a, n) :: vm_maps (m_vmmaps mo))
                 (vm_noaccess (m_vmmaps mo)) (vm_start_brk (m_vmmaps mo)) (vm_brk (m_vmmaps mo))
                 (vm_limit (m_vmmaps mo)) (vm_mmap_base (m_vmmaps mo)) (vm_init_sp (m_vmmaps mo))) mo.

Lemma g34_pin : forall mo nZ a, g34 mo nZ a ->
  grant_ok_na_pin mo a nZ = true /\ mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true.
Proof.
  intros mo nZ a (A1 & A2 & A3 & A4 & A5). split; [|exact A5].
  unfold grant_ok_na_pin. rewrite (proj2 (Z.eqb_eq _ _) A1), (proj2 (Z.ltb_lt _ _) A2), (proj2 (Z.leb_le _ _) A3), A4.
  reflexivity.
Qed.

Lemma pin_g34 : forall mo nZ a,
  grant_ok_na_pin mo a nZ = true -> mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true -> g34 mo nZ a.
Proof.
  intros mo nZ a Hg Hb. unfold grant_ok_na_pin in Hg.
  apply andb_prop in Hg as [Hg Hrf]. apply andb_prop in Hg as [Hg Htop]. apply andb_prop in Hg as [Hal Hpos].
  apply Z.eqb_eq in Hal. apply Z.ltb_lt in Hpos. apply Z.leb_le in Htop.
  repeat split; assumption.
Qed.

(*         (7706 #2049): a free range of [g34] at or above [task_unmapped_base] (the placement rule's second
   window) gives the rule an answer; the rule's answer, with the backing bound, is a [g34] grant *)
Lemma place_exists34 : forall mo hint nZ (a : word),
  0 < nZ -> nZ mod page_size = 0 ->
  g34 mo nZ a -> task_unmapped_base <= bv_unsigned a ->
  exists r, Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ r = true.
Proof.
  intros mo hint nZ a Hp Ha (G1 & G2 & G3 & G4 & _) Hlo.
  destruct (Placement.linux_place_exists (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ Hp Ha) as (z & Hz).
  { exists (bv_unsigned a). right. unfold gap_fits. rewrite u64_roundtrip.
    split; [exact G1|]. split; [exact Hlo|]. split; [exact G3|exact G4]. }
  pose proof (Placement.linux_place_admissible _ _ _ _ _ Hp Ha Hz) as (Z1 & Z2 & Z3 & _).
  pose proof (Placement.alloc_top_lt_two_pow_64 (m_vmmaps mo)) as ATL. unfold two_pow_64 in ATL.
  assert (Hz0 : 0 <= z < 2 ^ 64) by (clear - Z2 Z3 ATL Hp; lia).
  exists (Z_to_bv 64 z). apply (proj2 (Placement.linux_place_is_iff _ _ _ _ _ Hp Ha)).
  rewrite u64_lit by exact Hz0. exact Hz.
Qed.

Lemma place_g34 : forall mo hint nZ (a : word),
  0 < nZ -> nZ mod page_size = 0 ->
  Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ a = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true -> g34 mo nZ a.
Proof.
  intros mo hint nZ a Hp Ha H Hb. exact (pin_g34 mo nZ a (place_pin mo hint nZ a Hp Ha H) Hb).
Qed.

Lemma backing34 : forall mo a n, with_mmap_backing (Z_to_bv 64 34) a n (mmap_model a n mo) = mdl34 mo a n.
Proof.
  intros mo a n. unfold with_mmap_backing.
  replace (mmap_noreserve_b (Z_to_bv 64 34)) with false by (vm_compute; reflexivity). reflexivity.
Qed.

Section Anon34.
Variables (ms : machine_state) (mo : Model) (len : Z).
Hypothesis Hlen : 0 < len < 2 ^ 64.
Hypothesis H1 : ms_gpr ms 1 = Z_to_bv 64 len.
Hypothesis H2 : ms_gpr ms 2 = Z_to_bv 64 3.
Hypothesis H3 : ms_gpr ms 3 = Z_to_bv 64 34.
Hypothesis H5 : ms_gpr ms 5 = Z_to_bv 64 0.
(*         (7706 #2049): the call is not one the placement rule declines (a NULL hint never is) *)
Hypothesis Hnd : place_declined_b (m_kernel mo) (m_vmmaps mo) (ms_gpr ms 0) (page_round_up_Z len) = false.

Let nZ := page_round_up_Z len.
Let n := Z_to_bv 64 (page_round_up_Z len).

Lemma mmap34_check : forall eff,
  check_syscall (sys_input segs ms (Z_to_bv 64 222)) eff mo
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mmap_errnos r
        then match zs with [] => CheckOk mo [] | _ => CheckReject end
        else if Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) r
                && mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len)
                && listNN_eqb zs [(r, Z_to_bv 64 (page_round_up_Z len))]
        then CheckOk (with_mmap_backing (Z_to_bv 64 34) r (Z_to_bv 64 (page_round_up_Z len))
                        (mmap_model r (Z_to_bv 64 (page_round_up_Z len)) mo)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof using Hlen H1 H2 H3 H5 Hnd.
  intros eff.
  assert (Hcore : mmap_flags_core (Z_to_bv 64 34) = 34) by (vm_compute; reflexivity).
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  destruct (gates_core34 (Z_to_bv 64 34) Hcore) as (Gm & _ & _).
  rewrite (mmap_check segs ms (Z_to_bv 64 222) mo eff Z_to_bv_222_no). unfold check_mmap.
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0. apply bv_eqb_neq. intros E. rewrite E in Hu1.
    change (bv_unsigned (Z_to_bv 64 0)) with 0 in Hu1. lia. }
  rewrite E1, H2, H3, H5, mmap_off_aligned_b_0, (mmap_anon_b_of_core (Z_to_bv 64 34) _ Hcore eq_refl), Gm.
  cbn [negb]. cbv beta iota zeta. rewrite Hu1, Hnd.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct us; [|reflexivity]. destruct cs; [|reflexivity]. destruct ci; [|reflexivity].
  destruct (errno_ret_in mmap_errnos r); [reflexivity|].
  unfold mmap_model. reflexivity.
Qed.

(*         (7706): the grant premise is the Linux placement (was: grant_ok_na_pin, any free address) *)
Lemma mmap34_grant_spec : forall a,
  Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) a = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo
    (Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
        (with_mmap_backing (Z_to_bv 64 34) a (Z_to_bv 64 (page_round_up_Z len))
           (mmap_model a (Z_to_bv 64 (page_round_up_Z len)) mo)) []).
Proof using Hlen H1 H2 H3 H5 Hnd.
  intros a Hp Hb. pose proof (page_round_up_Z_bounds len ltac:(lia)) as Hb0.
  destruct (page_round_up_pos_al len ltac:(lia)) as [Hpos Hal].
  pose proof (place_pin mo _ _ a Hpos Hal Hp) as Hg.
  apply check_syscall_ok_iff. rewrite mmap34_check. cbv beta iota.
  rewrite (pin_errno_false mo a (page_round_up_Z len) ltac:(lia) Hg), Hp, Hb. cbn [andb].
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

(*         (7706): the grant case also gives the Linux placement of the granted address (added conjunct) *)
Lemma mmap34_spec_cases : forall o,
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo o ->
  (exists r, errno_ret_in mmap_errnos r = true /\ o = Ok (mkEffectU r [] [] [] [] []) mo [])
  \/ (exists a, grant_ok_na_pin mo a (page_round_up_Z len) = true
              /\ Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) a = true
              /\ mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true
              /\ o = Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
                        (with_mmap_backing (Z_to_bv 64 34) a (Z_to_bv 64 (page_round_up_Z len))
                           (mmap_model a (Z_to_bv 64 (page_round_up_Z len)) mo)) []).
Proof using Hlen H1 H2 H3 H5 Hnd.
  destruct (page_round_up_pos_al len ltac:(lia)) as [Hpos Hal].
  intros [eff m' evs|] Ho.
  - apply check_syscall_ok_iff in Ho. rewrite mmap34_check in Ho.
    destruct eff as [r ws zs us cs ci].
    destruct ws; [|discriminate Ho]. destruct us; [|discriminate Ho].
    destruct cs; [|discriminate Ho]. destruct ci; [|discriminate Ho].
    destruct (errno_ret_in mmap_errnos r) eqn:Er.
    + destruct zs; [|discriminate Ho]. injection Ho as <- <-. left. exists r. split; [exact Er| reflexivity].
    + destruct (Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) r)
        eqn:Hp; [|discriminate Ho].
      destruct (mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len)) eqn:Hb; [|discriminate Ho].
      destruct (listNN_eqb zs [(r, Z_to_bv 64 (page_round_up_Z len))]) eqn:Hl; [|discriminate Ho].
      apply listNN_eqb_eq in Hl. subst zs. injection Ho as <- <-.
      right. exists r. split; [exact (place_pin mo _ _ r Hpos Hal Hp)|]. split; [exact Hp|]. split; reflexivity.
  - exfalso.
    assert (Hc : check_syscall (sys_input segs ms (Z_to_bv 64 222)) (mkEffectU (Z_to_bv 64 0) [] [] [] [] []) mo
                 = CheckUnmodeled) by (apply check_syscall_err_iff; exact Ho).
    rewrite mmap34_check in Hc. cbv beta iota in Hc.
    destruct (errno_ret_in mmap_errnos (Z_to_bv 64 0)); [discriminate Hc|].
    destruct (Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) (Z_to_bv 64 0)
              && mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len)
              && listNN_eqb [] [(Z_to_bv 64 0, Z_to_bv 64 (page_round_up_Z len))])%bool; discriminate Hc.
Qed.

(*         (7706): the witness grant is the Linux placement (was: grant_ok_na_pin) *)
Lemma mmap34_spurious : forall a r,
  Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) a = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true ->
  errno_ret_in mmap_errnos r = true ->
  spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo (mkEffectU r [] [] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hnd.
  intros a r Hp Hb Er. pose proof (page_round_up_Z_bounds len ltac:(lia)) as Hb0.
  destruct (page_round_up_pos_al len ltac:(lia)) as [Hpos Hal].
  eapply (spurious_of_witness _ _ _ _ _ _ (family_off_fo segs ms (Z_to_bv 64 222) 222 Z_to_bv_222_no in_alloc_mmap)).
  - cbn [eff_ret]. rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) r Z_to_bv_222_no). exact Er.
  - exact (mmap34_grant_spec a Hp Hb).
  - cbn [eff_ret]. rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) a Z_to_bv_222_no).
    exact (pin_errno_false mo a (page_round_up_Z len) ltac:(lia) (place_pin mo _ _ a Hpos Hal Hp)).
Qed.

Lemma mmap34_grant_ns : forall a,
  grant_ok_na_pin mo a (page_round_up_Z len) = true ->
  ~ spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
      (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] []).
Proof using Hlen H1 H2 H3 H5.
  intros a Hg. pose proof (page_round_up_Z_bounds len ltac:(lia)) as Hb0.
  apply spurious_refusal_not_refusal. cbn [eff_ret].
  rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) a Z_to_bv_222_no).
  exact (pin_errno_false mo a (page_round_up_Z len) ltac:(lia) Hg).
Qed.

(** The same, in [Lib.NodesA_mm]'s terms. *)
(*         (7706): rw34_grant and rw34_spurious gain the Linux-placement premise of the granted address;
   rw34_cases gives it (added conjunct) *)
Lemma rw34_grant : forall a,
  Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) a = true ->
  g34 mo (page_round_up_Z len) a ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo
    (Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
        (mdl34 mo a (Z_to_bv 64 (page_round_up_Z len))) []).
Proof using Hlen H1 H2 H3 H5 Hnd.
  intros a Hp Ha. destruct (g34_pin _ _ _ Ha) as [_ Hb]. rewrite <- backing34. exact (mmap34_grant_spec a Hp Hb).
Qed.

Lemma rw34_cases : forall o,
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo o ->
  (exists r, errno_ret_in mmap_errnos r = true /\ o = Ok (mkEffectU r [] [] [] [] []) mo [])
  \/ (exists a, g34 mo (page_round_up_Z len) a
              /\ Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) a = true
              /\ o = Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
                        (mdl34 mo a (Z_to_bv 64 (page_round_up_Z len))) []).
Proof using Hlen H1 H2 H3 H5 Hnd.
  intros o Ho. destruct (mmap34_spec_cases o Ho) as [Hr | (a & Hg & Hp & Hb & ->)]; [left; exact Hr|].
  right. exists a. split; [exact (pin_g34 _ _ _ Hg Hb)|]. split; [exact Hp|]. rewrite backing34. reflexivity.
Qed.

Lemma rw34_spurious : forall a r,
  Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo)) (ms_gpr ms 0) (page_round_up_Z len) a = true ->
  g34 mo (page_round_up_Z len) a -> errno_ret_in mmap_errnos r = true ->
  spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo (mkEffectU r [] [] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hnd.
  intros a r Hp Ha Er. destruct (g34_pin _ _ _ Ha) as [_ Hb]. exact (mmap34_spurious a r Hp Hb Er).
Qed.

Lemma rw34_grant_ns : forall a,
  g34 mo (page_round_up_Z len) a ->
  ~ spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
      (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] []).
Proof using Hlen H1 H2 H3 H5.
  intros a Ha. exact (mmap34_grant_ns a (proj1 (g34_pin _ _ _ Ha))).
Qed.

End Anon34.

(* ------------------------------------------------------------------------------------------------
   A MAP_FIXED read-write commit over live memory (prot 3, flags of core 50)
   ------------------------------------------------------------------------------------------------ *)

Section FixedRW.
Variables (ms : machine_state) (mo : Model) (flags addr : word) (len : Z).
Hypothesis Hcore : mmap_flags_core flags = 50.
Hypothesis H0 : ms_gpr ms 0 = addr.
Hypothesis Hal : bv_unsigned addr mod page_size = 0.
Hypothesis Hpos : 0 < bv_unsigned addr.
Hypothesis H1 : ms_gpr ms 1 = Z_to_bv 64 len.
Hypothesis Hlen : 0 < len.
Hypothesis H2 : ms_gpr ms 2 = Z_to_bv 64 3.
Hypothesis H3 : ms_gpr ms 3 = flags.
Hypothesis H5 : ms_gpr ms 5 = Z_to_bv 64 0.
Hypothesis Htop : bv_unsigned addr + page_round_up_Z len <= alloc_top (m_vmmaps mo).
Hypothesis Hrf : region_free (vm_reserved (m_vmmaps mo)) addr (Z_to_bv 64 (page_round_up_Z len)) = true.
Hypothesis Hmc : map_contains (vm_maps (m_vmmaps mo)) addr (Z_to_bv 64 (page_round_up_Z len)) = true.

Lemma fixedrw_check : forall eff,
  check_syscall (sys_input segs ms (Z_to_bv 64 222)) eff mo
  = match eff with
    | mkEffectU r [] zs us [] [] =>
        if errno_ret_in mmap_errnos r
        then match zs with
             | _ :: _ => CheckReject
             | [] => match us with
                     | [] => CheckOk mo []
                     | _ => if listNN_eqb us [(addr, Z_to_bv 64 (page_round_up_Z len))]
                            then CheckOk (with_mmap_destroyed addr (Z_to_bv 64 (page_round_up_Z len))
                                            (mmap_fixed_destroyed_next (m_vmmaps mo) addr
                                               (Z_to_bv 64 (page_round_up_Z len))) mo) []
                            else CheckReject
                     end
             end
        else match us with
             | _ :: _ => CheckReject
             | [] => if bv_eqb r addr && listNN_eqb zs [(addr, Z_to_bv 64 (page_round_up_Z len))]
                        && mmap_fixed_rw_budget_ok flags mo addr (Z_to_bv 64 (page_round_up_Z len))
                     then CheckOk (with_mmap_replacement flags addr (Z_to_bv 64 (page_round_up_Z len))
                                     (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) addr
                                                     (Z_to_bv 64 (page_round_up_Z len))) mo)) []
                     else CheckReject
             end
    | _ => CheckReject
    end.
Proof using Hcore H0 Hal Hpos H1 Hlen H2 H3 H5 Htop Hrf Hmc.
  intros eff.
  pose proof (alloc_top_lt (m_vmmaps mo)) as Hcv. unfold two_pow_64 in Hcv.
  assert (Hlen' : len < 2 ^ 64).
  { pose proof (page_round_up_Z_bounds len ltac:(lia)). pose proof (u64_range addr). lia. }
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  rewrite (mmap_check segs ms (Z_to_bv 64 222) mo eff Z_to_bv_222_no). unfold check_mmap.
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0. apply bv_eqb_neq. intros Hz. rewrite Hz in Hu1.
    change (bv_unsigned (Z_to_bv 64 0)) with 0 in Hu1. lia. }
  rewrite E1, H2, H3, H5, H0, Hu1.
  destruct (gates_core50 flags (Z_to_bv 64 3) Hcore) as (G1 & G2 & G3 & G4 & G5).
  rewrite G1, G2, mmap_off_aligned_b_0, (mmap_anon_b_of_core flags _ Hcore eq_refl). cbn [negb].
  pose proof (u64_range addr) as Har.
  rewrite G4, G5. cbv beta iota zeta.
  rewrite (proj2 (Z.leb_gt _ _)) by (unfold two_pow_64; lia).
  rewrite (proj2 (Z.leb_le _ _) Htop). cbn [negb].
  rewrite (proj2 (Z.eqb_eq _ _) Hal). cbn [negb].
  rewrite (proj2 (Z.ltb_lt _ _) Hpos). cbn [negb]. rewrite Hrf, Hmc. cbn [andb Z.eqb].
  reflexivity.
Qed.

Lemma fixedrw_grant_spec :
  mmap_fixed_rw_budget_ok flags mo addr (Z_to_bv 64 (page_round_up_Z len)) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo
    (Ok (mkEffectU addr [] [(addr, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
        (with_mmap_replacement flags addr (Z_to_bv 64 (page_round_up_Z len))
           (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) addr (Z_to_bv 64 (page_round_up_Z len))) mo)) []).
Proof using Hcore H0 Hal Hpos H1 Hlen H2 H3 H5 Htop Hrf Hmc.
  intros Hbud. apply check_syscall_ok_iff. rewrite fixedrw_check. cbv beta iota.
  rewrite (fixed_errno_false mo addr len Hlen Htop), bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl), Hbud.
  reflexivity.
Qed.

Lemma fixedrw_spec_cases : forall o,
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo o ->
  (exists e m', o = Ok e m' [] /\ m_halted m' = m_halted mo /\ errno_ret_in mmap_errnos (eff_ret e) = true)
  \/ o = Ok (mkEffectU addr [] [(addr, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
            (with_mmap_replacement flags addr (Z_to_bv 64 (page_round_up_Z len))
               (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) addr (Z_to_bv 64 (page_round_up_Z len))) mo)) [].
Proof using Hcore H0 Hal Hpos H1 Hlen H2 H3 H5 Htop Hrf Hmc.
  intros [eff m' evs|] Ho.
  - apply check_syscall_ok_iff in Ho. rewrite fixedrw_check in Ho.
    destruct eff as [r ws zs us cs ci].
    destruct ws; [|discriminate Ho]. destruct cs; [|discriminate Ho]. destruct ci; [|discriminate Ho].
    destruct (errno_ret_in mmap_errnos r) eqn:Er.
    + destruct zs; [|discriminate Ho]. left.
      destruct us as [|u us].
      * injection Ho as <- <-. exists (mkEffectU r [] [] [] [] []), mo.
        split; [reflexivity|]. split; [reflexivity| exact Er].
      * destruct (listNN_eqb (u :: us) [(addr, Z_to_bv 64 (page_round_up_Z len))]); [|discriminate Ho].
        injection Ho as <- <-. eexists _, _. split; [reflexivity|]. split; [reflexivity| exact Er].
    + destruct us; [|discriminate Ho].
      destruct (bv_eqb r addr) eqn:Eb; [|discriminate Ho].
      destruct (listNN_eqb zs [(addr, Z_to_bv 64 (page_round_up_Z len))]) eqn:Hl; [|discriminate Ho].
      destruct (mmap_fixed_rw_budget_ok flags mo addr (Z_to_bv 64 (page_round_up_Z len))); [|discriminate Ho].
      apply bv_eqb_eq in Eb. apply listNN_eqb_eq in Hl. subst r zs. injection Ho as <- <-.
      right. reflexivity.
  - exfalso.
    assert (Hc : check_syscall (sys_input segs ms (Z_to_bv 64 222)) (mkEffectU addr [] [] [] [] []) mo
                 = CheckUnmodeled) by (apply check_syscall_err_iff; exact Ho).
    rewrite fixedrw_check in Hc. cbv beta iota in Hc.
    destruct (errno_ret_in mmap_errnos addr); [discriminate Hc|].
    destruct (bv_eqb addr addr && listNN_eqb [] [(addr, Z_to_bv 64 (page_round_up_Z len))]
              && mmap_fixed_rw_budget_ok flags mo addr (Z_to_bv 64 (page_round_up_Z len)))%bool; discriminate Hc.
Qed.

Lemma fixedrw_spurious : forall e,
  mmap_fixed_rw_budget_ok flags mo addr (Z_to_bv 64 (page_round_up_Z len)) = true ->
  errno_ret_in mmap_errnos (eff_ret e) = true ->
  spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo e.
Proof using Hcore H0 Hal Hpos H1 Hlen H2 H3 H5 Htop Hrf Hmc.
  intros e Hbud Er.
  eapply (spurious_of_witness _ _ _ _ _ _ (family_off_fo segs ms (Z_to_bv 64 222) 222 Z_to_bv_222_no in_alloc_mmap)).
  - rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) _ Z_to_bv_222_no). exact Er.
  - exact (fixedrw_grant_spec Hbud).
  - cbn [eff_ret]. rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) addr Z_to_bv_222_no).
    exact (fixed_errno_false mo addr len Hlen Htop).
Qed.

Lemma fixedrw_grant_ns :
  ~ spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
      (mkEffectU addr [] [(addr, Z_to_bv 64 (page_round_up_Z len))] [] [] []).
Proof using Hcore H0 Hal Hpos H1 Hlen H2 H3 H5 Htop Hrf Hmc.
  apply spurious_refusal_not_refusal. cbn [eff_ret].
  rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) addr Z_to_bv_222_no).
  exact (fixed_errno_false mo addr len Hlen Htop).
Qed.

End FixedRW.

(* ------------------------------------------------------------------------------------------------
   munmap of a whole live mapping: one outcome
   ------------------------------------------------------------------------------------------------ *)

(*         (7706 #2049): munmap also answers its environment errno (ENOMEM, model unchanged); the
   characterisation gains that arm, and at the filtered step it is a spurious refusal (munmap_spurious_fo). *)
Lemma munmap_char_fo : forall ms mo (a : word) (len : Z) o,
  ms_gpr ms 0 = a -> ms_gpr ms 1 = Z_to_bv 64 len -> 0 < len < 2 ^ 64 ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned a + page_round_up_Z len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) a (Z_to_bv 64 (page_round_up_Z len)) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 215)) mo o <->
  o = Ok (mkEffectU (Z_to_bv 64 0) [] [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [])
         (munmap_model a (Z_to_bv 64 (page_round_up_Z len)) mo) []
  \/ (exists r, errno_ret_in munmap_errnos r = true /\ o = Ok (mkEffectU r [] [] [] [] []) mo []).
Proof.
  intros ms mo a len o H0 H1 Hlen Hal Htask Hhas.
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  assert (Hpr : page_round_up (ms_gpr ms 1) = Z_to_bv 64 (page_round_up_Z len)).
  { unfold page_round_up. rewrite Hu1. reflexivity. }
  assert (Hargs : munmap_args_ok ms mo).
  { unfold munmap_args_ok. rewrite H0, Hu1, Hpr. repeat split; try assumption.
    intro Hz. apply (f_equal bv_unsigned) in Hz. rewrite Hu1 in Hz.
    change (bv_unsigned (Z_to_bv 64 0)) with 0 in Hz. lia. }
  assert (H215 : bv_unsigned (Z_to_bv 64 215) = 215) by reflexivity.
  pose proof (fun eff => eq_trans (munmap_check segs ms (Z_to_bv 64 215) mo eff H215)
                                  (munmap_check_modeled ms mo eff Hargs)) as Hchk.
  rewrite H0, Hpr in Hchk.
  destruct o as [eff m' evs|]; split.
  - intros Ho. apply check_syscall_ok_iff in Ho. rewrite Hchk in Ho. destruct eff as [r ws zs us cs ci].
    destruct ws; [|discriminate Ho]. destruct zs; [|discriminate Ho].
    destruct cs; [|discriminate Ho]. destruct ci; [|discriminate Ho].
    destruct (errno_ret_in munmap_errnos r) eqn:Er.
    + destruct us; [|discriminate Ho]. injection Ho as <- <-. right. exists r. split; [exact Er | reflexivity].
    + destruct (w_is0 r) eqn:E0; [|discriminate Ho].
      destruct (listNN_eqb us [(a, Z_to_bv 64 (page_round_up_Z len))]) eqn:Hl; [|discriminate Ho].
      apply listNN_eqb_eq in Hl. subst us. cbn [andb] in Ho. injection Ho as <- <-.
      unfold w_is0 in E0. apply bv_eqb_eq in E0. subst r. left. reflexivity.
  - intros [Ho | (r & Er & Ho)].
    + injection Ho as -> -> ->. apply check_syscall_ok_iff. rewrite Hchk.
      assert (E0 : errno_ret_in munmap_errnos (Z_to_bv 64 0) = false) by reflexivity. rewrite E0. unfold w_is0.
      rewrite bv_eqb_refl, (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
    + injection Ho as -> -> ->. apply check_syscall_ok_iff. rewrite Hchk, Er. reflexivity.
  - intros Ho. exfalso.
    assert (Hc : check_syscall (sys_input segs ms (Z_to_bv 64 215)) (mkEffectU (Z_to_bv 64 1) [] [] [] [] []) mo
                 = CheckUnmodeled) by (apply check_syscall_err_iff; exact Ho).
    rewrite Hchk in Hc. revert Hc. cbv beta iota.
    destruct (errno_ret_in munmap_errnos (Z_to_bv 64 1)); [discriminate|].
    destruct (w_is0 (Z_to_bv 64 1) && _)%bool; discriminate.
  - intros [Ho | (r & _ & Ho)]; discriminate Ho.
Qed.

(*         (7706 #2049): at the filtered step the munmap errno answer is a spurious refusal (the success answer is
   the witness) *)
Lemma munmap_spurious_fo : forall ms mo (a : word) (len : Z) r,
  ms_gpr ms 0 = a -> ms_gpr ms 1 = Z_to_bv 64 len -> 0 < len < 2 ^ 64 ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned a + page_round_up_Z len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) a (Z_to_bv 64 (page_round_up_Z len)) = true ->
  errno_ret_in munmap_errnos r = true ->
  spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 215)) mo (mkEffectU r [] [] [] [] []).
Proof.
  intros ms mo a len r H0 H1 Hlen Hal Htask Hhas Er.
  assert (H215 : bv_unsigned (Z_to_bv 64 215) = 215) by reflexivity.
  assert (Hin : In 215%Z alloc_sysnos) by (unfold alloc_sysnos; simpl; repeat first [left; reflexivity | right]).
  destruct (proj1 (errno_ret_in_true _ _) Er) as (e & He & ->).
  eapply (spurious_of_witness _ _ _ _ _ _ (family_off_fo segs ms (Z_to_bv 64 215) 215 H215 Hin)).
  - cbn [eff_ret]. unfold refusal_b. rewrite in_sysno_sys_input_fo, H215. destruct He as [<-|[]]. reflexivity.
  - apply (proj2 (munmap_char_fo ms mo a len _ H0 H1 Hlen Hal Htask Hhas)). left. reflexivity.
  - cbn [eff_ret]. unfold refusal_b. rewrite in_sysno_sys_input_fo, H215. reflexivity.
Qed.

End NodesAmmFO.
