(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the mmap, mprotect and munmap lemmas follow Linux's placement search (the grant gate takes the hint and is unpacked through Placement), take the declined-hint and vDSO-pair premises the new checks ask, show each call's check does not read memory (sys_rob), and keep the plan invariant's new facts (vDSO pair in the reserved list, mappings clear of it, allocation ceiling, channel reader); taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/AS/AsanNodesMmLib.v, 264 lines within its lines 11-4188. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanNodesMmLib.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 412 of its 496 lines of code are new or changed and 3768 lines of the source are left out. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  PropExec MmapSim AllocSim ShapeAlg AgentLib RefNodes AsanCeil NodesFO.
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

(** A placement of Linux's is not an errno answer. In the linux-process-semantics model, the pin ([AS.RefNodes.grant_ok_na_pin]) takes the
    caller's hint and is Linux's ONE placement ([linux_place_is]); what it gives back about the address needs the
    request's length facts ([AS.RefNodes.grant_na_pin_not_errno]). *)
Lemma pin_errno_false : forall (hint : word) mo (a : word) nZ,
  0 < nZ -> nZ mod page_size = 0 -> grant_ok_na_pin hint mo a nZ = true -> errno_ret_in mmap_errnos a = false.
Proof.
  intros hint mo a nZ HnZ Hal Hg. exact (grant_na_pin_not_errno hint mo a nZ HnZ Hal Hg).
Qed.

(* two bridges to the existence premise of
   Lib.NodesA_mm.ast_mmap_anon_rw (`exists a, grant_ok_na_pin hint mo a nZ = true`), in the two forms of the passed
   row 3: a gap in Linux's bottom-up window (its grant_window (projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanNodeSem.v)), and a free range below alloc_top
   with the top-down window reaching above task_unmapped_base (its anon_grant_place (projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/NodesMm04.v), OPTION 4; the
   free range is spelled as FO.P04.MmapComplete.vm_gap_available_iff's right side). pin_of_place is their common
   last step (Checks.Placement.linux_place_is_iff). *)
Lemma pin_of_place : forall (hint : word) mo nZ p,
  0 < nZ -> nZ mod page_size = 0 ->
  linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ p ->
  grant_ok_na_pin hint mo (Z_to_bv 64 p) nZ = true.
Proof.
  intros hint mo nZ p HnZ Hal Hp.
  destruct (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_admissible
              (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ p HnZ Hal Hp) as (B1 & B2 & B3 & B4).
  pose proof (alloc_top_room (m_vmmaps mo)) as Hroom. unfold two_pow_64, stack_max_size in Hroom.
  assert (Up : bv_unsigned (Z_to_bv 64 p) = p) by (apply u64_lit; lia).
  unfold grant_ok_na_pin.
  apply (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is_iff
           (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ (Z_to_bv 64 p) HnZ Hal).
  rewrite Up. exact Hp.
Qed.

Lemma pin_exists_of_window : forall (hint : word) mo nZ,
  0 < nZ -> nZ mod page_size = 0 ->
  (exists g, gap_fits (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) task_unmapped_base
               (alloc_top (m_vmmaps mo)) nZ g) ->
  exists a, grant_ok_na_pin hint mo a nZ = true.
Proof.
  intros hint mo nZ HnZ Hal [g Hg].
  destruct (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_exists
              (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ HnZ Hal (ex_intro _ g (or_intror Hg))) as [p Hp].
  exists (Z_to_bv 64 p). exact (pin_of_place hint mo nZ p HnZ Hal Hp).
Qed.

Lemma pin_exists_of_gap_top : forall (hint : word) mo nZ,
  0 < nZ -> nZ mod page_size = 0 ->
  (exists a : word, bv_unsigned a mod page_size = 0 /\ 0 < bv_unsigned a
     /\ bv_unsigned a + nZ <= alloc_top (m_vmmaps mo)
     /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a (Z_to_bv 64 nZ) = true) ->
  task_unmapped_base + nZ <= mmap_top (m_vmmaps mo) ->
  exists a, grant_ok_na_pin hint mo a nZ = true.
Proof.
  intros hint mo nZ HnZ Hal (a & A1 & A2 & A3 & A4) Htop.
  assert (Hlow : page_size <= bv_unsigned a).
  { pose proof (Z.div_mod (bv_unsigned a) page_size ltac:(unfold page_size; lia)) as E. rewrite A1 in E.
    unfold page_size in *. lia. }
  assert (Hfree : region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo))
                    (Z_to_bv 64 (bv_unsigned a)) (Z_to_bv 64 nZ) = true)
    by (rewrite u64_roundtrip; exact A4).
  assert (Hex : exists g, gap_fits (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) page_size
                            (mmap_top (m_vmmaps mo)) nZ g
                          \/ gap_fits (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) task_unmapped_base
                               (alloc_top (m_vmmaps mo)) nZ g).
  { exists (bv_unsigned a). destruct (Z_lt_le_dec (bv_unsigned a) task_unmapped_base) as [Hlt|Hge].
    - left. unfold gap_fits. split; [exact A1|]. split; [exact Hlow|]. split; [lia| exact Hfree].
    - right. unfold gap_fits. split; [exact A1|]. split; [exact Hge|]. split; [exact A3| exact Hfree]. }
  destruct (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_exists
              (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ HnZ Hal Hex) as [p Hp].
  exists (Z_to_bv 64 p). exact (pin_of_place hint mo nZ p HnZ Hal Hp).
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
   An anonymous private read-write mapping (prot 3, flags 34), placed by the kernel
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

(* In the linux-process-semantics model, the pin is Linux's one placement, no longer the four-part guard, so [g34 -> pin] (the old
   g34_pin) does not hold any more and is gone; the converse stands, with the request's length facts. *)
Lemma pin_g34 : forall (hint : word) mo nZ a,
  0 < nZ -> nZ mod page_size = 0 ->
  grant_ok_na_pin hint mo a nZ = true -> mmap_noreserve_backed_ok (Z_to_bv 64 34) mo nZ = true -> g34 mo nZ a.
Proof.
  intros hint mo nZ a HnZ Hal Hg Hb.
  destruct (grant_ok_na_pin_unpack hint mo a nZ HnZ Hal Hg) as (A1 & A2 & A3 & A4).
  exact (conj A1 (conj A2 (conj A3 (conj A4 Hb)))).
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
(* In the linux-process-semantics model, the kernel does not decline the caller's hint (a declined hint makes the call unmodeled:
   [Mmap.place_declined_b] stands ahead of the outcomes in [check_mmap]). *)
Hypothesis Hdecl : place_declined_b (m_kernel mo) (m_vmmaps mo) (ms_gpr ms 0) (page_round_up_Z len) = false.

Let nZ := page_round_up_Z len.
Let n := Z_to_bv 64 (page_round_up_Z len).

Lemma pru34_pos : 0 < page_round_up_Z len.
Proof using Hlen.
  pose proof (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.page_round_up_Z_ge len). lia.
Qed.

Lemma pru34_al : page_round_up_Z len mod page_size = 0.
Proof using.
  exact (LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.page_round_up_Z_aligned len).
Qed.

Lemma mmap34_check : forall eff,
  check_syscall (sys_input segs ms (Z_to_bv 64 222)) eff mo
  = match eff with
    | mkEffectU r [] zs [] [] [] =>
        if errno_ret_in mmap_errnos r
        then match zs with [] => CheckOk mo [] | _ => CheckReject end
        else if grant_ok_na_pin (ms_gpr ms 0) mo r (page_round_up_Z len)
                && mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len)
                && listNN_eqb zs [(r, Z_to_bv 64 (page_round_up_Z len))]
        then CheckOk (with_mmap_backing (Z_to_bv 64 34) r (Z_to_bv 64 (page_round_up_Z len))
                        (mmap_model r (Z_to_bv 64 (page_round_up_Z len)) mo)) []
        else CheckReject
    | _ => CheckReject
    end.
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros eff.
  assert (Hcore : mmap_flags_core (Z_to_bv 64 34) = 34) by (vm_compute; reflexivity).
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  destruct (gates_core34 (Z_to_bv 64 34) Hcore) as (Gm & _ & _).
  rewrite (mmap_check segs ms (Z_to_bv 64 222) mo eff Z_to_bv_222_no). unfold check_mmap.
  assert (E1 : w_is0 (ms_gpr ms 1) = false).
  { unfold w_is0. apply bv_eqb_neq. intros E. rewrite E in Hu1.
    change (bv_unsigned (Z_to_bv 64 0)) with 0 in Hu1. lia. }
  rewrite E1, H2, H3, H5, mmap_off_aligned_b_0, (mmap_anon_b_of_core (Z_to_bv 64 34) _ Hcore eq_refl), Gm.
  cbn [negb]. cbv beta iota zeta. rewrite Hu1. rewrite Hdecl.
  destruct eff as [r ws zs us cs ci]. destruct ws; [|reflexivity].
  destruct us; [|reflexivity]. destruct cs; [|reflexivity]. destruct ci; [|reflexivity].
  destruct (errno_ret_in mmap_errnos r); [reflexivity|].
  unfold grant_ok_na_pin, mmap_model. reflexivity.
Qed.

Lemma mmap34_grant_spec : forall a,
  grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo
    (Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
        (with_mmap_backing (Z_to_bv 64 34) a (Z_to_bv 64 (page_round_up_Z len))
           (mmap_model a (Z_to_bv 64 (page_round_up_Z len)) mo)) []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a Hg Hb.
  apply check_syscall_ok_iff. rewrite mmap34_check. cbv beta iota.
  rewrite (pin_errno_false (ms_gpr ms 0) mo a (page_round_up_Z len) pru34_pos pru34_al Hg), Hg, Hb. cbn [andb].
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Lemma mmap34_spec_cases : forall o,
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo o ->
  (exists r, errno_ret_in mmap_errnos r = true /\ o = Ok (mkEffectU r [] [] [] [] []) mo [])
  \/ (exists a, grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true
              /\ mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true
              /\ o = Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
                        (with_mmap_backing (Z_to_bv 64 34) a (Z_to_bv 64 (page_round_up_Z len))
                           (mmap_model a (Z_to_bv 64 (page_round_up_Z len)) mo)) []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros [eff m' evs|] Ho.
  - apply check_syscall_ok_iff in Ho. rewrite mmap34_check in Ho.
    destruct eff as [r ws zs us cs ci].
    destruct ws; [|discriminate Ho]. destruct us; [|discriminate Ho].
    destruct cs; [|discriminate Ho]. destruct ci; [|discriminate Ho].
    destruct (errno_ret_in mmap_errnos r) eqn:Er.
    + destruct zs; [|discriminate Ho]. injection Ho as <- <-. left. exists r. split; [exact Er| reflexivity].
    + destruct (grant_ok_na_pin (ms_gpr ms 0) mo r (page_round_up_Z len)) eqn:Hg; [|discriminate Ho].
      destruct (mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len)) eqn:Hb; [|discriminate Ho].
      destruct (listNN_eqb zs [(r, Z_to_bv 64 (page_round_up_Z len))]) eqn:Hl; [|discriminate Ho].
      apply listNN_eqb_eq in Hl. subst zs. injection Ho as <- <-.
      right. exists r. split; [exact Hg|]. split; reflexivity.
  - exfalso.
    assert (Hc : check_syscall (sys_input segs ms (Z_to_bv 64 222)) (mkEffectU (Z_to_bv 64 0) [] [] [] [] []) mo
                 = CheckUnmodeled) by (apply check_syscall_err_iff; exact Ho).
    rewrite mmap34_check in Hc. cbv beta iota in Hc.
    destruct (errno_ret_in mmap_errnos (Z_to_bv 64 0)); [discriminate Hc|].
    destruct (grant_ok_na_pin (ms_gpr ms 0) mo (Z_to_bv 64 0) (page_round_up_Z len)
              && mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len)
              && listNN_eqb [] [(Z_to_bv 64 0, Z_to_bv 64 (page_round_up_Z len))])%bool; discriminate Hc.
Qed.

Lemma mmap34_spurious : forall a r,
  grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true ->
  errno_ret_in mmap_errnos r = true ->
  spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo (mkEffectU r [] [] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a r Hg Hb Er.
  eapply (spurious_of_witness _ _ _ _ _ _ (family_off_fo segs ms (Z_to_bv 64 222) 222 Z_to_bv_222_no in_alloc_mmap)).
  - cbn [eff_ret]. rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) r Z_to_bv_222_no). exact Er.
  - exact (mmap34_grant_spec a Hg Hb).
  - cbn [eff_ret]. rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) a Z_to_bv_222_no).
    exact (pin_errno_false (ms_gpr ms 0) mo a (page_round_up_Z len) pru34_pos pru34_al Hg).
Qed.

Lemma mmap34_grant_ns : forall a,
  grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true ->
  ~ spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
      (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a Hg.
  apply spurious_refusal_not_refusal. cbn [eff_ret].
  rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) a Z_to_bv_222_no).
  exact (pin_errno_false (ms_gpr ms 0) mo a (page_round_up_Z len) pru34_pos pru34_al Hg).
Qed.

(** The same, in [Lib.NodesA_mm]'s terms. In the linux-process-semantics model, the granted addresses are the pin's (Linux's one
    placement for the caller's hint), each of which is a [g34] address ([rw34_cases] gives both). *)
Lemma rw34_grant : forall a,
  grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo
    (Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
        (mdl34 mo a (Z_to_bv 64 (page_round_up_Z len))) []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a Hg Hb. rewrite <- backing34. exact (mmap34_grant_spec a Hg Hb).
Qed.

Lemma rw34_cases : forall o,
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo o ->
  (exists r, errno_ret_in mmap_errnos r = true /\ o = Ok (mkEffectU r [] [] [] [] []) mo [])
  \/ (exists a, grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true
              /\ g34 mo (page_round_up_Z len) a
              /\ o = Ok (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
                        (mdl34 mo a (Z_to_bv 64 (page_round_up_Z len))) []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros o Ho. destruct (mmap34_spec_cases o Ho) as [Hr | (a & Hg & Hb & ->)]; [left; exact Hr|].
  right. exists a. split; [exact Hg|].
  split; [exact (pin_g34 (ms_gpr ms 0) mo (page_round_up_Z len) a pru34_pos pru34_al Hg Hb)|].
  rewrite backing34. reflexivity.
Qed.

Lemma rw34_spurious : forall a r,
  grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mo (page_round_up_Z len) = true ->
  errno_ret_in mmap_errnos r = true ->
  spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo (mkEffectU r [] [] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a r Hg Hb Er. exact (mmap34_spurious a r Hg Hb Er).
Qed.

Lemma rw34_grant_ns : forall a,
  grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true ->
  ~ spurious_refusal_cfg rz_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
      (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a Hg. exact (mmap34_grant_ns a Hg).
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

(* at munmap of a whole live mapping has TWO answers: the unmap, and an
   injected errno of [munmap_errnos] that leaves the model as it was. The errno answer is a spurious refusal at the
   filtered step (its witness is the unmap); the unmap is no refusal. [munmap_char_fo] keeps its name and its six
   premises; its right-hand side gains the errno case. (The lemmas of AS.MmapSim used here are the ported ones:
   munmap_ok, munmap_ok_inv, munmap_no_unmodeled, munmap_errno_spurious, munmap_eff_not_refusal.) *)
Lemma munmap_args_fo : forall ms mo (a : word) (len : Z),
  ms_gpr ms 0 = a -> ms_gpr ms 1 = Z_to_bv 64 len -> 0 < len < 2 ^ 64 ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned a + page_round_up_Z len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) a (Z_to_bv 64 (page_round_up_Z len)) = true ->
  munmap_args_ok ms mo /\ page_round_up (ms_gpr ms 1) = Z_to_bv 64 (page_round_up_Z len).
Proof.
  intros ms mo a len H0 H1 Hlen Hal Htask Hhas.
  assert (Hu1 : bv_unsigned (ms_gpr ms 1) = len) by (rewrite H1; apply u64_lit; lia).
  assert (Hpr : page_round_up (ms_gpr ms 1) = Z_to_bv 64 (page_round_up_Z len)).
  { unfold page_round_up. rewrite Hu1. reflexivity. }
  split; [|exact Hpr].
  unfold munmap_args_ok. rewrite H0, Hu1, Hpr. repeat split; try assumption.
  intro Hz. apply (f_equal bv_unsigned) in Hz. rewrite Hu1 in Hz.
  change (bv_unsigned (Z_to_bv 64 0)) with 0 in Hz. lia.
Qed.

Lemma munmap_char_fo : forall ms mo (a : word) (len : Z) o,
  ms_gpr ms 0 = a -> ms_gpr ms 1 = Z_to_bv 64 len -> 0 < len < 2 ^ 64 ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned a + page_round_up_Z len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) a (Z_to_bv 64 (page_round_up_Z len)) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 215)) mo o ->
  o = Ok (mkEffectU (Z_to_bv 64 0) [] [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [])
         (munmap_model a (Z_to_bv 64 (page_round_up_Z len)) mo) []
  \/ exists e, In e munmap_errnos /\ o = Ok (mkEffect (errno_ret e) [] []) mo [].
Proof.
  intros ms mo a len o H0 H1 Hlen Hal Htask Hhas Ho.
  destruct (munmap_args_fo ms mo a len H0 H1 Hlen Hal Htask Hhas) as [Hargs Hpr].
  assert (H215 : bv_unsigned (Z_to_bv 64 215) = 215) by reflexivity.
  destruct o as [eff m' evs|].
  - destruct (munmap_ok_inv segs ms (Z_to_bv 64 215) mo eff m' evs H215 Hargs Ho)
      as (-> & [(e & HIn & -> & ->) | (-> & ->)]).
    + right. exists e. split; [exact HIn| reflexivity].
    + left. unfold munmap_eff. rewrite H0, Hpr. reflexivity.
  - exfalso. exact (munmap_no_unmodeled segs ms (Z_to_bv 64 215) mo H215 Hargs Ho).
Qed.

(** The unmap is an answer of the spec .. *)
Lemma munmap_grant_fo : forall ms mo (a : word) (len : Z),
  ms_gpr ms 0 = a -> ms_gpr ms 1 = Z_to_bv 64 len -> 0 < len < 2 ^ 64 ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned a + page_round_up_Z len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) a (Z_to_bv 64 (page_round_up_Z len)) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 215)) mo
    (Ok (mkEffectU (Z_to_bv 64 0) [] [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [])
        (munmap_model a (Z_to_bv 64 (page_round_up_Z len)) mo) []).
Proof.
  intros ms mo a len H0 H1 Hlen Hal Htask Hhas.
  destruct (munmap_args_fo ms mo a len H0 H1 Hlen Hal Htask Hhas) as [Hargs Hpr].
  pose proof (munmap_ok segs ms (Z_to_bv 64 215) mo eq_refl Hargs) as Hok.
  unfold munmap_eff in Hok. rewrite H0, Hpr in Hok. exact Hok.
Qed.

(** .. the errno answer beside it is a spurious refusal at the filtered step (the unmap is its witness) .. *)
Lemma munmap_errno_spurious_fo : forall ms mo (a : word) (len : Z) e,
  ms_gpr ms 0 = a -> ms_gpr ms 1 = Z_to_bv 64 len -> 0 < len < 2 ^ 64 ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned a + page_round_up_Z len <= TASK_SIZE ->
  map_has (vm_maps (m_vmmaps mo)) a (Z_to_bv 64 (page_round_up_Z len)) = true ->
  In e munmap_errnos ->
  spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 215)) mo (mkEffect (errno_ret e) [] []).
Proof.
  intros ms mo a len e H0 H1 Hlen Hal Htask Hhas HIn.
  destruct (munmap_args_fo ms mo a len H0 H1 Hlen Hal Htask Hhas) as [Hargs _].
  exact (munmap_errno_spurious segs ms mo (Z_to_bv 64 215) e eq_refl Hargs HIn).
Qed.

(** .. and the unmap itself is no refusal. *)
Lemma munmap_grant_ns_fo : forall ms mo (a n : word),
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 215)) mo
      (mkEffectU (Z_to_bv 64 0) [] [] [(a, n)] [] []).
Proof.
  intros ms mo a n. apply spurious_refusal_not_refusal.
  exact (munmap_eff_not_refusal segs ms mo (Z_to_bv 64 215) eq_refl).
Qed.

End NodesAmmFO.
