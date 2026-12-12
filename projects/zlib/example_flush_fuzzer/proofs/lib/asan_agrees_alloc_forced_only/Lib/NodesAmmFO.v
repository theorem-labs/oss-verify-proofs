(* SPDX-License-Identifier: MIT *)
(** * Lib.NodesAmmFO — the memory-management outcomes of [Lib.NodesA_mm] at the release spec, filtered

    [Lib.NodesA_mm] builds the ASan runtime's mmap / munmap nodes from a characterisation of
    [syscall_spec]: under lps patch 04 an anonymous or fixed mapping that the model can serve had the
    grant as its only outcome.  The release spec offers the errnos beside every grant (and, for a
    MAP_FIXED over live memory, an errno that destroys the range); at the filtered step
    [Run.sstep_cfg alloc_forced_cfg] such a refusal is spurious as soon as a grant exists.  This file
    states the outcomes at the release spec through the executable checks ([mmap34_check],
    [fixedrw_check], munmap's [MmapSim.munmap_check_modeled]), the grant, the case split on any outcome,
    and that an errno beside a grant is spurious; [node_ok_spec_fo] is [Lib.NodesA_mm.node_ok_mm] over
    the filtered step, whose converse covers the outcomes that are not spurious refusals. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap Mprotect.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import
  PropExec MmapSim AllocSim ShapeAlg AgentLib RefNodes AsanCeil NodesFO.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NodesAmmFO () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;linux_placeC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State6kb_thpC4ELinuxProcessSemantics?LinuxProcessSem5State8m_kernelC5ELinuxProcessSemantics?LinuxProcessSem6Checks9PlacementFlinux_place_admissibleI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topI47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC47Corelib4Init9Datatypes3appI47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8RefNodes?grant_ok_na_pinC4ELinuxProcessSemantics?LinuxProcessSem5State>alloc_top_roomC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8AgentLib7u64_litC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C45stdpp9bitvector;definitions;bv_unsignedC5ELinuxProcessSemantics?LinuxProcessSem6Checks9Placement>linux_place_isC5ELinuxProcessSemantics?LinuxProcessSem6Checks9PlacementBlinux_place_is_iffC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2ex00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBtask_unmapped_baseC4ELinuxProcessSemantics?LinuxProcessSem5State8mmap_topC47Corelib4Init5Logic6eq_indC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8RefNodes=u64_roundtripK47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2or00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap8gap_fitsC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2or02C5ELinuxProcessSemantics?LinuxProcessSem6Checks9PlacementBlinux_place_existsC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO<pin_of_placeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_gprC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapHmmap_noreserve_backed_okI4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result00C5ELinuxProcessSemantics?LinuxProcessSem6Checks?ExecutableSpecs=check_syscallK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result01C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C5ELinuxProcessSemantics?LinuxProcessSem6Checks?ExecutableSpecsDcheck_syscall_ok_iffC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01K47Corelib4Init9Datatypes4prod01I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00I47Corelib4Init9Datatypes3nat00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAwith_mmap_backingC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS7MmapSim:mmap_modelC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<errno_ret_inC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_errnosK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result02C47Corelib4Init9Datatypes4andbC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude:listNN_eqbK47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic5proj2C6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude=listNN_eqb_eqC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO?pin_errno_falseC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO6Anon349pru34_posC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO6Anon348pru34_alC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO6Anon34<mmap34_checkC4ELinuxProcessSemantics?LinuxProcessSem5State<alloc_top_ltC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8AllocSimFpage_round_up_Z_boundsC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8PropExec9u64_rangeK46Stdlib9micromega7EnvRing5PExpr04C7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4Mmap:check_mmapC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapCwith_mmap_destroyedC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapImmap_fixed_destroyed_nextC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_fixed_rw_budget_okC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEwith_mmap_replacementC4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_fixed_rw_nextC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8PropExec:bv_eqb_neqC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall5w_is0C47Corelib4Init9Datatypes4negbC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_off_aligned_bC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude>check_ret_onlyC4ELinuxProcessSemantics?LinuxProcessSem5State9errno_retC4ELinuxProcessSemantics?LinuxProcessSem5State6EINVALC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_anon_bI47Corelib4Init9Datatypes6option00I4ELinuxProcessSemantics?LinuxProcessSem5State7FdEntry00C4ELinuxProcessSemantics?LinuxProcessSem5State9fd_lookupC4ELinuxProcessSemantics?LinuxProcessSem5State5m_fdsC5ELinuxProcessSemantics?LinuxProcessSem3Sys7Syscall4fd32K6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result03C4ELinuxProcessSemantics?LinuxProcessSem5State5EBADFC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAmmap_plain_anon_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap>mmap_modeled_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap@place_declined_bK4ELinuxProcessSemantics?LinuxProcessSem5State6VmMaps01C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_noaccessC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_start_brkC4ELinuxProcessSemantics?LinuxProcessSem5State6vm_brkC4ELinuxProcessSemantics?LinuxProcessSem5State8vm_limitC4ELinuxProcessSemantics?LinuxProcessSem5State<vm_mmap_baseC4ELinuxProcessSemantics?LinuxProcessSem5State:vm_init_spC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_noaccess_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEmmap_fixed_noaccess_bC56Stdlib6ZArith6BinInt1Z3lebC7ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys2Mm4MmapIcheck_mmap_fixed_overflowC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z3ltbC4ELinuxProcessSemantics?LinuxProcessSem5State<map_containsC4ELinuxProcessSemantics?LinuxProcessSem5State=maps_subtractC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapMmmap_fixed_noaccess_span_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap?mmap_fixed_rw_bC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapLmmap_fixed_rw_span_budget_okC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_fixed_rw_span_nextC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapImmap_noreplace_noaccess_bC47Corelib4Init9Datatypes3orbC4ELinuxProcessSemantics?LinuxProcessSem5State6EEXISTC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapCmmap_noreplace_rw_bC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO<gates_core50C56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z6eqb_eqC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6leb_gtC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanCeilCmmap_anon_b_of_coreC56Stdlib6ZArith6BinInt1Z7testbitC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanCeilDmmap_off_aligned_b_0C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8RefNodes:mmap_checkC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO>Z_to_bv_222_noC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only2AS8PropExec;bv_eqb_reflC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFOAfixed_errno_falseC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libMasan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO7FixedRW=fixedrw_check".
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
                      /\ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo e)) ->
  (forall i, ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) mo (eff i)) ->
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

(** A placement of Linux's is not an errno answer. lps 727298f3: the pin ([AS.RefNodes.grant_ok_na_pin]) takes the
    caller's hint and is Linux's ONE placement ([linux_place_is]); what it gives back about the address needs the
    request's length facts ([AS.RefNodes.grant_na_pin_not_errno]). *)
Lemma pin_errno_false : forall (hint : word) mo (a : word) nZ,
  0 < nZ -> nZ mod page_size = 0 -> grant_ok_na_pin hint mo a nZ = true -> errno_ret_in mmap_errnos a = false.
Proof.
  intros hint mo a nZ HnZ Hal Hg. exact (grant_na_pin_not_errno hint mo a nZ HnZ Hal Hg).
Qed.

Lemma pin_of_place : forall (hint : word) mo nZ p,
  0 < nZ -> nZ mod page_size = 0 ->
  linux_place (m_vmmaps mo) (kb_thp (m_kernel mo)) hint nZ p ->
  grant_ok_na_pin hint mo (Z_to_bv 64 p) nZ = true.
Proof.
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p%2p'2g0000g000Sg0011S10Q10Q10Q10Q10Q10g001VS11O1O1S12O1S13O1O1O1S14O1S15O1S16g002;g0031S17Q17g003OS18g003kS19f1O2g004IS1:Q17g004cS1;f2g005CS1<O2Q19O3g006;S1=g007;S1>f4O1g0082S1?g008gS1@f4O1O1f5f3f2O5g009^Q1>f5O1Q1?Q1@f5O1O1f6f4f3f2f1f0O8g00:nS1AQ1:Q17Q1;f3Q1<O2Q19O3Q1AQ18Q19f3O2Q1Ag00;IS1Bg00;eS1Cf3f4O2g00<BS1DQ1>f5O1O1O2Q1:g00=:S1Eg00=ZS1Fg00>TS1Gg00?1Q16Q16O2S1Hg00?QS1IQ1>f5O1O1g00@KS1JQ1>f5O1O1O3g00AAS1KQ15f3O2Q1KQ15f4O2S1LO3g00AgS1MO3O2O2O2Q1AQ1:Q17Q1;f4Q1<O2Q19O3Q1AQ18Q19f4O2Q1AQ1BQ1Cf4f5O2Q1DQ1>f6O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f6O1O1Q1JQ1>f6O1O1O3Q1LQ1KQ15f5O2S1NO3Q1MO3O2O2Q1:Q1Eg00BGS1Of8f7Q1Nf6O4Q1MO3f0Q1:Q17Q1;f6Q1<O2Q19O3Q1AQ18Q19f7O2Q1AQ1BQ1Cf7f8O2Q1DQ1>f9O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f9O1O1Q1JQ1>f9O1O1O3Q1KQ15f7O2Q1KQ15f8O2S1PO3Q1MO3O2O2Q1AQ18Q19f8O2S1QQ1AQ1BQ1Cf8f9O2Q1DQ1>f:O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f:O1O1Q1JQ1>f:O1O1O3Q1PQ1KQ15f9O2S1RO3Q1MO3O2Q1:Q1EQ1Of<f;Q1Rf:O4Q1MO3f0Q18Q19f:O2Q1AQ1BQ1Cf;f<O2S1SQ1DQ1>f=O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f=O1O1Q1JQ1>f=O1O1O3Q1KQ15f;O2Q1KQ15f<O2S1TO3Q1MO3O2Q1AQ1BQ1Cf<f=O2Q1DQ1>f>O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f>O1O1Q1JQ1>f>O1O1O3Q1TQ1KQ15f=O2S1UO3Q1MO3Q1:Q1EQ1Of@f?Q1Uf>O4Q1MO3f0Q1BQ1Cf>f?O2Q1DQ1>f@O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>fAO1O1Q1JQ1>fAO1O1O3Q1KQ15f?O2Q1KQ15f@O2O3Q1MO3g00D2Q1>fBO1O1Q18Q1CQ1DQ1>fBO1O1g00DoO2g00ElO2g00FefAg00HHS1VfBQ1<O2Q1BQ19fBO2Q1BQ19Q1<O2S1WQ1BQ19Q1;fDQ1<O2O2pB1000pB1000g00I9g00IaS1XQ10Q11O1O1S1YQ1XQ14O1S1ZO2Q18Q19Q1YO2Q1BQ19Q1ZO2Q18Q19g00J?Q1YQ1ZO2S1[O2pB1000pB1000Q1BQ19Q1YO2S1\g00J\S1]g00K8Q1YQ1Zf1O3pB0000i202HapB0120Q1\Q1]Q1BQ19Q1[O2pB1000pB1120Q1VfDQ1<O2Q1BQ19fDO2Q1WQ1BQ19Q1;fFQ1<O2S1^O2pB1000pB1000g00K\S1_fEQ1<O2g00L=Q1:Q17Q1<Q19O3S1`O1S1aQ1:Q17fFQ1Cg00LVS1bQ1<g00M3S1cfFQ1<O2O2Q1^O2O3pB1000g00MPS1dfFQ1<O2Q18Q19Q1<O2S1eQ1AQ1BQ19Q1;fGQ1<O2S1fO2Q18Q1fQ1<O2O2pB1000g00N7S1gfGQ1<O2Q18Q1<Q19O2S1hQ1AQ18Q1<Q1;fHQ1<O2S1iO2Q1BQ1iQ19O2O2pB1000g00N^S1jfHQ1<O2Q1`Q1:Q17Q1cfIQ1<O2Q19O3pB1000g00ODS1kfIQ1<O2Q1`Q1:Q17Q1;fJQ1<O2fJO3pB1000Q1cfJQ1<O2Q17Q1;fKQ1<O2Q17Q1_fMQ1<O2Q1aQ1:Q17fNQ1CQ1bQ1<Q1cfNQ1<O2O2Q1;fNQ1<O2O2O3pB1000Q1dfNQ1<O2Q1eQ1AQ1BQ19Q1;fOQ1<O2S1lO2Q18Q1lQ1<O2O2pB1000Q1gfOQ1<O2Q1hQ1AQ18Q1<Q1;fPQ1<O2S1mO2Q1BQ1mQ19O2O2pB1000Q1jfPQ1<O2Q1`Q1:Q17Q1cfQQ1<O2Q19O3pB1000Q1kfQQ1<O2Q1`Q1:Q17Q1;fRQ1<O2fRO3pB1000Q1cfRQ1<O2Q17Q1;fSQ1<O2Q17p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17g00OjS1ng00PJS1og00Q6g00QbS1pQ17g00RKS1qQ17g00S4S1rQ1rQ1rQ1rQ1rQ1rg00SSS1sO1O1O1O1O1S1tO1O2Q1pQ17Q1qQ17Q1tO2Q1pQ17Q1qQ17Q1rQ1sO1O2Q1qQ17Q1sO2O3O3O3g00T2O2S1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1ug00T^Q1oO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3g00U>Q1oO1g00U^S1vQ17Q1vQ17Q1vQ17g00V<S1wQ17f8O2f4g00VZQ17O1O4f2Q1wQ17f6O2O4f1Q1vQ17Q1wQ17f5O2f3Q1wQ17f7O2O4O4g00W8Q17O1g00WVS1xg00X:S1yQ17O1g00XeS1zg00YDS1{Q1{g00YdS1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|g00ZDS1}Q1yQ17O1Q1zQ1{Q1{Q1|g00ZhS1~Q17g00[SS20Q17Q10g00\6S21Q11O1O1O2S22g00\[S23g00]BS24Q17Q19O2S25O4g00]eS26O7S27g00^ES28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q21Q11O1O2S29Q23Q20Q17Q10Q11O1O2S2:O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q27Q28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q13O2S2;Q23Q25O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22g00^gS2<Q25O4Q26O7S2=Q28Q1{O1g00_NS2>Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22Q2<Q29O4Q26O7g00`2S2?Q1yQ17O1Q1zQ1{Q1{Q1|f:O6O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2<Q22O4Q26O7S2@Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q2?Q1yQ17O1Q1zQ1{Q1{Q1|f;O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q29Q2<Q22O4Q26O7O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|g00`VQ1yQ17O1Q1zQ1{Q1{Q1|Q27O6S2AQ28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2:Q23g00a:S2BQ17g00a]S2CQ17Q22Q2;O3Q29O3O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q27Q28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q12O2S2DQ23Q20Q17Q11O2S2EO4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q27Q28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q21Q21Q11O1O1O2S2FQ23Q25O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q2=Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22Q2<Q2DO4Q26O7Q2?Q1yQ17O1Q1zQ1{Q1{Q1|f<O6O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q2@Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q2?Q1yQ17O1Q1zQ1{Q1{Q1|f=O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2DQ2<Q22O4Q26O7O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q2AQ28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2EQ23Q2BQ17Q2CQ17Q22Q2FO3Q2DO3O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2BQ17Q20Q17Q21Q10Q11O1O1O2S2GQ2CQ17Q2CQ17Q24Q17Q1XQ13O1S2HO2Q24Q17Q1XQ10Q10Q10Q10Q14O1O1O1O1O1S2IO2S2JO3Q2JO3O3Q2<g00b@Q17Q24Q17Q1YO2Q15O3S2KO4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2BQ17Q2EQ2:O3g00bcS2LQ2GO4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2<Q2EO4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2DQ23Q25O4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q29Q23Q25O4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2<Q2:O4Q26O7Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2LQ2EO4Q26O7Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2EQ2<Q2KO4Q26O7O7O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8g00cJQ1yQ17O1Q1|O2g00clf0f2g00d^Q1EQ1MO2Q1:Q1Eg00e8f0f2O2Q1MO3dg00edQ17Q19f1O3O4i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126i274__x4pB0127i284__x5pB0128i294__x6pB0129i2:4__x7pB012:i2;4__x8pB012;i2<4__p1pB012<i2=4__p2pB012=i2>4__p3pB012>i2?4__p4pB012?p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q1:Q17f5Q19O3Q1:Q17f3f2O3pB1000Q1:Q17f6Q19O3Q1:Q17f9Q19O3S2MpB1000Q18f7Q19O2Q1AQ18f8f5O2f;O2pB1000Q1QQ1Af=Q18f6f9O2O2pB1000Q2Mg00fCS2NpB1000Q1:Q17f6Q1CQ1bf:f<O2f7O2O3pB1000Q1:Q17f:Q19O3Q1:Q17f9f6O3pB1000Q1:Q17f;Q19O3Q1:Q17f=Q19O3pB1000Q18f<Q19O2Q1AQ18f=f;O2fBO2pB1000Q18Q19f=O2Q1AfDQ18f<f>O2O2pB1000Q1:Q17f>Q19O3Q2NpB1000Q1:Q17f:Q1CQ1bf?f@O2f=O2O3pB1000Q18Q1Cf>Q1bQ1bQ2HQ2IO2Q2IO2O2Q1[O2Q1BQ1Sf?O2Q18Q19f<O2Q1:Q17f@Q19O3S2OQ2OQ18Q19f@O2Q1AQ1BQ19f@O2Q18f@Q1[O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?f0Q1BQ19f8O2Q1Bf8Q19O2Q1BQ19f1O2Q1Bf1Q19O2f2f9Q1<Q1DQ1>fVO1O1f8f1fUfTf3f4f5f6f7f:f;f<f=f>fCfEfIfMfRfSOLi2@7__arithpB212@i2A2r0pB212Ai2B2q0pB212Bi2C2H8pB212Ci2D2H7pB212Di2E2H6pB212Ei2F2H5pB212Fi2G2H4pB212Gi2H1rpB212Hi2I1qpB212Ii2J2H3pB212Ji2K2H2pB212Ki2L2H1pB212Li2M2H0pB212Mi2N1HpB212Ni2O6__sat5pB212Oi2P6__sat6pB212Pi2Q6__sat7pB212Qi2R6__sat8pB212RO2Q1:Q17g00f`S2PQ15Q1KQ15fAO2O2fAO3Q1AQ1:Q1Eg00gJS2QQ1>fDO1Q1?Q1@fDO1O1S2RfEfCQ1KQ15fBO2S2SO5Q1MO3Q1=Q1>fEO1Q1?Q1@fEO1O1S2TfFfDQ2PQ15Q1KQ15fCO2S2UO2S2VO5S2WpB1000Q1=Q1>fDO1Q2RfEfCQ2PQ15Q2SO2O5Q1:Q1EQ2QQ1>fEO1Q2TfFfDQ2UO5Q1MO3pB1000S2XQ2WQ1:Q1EQ2QQ1>fFO1Q1?Q1@fFO1O1S2YfGfEQ1KQ15fDO2O5Q1MO3pB1000g00hRQ1>fDO1Q2RfEfCQ2SfAf@O7f0n2111000010120000000Q2Xf0g00i^Q17fCQ17Q1=Q1>fFO1Q2YfGfEf0O5i2S1zpB012Sf@Q2Vf1O6O1pB212NQ1:Q1EQ1OfEfDQ2SfCO4Q1MO3ei2T2UppB212Ti2U5HroompB212Ui2V2B4pB012Vi2W2B3pB012Wf1f0O2n2011000000121000000pB012Ni2X2B2pB012Xf1f0O2n2011000000121000000pB012Ni2Y2B1pB012Yf1f0O2n2011000000121000000i2Z1apB212Zi2[2HppB012[i2\3HalpB012\i2]3HnZpB012]i2^1ppB012^i2_2nZpB012_i2`2mopB012`i2a4hintpB012ao").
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
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p%2p%3p'2g0000g000Sg0011S10Q10Q10Q10Q10Q10g001VS11O1O1S12O1S13O1O1O1S14O1S15O1S16g002;g0031S17g003OS18g003kS19f0O2g004IS1:Q17g004cS1;f1g005CS1<O2Q19O3g00j<S1=Q16Q16g00:nS1>Q1:Q17Q1;g00f`S1?Q15f0O2S1@Q1<O2Q19O3S1AQ1>Q18Q19Q1@O2S1BQ1>g00;IS1Cg00;eS1DQ1@f3O2g00<BS1Eg007;S1Ff4O1O1O2Q1:g00=:S1Gg00=ZS1Hg00>TS1Ig00?1Q16Q16O2S1Jg00?QS1KQ1Ff4O1O1g00@KS1LQ1Ff4O1O1O3f0g00AAS1MQ15f3O2O3g00AgS1NO3O2O2O2i201apB0120O2Q1=Q16Q16Q1>Q1AQ1>Q1BQ1>Q1CQ1DQ1@f4O2Q1EQ1Ff5O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff5O1O1Q1LQ1Ff5O1O1O3f0Q1MQ15f4O2O3Q1NO3O2O2O2pB0120Q1CQ1Dg00jVS1Of4O2g00k]S1PQ1Ff5O1O1O2Q1=Q16Q16Q1:Q1Gg00BGS1Qf8f7f0f6O4Q1NO3pB0120O2pB1000f0Q16Q1>Q1AQ1>Q1BQ1>Q1CQ1DQ1@f6O2Q1EQ1Ff7O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff7O1O1Q1LQ1Ff7O1O1O3f0Q1MQ15f6O2O3Q1NO3O2O2O2Q1>Q1:Q17Q1;Q1?Q15f1O2S1RQ1<O2Q19O3Q1>Q18Q19Q1RO2Q1>Q1CQ1DQ1Rf7O2Q1EQ1Ff8O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff8O1O1Q1LQ1Ff8O1O1O3f1Q1MQ15f7O2O3Q1NO3O2O2Q1CQ1DQ1Of8O2Q1PQ1Ff9O1O1O2Q1=Q16Q16Q1:Q1GQ1Qf<f;f0f:O4Q1NO3pB0120O2pB1000f0Q1:Q17Q1;Q1?Q15f3O2Q1<O2Q19O3Q1>Q18Q19Q1?Q15f4O2S1SO2Q1>Q1CQ1DQ1Sf:O2Q1EQ1Ff;O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff;O1O1Q1LQ1Ff;O1O1O3f4Q1MQ15f:O2O3Q1NO3O2O2Q1>Q18Q19Q1?Q15f5O2S1TO2Q1>Q1CQ1DQ1Tf;O2Q1EQ1Ff<O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff<O1O1Q1LQ1Ff<O1O1O3f5Q1MQ15f;O2O3Q1NO3O2Q1CQ1DQ1Of<O2Q1PQ1Ff=O1O1O2Q1=Q16Q16Q1:Q1GQ1Qf@f?f0f>O4Q1NO3pB0120O2pB1000f0Q18Q19Q1?Q15f7O2O2Q1>Q1CQ1DQ1?Q15f8O2f>O2Q1EQ1Ff?O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff?O1O1Q1LQ1Ff?O1O1O3f8Q1MQ15f>O2O3Q1NO3O2Q1>Q1CQ1DQ1?Q15f9O2f?O2Q1EQ1Ff@O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff@O1O1Q1LQ1Ff@O1O1O3f9Q1MQ15f?O2O3Q1NO3Q1CQ1DQ1Of@O2Q1PQ1FfAO1O1O2Q1=Q16Q16Q1:Q1GQ1QfDfCf0fBO4Q1NO3pB0120O2pB1000f0Q1CQ1DQ1?Q15f;O2fAO2Q1EQ1FfBO1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1FfCO1O1Q1LQ1FfCO1O1O3f<Q1MQ15fBO2O3Q1NO3Q1CQ1DQ1OfCO2Q1PQ1FfDO1O1O2g00K\S1UQ1?Q15f>O2S1VQ1<g00HHS1WfDQ1<O2Q1CQ19fDO2Q1CQ19Q1<O2S1XQ1CQ19Q1;fFQ1<O2O2pB1000pB1000Q1WQ1?Q15f?O2S1YQ1<O2Q1CQ19Q1YO2Q1XQ1CQ19Q1;Q1?Q15fAO2S1ZQ1<O2S1[O2pB1000pB1000Q1UQ1?Q15f@O2S1\Q1<O2g00L=S1]Q1:Q17Q1<Q19O3S1^O1S1_Q1:Q17Q1ZQ1Dg00LVS1`Q1<g00M3S1aQ1ZQ1<O2O2Q1[O2O3pB1000g00MPS1bQ1ZQ1<O2Q18Q19Q1<O2S1cQ1>Q1CQ19Q1;Q1?Q15fBO2S1dQ1<O2S1eO2Q18Q1eQ1<O2O2pB1000g00N7S1fQ1dQ1<O2Q18Q1<Q19O2S1gQ1>Q18Q1<Q1;Q1?Q15fCO2S1hQ1<O2S1iO2Q1CQ1iQ19O2O2pB1000g00N^S1jQ1hQ1<O2Q1^Q1:Q17Q1aQ1?Q15fDO2S1kQ1<O2Q19O3pB1000g00ODS1lQ1kQ1<O2Q1^Q1:Q17Q1;Q1?Q15fEO2S1mQ1<O2Q1mO3pB1000Q1aQ1mQ1<O2Q17Q1;Q1?Q15fFO2S1nQ1<O2S1oQ17Q1UfMQ1<O2Q1_Q1:Q17fNQ1DQ1`Q1<Q1afNQ1<O2O2Q1;fNQ1<O2O2O3pB1000Q1bfNQ1<O2Q1cQ1>Q1CQ19Q1;fOQ1<O2S1pO2Q18Q1pQ1<O2O2pB1000Q1ffOQ1<O2Q1gQ1>Q18Q1<Q1;fPQ1<O2S1qO2Q1CQ1qQ19O2O2pB1000Q1jfPQ1<O2Q1^Q1:Q17Q1afQQ1<O2Q19O3pB1000Q1lfQQ1<O2Q1^Q1:Q17Q1;fRQ1<O2fRO3pB1000Q1afRQ1<O2Q17Q1;fSQ1<O2S1rQ17g00T^S1sg00PJS1tO1g00U>S1uQ1tO1g00VZS1vQ17O1g00W8S1wQ17O1g00`VS1xg00X:S1yQ17O1g00XeS1zg00YDS1{Q1{g00YdS1|g00ZDS1}Q1yQ17O1Q1zQ1{Q1{Q1|g00ZhS1~Q17g00]BS20Q17g00IaQ10Q10Q10Q10Q10Q10Q14O1O1O1O1O1O1O1S21O2S22g00\[S23Q20Q17Q19O2S24O4g00]eS25O7O6g00cJQ1yQ17O1Q1|O2S26g00clf0f2g00d^Q1GQ1NO2Q1:Q1Gg00e8f0f2O2Q1NO3dg00edQ17Q19f1O3O4S27i214__ffpB2121i228__varmappB2122i235__witpB2123Q1:Q17Q21Q19O3S28g00fCS29pB1000f0i247__arithpB2124i252r0pB2125i262q0pB2126i272H8pB2127i282H7pB2128i292H6pB2129i2:2H5pB212:i2;2H4pB212;i2<1rpB212<i2=1qpB212=i2>2H3pB212>i2?2H2pB212?i2@2H1pB212@i2A2H0pB212Ai2B1HpB212Bi2C6__sat5pB212Ci2D6__sat6pB212DQ1_eO3Q1:Q17Q1VQ1DQ1`Q1<Q1aQ1VQ1<O2O2Q1;Q1VQ1<O2O2O3g00lTQ17Q1;Q1YQ1<O2Q17Q1:Q17Q1\Q1DQ1`Q1<Q1aQ1\Q1<O2O2f0O2O3i2E1zpB012Ef0Q19f;O6Q1:Q17Q1YQ1DQ1`Q1<Q1aQ1YQ1<O2O2Q19O2O3Q1WQ1\Q21O2Q1CQ19Q1\O2Q1CQ19Q21O2S2:Q1CQ19Q1;Q1dQ21O2O2pB1000pB1000g00m0Q1ZQ21O2Q1CQ19Q1ZO2Q2:Q1CQ19Q1aQ1hQ21O2O2pB1000pB1000Q1WfHQ21O2Q1CQ19fHO2Q2:Q1CQ19Q1;fJQ21O2O2pB1000pB1000Q1UQ1hQ21O2Q1]Q28O1S2;Q1:Q17Q1kQ1DQ1`Q21Q1aQ1kQ21O2O2Q1;Q1kQ21O2O2O3pB1000Q1bQ1kQ21O2Q18Q19Q21O2S2<Q1>Q1CQ19Q1;Q1mQ21O2S2=O2Q18Q2=Q21O2O2pB1000Q1fQ1mQ21O2Q18Q21Q19O2S2>Q1>Q18Q21Q1;Q1nQ21O2S2?O2Q1CQ2?Q19O2O2pB1000Q1jQ1nQ21O2Q28Q1:Q17Q1aQ1?Q15fGO2S2@Q21O2Q19O3pB1000Q1lQ2@Q21O2Q28Q1:Q17Q1;Q1?Q15fHO2S2AQ21O2Q2AO3pB1000Q1aQ2AQ21O2Q17Q1;Q1?Q15fIO2S2BQ21O2Q17Q1UfPQ21O2Q2;Q1:Q17fQQ1DQ1`Q21Q1afQQ21O2O2Q1;fQQ21O2O2O3pB1000Q1bfQQ21O2Q2<Q1>Q1CQ19Q1;fRQ21O2S2CO2Q18Q2CQ21O2O2pB1000Q1ffRQ21O2Q2>Q1>Q18Q21Q1;fSQ21O2S2DO2Q1CQ2DQ19O2O2pB1000Q1jfSQ21O2Q28Q1:Q17Q1afTQ21O2Q19O3pB1000Q1lfTQ21O2Q28Q1:Q17Q1;fUQ21O2fUO3pB1000Q1afUQ21O2Q17Q1;fVQ21O2Q17Q17Q17Q17g00OjS2EQ1tg00maS2Fg00QbS2GQ17g00nMQ17g00o6Q17g00oWQ11O1O2g00RKS2HQ17g00S4S2IQ2IQ2Ig00SSS2JO1O1O1S2KO2S2LO3Q2HQ17Q2JO2S2MO3Q2FQ2GQ17Q2HQ17Q2IQ2KO1S2NO2Q2LO3g00Q6S2OQ2GQ17Q2HQ17Q2IQ2JO1O2Q2MO3g00T2S2PO2O2O2Q1sQ1tO1O3Q1uQ1tO1g00U^S2QQ17Q2QQ17Q2QQ17g00V<S2RQ17f3O2f3Q1vQ17O1O4f2Q1vQ17O1O4f1Q1vQ17O1O4Q1wQ17O1g00WVS2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17g00[SS2TQ17Q11O2S2UQ23g00a:S2VQ17g00a]S2WQ17Q22Q2TQ17Q13O2S2XO3Q24O3O4Q25O7g00^ES2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q24g00^gS2ZQ2UO4Q25O7S2[Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q24Q2ZQ2TQ17Q10Q11O1O2S2\O4Q25O7S2]Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22g00bcS2^Q2UO4Q25O7O8O8O8Q26Q27pB2121pB2122pB2123i2F4__x1pB012Fi2G4__x2pB012Gi2H4__x3pB012HQ17Q17Q17Q1:Q17f0Q1DQ1`Q21f2O2Q19O2O3Q18Q19f1O2Q18Q19f3O2Q1CQ21f3O2pB1000pB1000pB1000pB112FpB112GpB112Hf0f9fXQ1?Q15fRO2fBfJfWO6pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212Di2I6__sat7pB212IQ1CQ1<Q1\O2ei2J1EpB212JpB212JQ1CQ1<Q1VO2g00i^Q16f?Q16Q1:Q1GQ1HQ1IQ1JQ1KQ1FfGO1O1Q1LQ1FfGO1O1O3f0Q1MQ15fFO2O3Q1NO3i2K1bpB012Kf2Q1MQ15Q1YO2S2_g0105f?O1O6Q1:Q1GQ1HQ1IQ1JQ1KQ1FfFO1O1Q1LQ1FfFO1O1O3Q2_Q1MQ15fEO2O3Q1NO3g011^S2`Q17Q17g0128S2ag012RS2bQ1IQ1JQ1KQ1FfHO1O1Q1LQ1FfHO1O1O3S2cQ1<Q1PQ1FfHO1O1fGf0O5Q2bQ2cQ1OQ1EQ1FfHO1O1fGf0O5O2i2L1gpB012LS2dQ1\g013OQ1\Q1OO2g0146S2eQ18Q1\Q1OO2Q1CQ1OQ1\O2O2Q2eQ18Q1ZQ1OO2Q1CQ1OQ1ZO2Q2aQ2bQ1IQ1JQ1KQ1FfIO1O1Q1LQ1FfIO1O1O3S2fQ1<Q1PQ1FfIO1O1fHQ1dO5Q2bQ2fQ1OQ1EQ1FfIO1O1fHQ1dO5O2f0Q18Q1dQ1OO2g014VQ2bQ1IQ1JQ1KQ1FfJO1O1Q1LQ1FfJO1O1O3S2gQ1<Q1PQ1FfJO1O1S2hfIQ1hO5S2iQ2bQ2gQ1OQ1EQ1FfJO1O1S2jfIQ1hO5S2kg0150S2lQ1:Q17Q1iQ19O3S2mQ1>Q1CQ1<Q1hO2S2nQ1>Q1CQ1DQ1hfIO2S2oQ2hO2S2pQ1:Q1GQ1HQ2gQ1MQ15Q1hO2Q1MQ15fIO2O3Q1NO3S2qO2S2rO2f?Q2lQ2nQ2rf4Q2lQ2pQ2qQ1WfIQ1<O2Q1CQ19fIO2Q1XQ1CQ19Q1;fKQ1<O2O2pB1000pB1000Q1WQ1kQ1<O2Q1CQ19Q1kO2Q1XQ1CQ19Q1oO2pB1000pB1000Q1UQ1mQ1<O2Q1_Q1:Q17Q1nQ1DQ1`Q1<Q1aQ1nQ1<O2O2Q1oO2O3pB1000Q1bQ1nQ1<O2Q1cQ1>Q1CQ19Q1;Q2@Q1<O2S2sO2Q18Q2sQ1<O2O2pB1000Q1fQ2@Q1<O2Q1gQ1>Q18Q1<Q1;Q2AQ1<O2S2tO2Q1CQ2tQ19O2O2pB1000Q1jQ2AQ1<O2Q1^Q1:Q17Q1aQ2BQ1<O2Q19O3pB1000Q1lQ2BQ1<O2Q1^Q1:Q17Q1;Q1?Q15fJO2S2uQ1<O2Q2uO3pB1000Q1aQ2uQ1<O2Q17Q1;Q1?Q15fKO2Q1<O2Q17Q1UfRQ1<O2Q1_Q1:Q17fSQ1DQ1`Q1<Q1afSQ1<O2O2Q1rO2O3pB1000Q1bfSQ1<O2Q1cQ1>Q1CQ19Q1;fTQ1<O2S2vO2Q18Q2vQ1<O2O2pB1000Q1ffTQ1<O2Q1gQ1>Q18Q1<Q1;fUQ1<O2S2wO2Q1CQ2wQ19O2O2pB1000Q1jfUQ1<O2Q1^Q1:Q17Q1afVQ1<O2Q19O3pB1000Q1lfVQ1<O2Q1^Q1:Q17Q1;fWQ1<O2fWO3pB1000Q1afWQ1<O2Q17Q1;fXQ1<O2Q17p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q2EQ1tQ2OQ2GQ17Q2HQ17Q2IQ2IQ2NO1S2xO1O2Q2GQ17Q2HQ17Q2xO2Q2MO3O3Q2PO2S2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ1sQ1tO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1uQ1tO1Q2QQ17Q2QQ17Q2QQ17Q2RQ17f7O2f4Q1vQ17O1O4f2Q1vQ17O1O4f1Q2QQ17Q2QQ17Q2RQ17f8O2f5Q1vQ17O1O4f3Q2RQ17f6O2O4O4Q1wQ17O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ2ZQ24O4Q25O7S2zQ2YQ1{O1g00_NS2{Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ2ZQ2TQ17Q12O2S2|O4Q25O7g00`2S2}Q1yQ17O1Q1zQ1{Q1{Q1|f:O6O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q24Q2ZQ2XO4Q25O7S2~Q2YQ1{O1Q2{Q1yQ17O1Q1zQ1{Q1{Q1|Q2}Q1yQ17O1Q1zQ1{Q1{Q1|f;O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2|Q2ZQ2XO4Q25O7O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ23Q24O4Q25O7S30Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2TQ17g00\6S31Q10Q11O1O1O2S32Q23Q2UO4Q25O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q30Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2TQ17Q31Q12O1O2S33Q23Q24O4Q25O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2zQ2YQ1{O1Q2{Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ2ZQ32O4Q25O7Q2}Q1yQ17O1Q1zQ1{Q1{Q1|f<O6O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2~Q2YQ1{O1Q2{Q1yQ17O1Q1zQ1{Q1{Q1|Q2}Q1yQ17O1Q1zQ1{Q1{Q1|f=O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q32Q2ZQ2XO4Q25O7O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q30O6Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2UQ23Q2VQ17Q2WQ17Q2XQ33O3Q32O3O4Q25O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2UQ2ZQ2TQ17Q31Q31Q11O1O1O2S34O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2VQ17Q34Q2\O3Q2^Q2TQ17Q31Q11O1O2S35O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2[Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q32Q23Q24O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2|Q23Q24O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2]Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2VQ17Q2UQ2\O3Q2^Q35O4Q25O7O8O8O8O8O8O8O8O8O8O8O8O8O8Q26Q27pB2121pB2122pB2123pB012FpB012GpB012Hi2M4__x4pB012Mi2N4__x5pB012Ni2O4__x6pB012Oi2P4__x7pB012Pi2Q4__x8pB012Qi2R4__p1pB012Ri2S4__p2pB012Si2T4__p3pB012Ti2U4__p4pB012Up-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q18f6Q19O2Q1>Q18f7f4O2f9O2pB1000Q18Q19f7O2Q1>f;Q18f5f8O2O2pB1000Q1:Q17f8Q19O3Q1:Q17f7f3O3pB1000Q1:Q17f9Q19O3Q1:Q17f;Q19O3pB1000Q18f:Q19O2Q1>Q18f;f9O2f?O2pB1000Q18Q19f;O2Q1>fAQ18f:f<O2O2pB1000Q1:Q17f<Q19O3Q29pB1000Q1:Q17f7Q1DQ1`f=f>O2f;O2O3pB1000Q18f7f<O2Q1CQ1Df=f9O2f:O2Q18Q19f9O2Q1:Q17f>Q19O3S36Q36Q18Q19f=O2Q1CQ1Df=f>O2f?O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112FpB112GpB112HpB112MpB112NpB112OpB112PpB112QpB112RpB112SpB112TpB112Uf0Q1CQ19f8O2Q1Cf8Q19O2Q1CQ19f1O2Q1Cf1Q19O2f9Q1<Q1Of8f1Q1PQ1Ff[O1O1fZQ1?Q15fTO2f5f6f:f;f<f=f>fAfFfLfPfXfYOIpB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212Df3O4O4O4Q2ieO3i2V3HltpB012Vf0O1Q1CQ1OQ1dO2g015KQ2iQ2kQ2lQ2mQ1>Q1CQ1OQ1hO2S37Q1>Q1CQ2oQ2jO2S38Q2qO2S39O2f?Q2lQ37Q39f0Q2lQ38Q2qf7f3O4O4O4Q2keO3i2W3HgepB012Wf0O1i2X1si2Y1ln200112X01021112Y1112YpB212XO4Q1=Q17Q2dO2g015eQ1FfHO1g0082S3:g008gS3;fHO1O1fIfGfFfEf0O7Q1=Q17Q17g006;S3<Q1FfIO1Q3:Q3;fIO1O1fJfHf0O5pB0120O2Q1=Q17Q17Q3<Q1FfJO1Q3:Q3;fJO1O1fKfIf0O5pB0120Q1=Q16Q16Q1:Q1GQ1QfLfKf0fJO4Q1NO3pB0120O2f0Q17Q3<Q1FfLO1Q3:Q3;fLO1O1fMfKf0O5Q2`Q16Q16Q1:Q1GQ1QfOfNf0fMO4Q1NO3pB0120Q1MQ15f1O2g0171fNfMfLf1fKfJf0O7O4i2Z2HppB012Zi2[1ppB012[f1f0O2i2\1xn200100000012112\000i2]1epB212]i2^3HexpB212^i2_5HfreepB212_i2`4HlowpB212`i2a4HtoppB012ai2b2A4pB012bi2c2A3pB012cf1f0O2n2011000000121000000pB012Bi2d2A2pB012df1f0O2n2011000000121000000pB012Bi2e2A1pB012ef1f0O2n2011000000121000000pB012BpB0120f1f0O2n201100000012112\000pB012Bi2f3HalpB012fi2g3HnZpB012gi2h2nZpB012hi2i2mopB012ii2j4hintpB012jo").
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

(* lps 727298f3: the pin is Linux's one placement, no longer the four-part guard, so [g34 -> pin] (the old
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
(* lps 727298f3: the kernel does not decline the caller's hint (a declined hint makes the call unmodeled:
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
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p'2g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1O1S14O1O1O1O1S15O1S16g004IS17g00=:S18g00BGS19g018gp,2msg00SSO2S1:p,2mof0g019eS1;p,3lenO1O4g00AgS1<O3Q17Q18g01:cg00AAS1=Q15g00IaS1>Q12g00\6S1?Q14O1O1O1O2S1@p,2moQ1;p,3lenO1O3S1AQ1<O3g01<0S1Bg01<mS1Cg002;S1DQ1Dg00U>S1Eg01=kS1FO1g00:nQ17g01>aS1Gg01?kS1Hf4f3f2O3g01A8S1If1f0O2O3g01BBS1Jf5f3g01C=S1KQ1Cf4f2f1O4O3pB1000S1LQ1Jf4f2Q1KQ1Cf3f1f0O4O3Q17Q1GQ1Hf5f4f3O3Q1If2f1O2O3S1MpB1000Q1MQ1Jf6f4Q1KQ1Cf5f3f2O4O3pB1000g01D5f4f3f2f1f0O5f1n2001000000120000000i203evspB0120i212m'pB0121i221mpB0122i233effpB0123i241ipB0124Q1BQ1CQ1DQ1DQ1EQ1FO1Q1LpB1120pB1121pB1122pB1123pB1124f0g01EIp,4segsp,2msQ1=Q15Q1>Q12Q1?Q1?Q1?Q1?Q12Q1?Q13O1O1O1O1O1O1O1O1O2O3S1Ng01F?f3g00T^S1Og00?1S1PQ16Q1EQ10Q11Q14O1O1O1O2O1g00OjS1QQ1PQ16Q16O2S1Rg01G=S1SQ16Q16f3Q1=Q15Q1;p,3lenO1O2S1TO4Q1OQ1RO1S1UO3S1VQ1UQ1Og01G]O1Q1OQ1PQ16g01HUO2O1O6S1Wp,2mog01I4S1XQ1@f3Q1Tg01J:S1Yf3Q1Tp,2moO3O4S1ZQ1OQ1FO1g00i^S1[Q1GQ18Q1Gg01K_g01Lgf3O2S1\g01MgS1]Q18Q1Gg01O1S1^Q1^Q19Q1:p,2mof3Q1;p,3lenO1O4S1_Q1AO2g01OOS1`Q1VQ1VO2S1aO2Q1IQ1ZQ1OQ1FO1O2S1bQ1]n0100000020100n0100000020001S1cQ1GQ17Q1Gf0Q1IQ1XQ1@f4Q1TQ1Yf4Q1Tp,2moO3O4Q1OQ1FO1O2S1dO3i251cpB0125Q1[Q18g01PUQ18Q17Q1GQ18Q1Gf0Q1]Q18Q1GQ1^Q1^Q19Q1:p,2mof4Q1;p,3lenO1O4Q1AO2Q1`Q1QQ1RQ1SQ16Q16f4Q1TO4Q1UO3S1eQ1eO2S1fO2Q1dQ1]n0100000020100n0100000020001Q1dO3i261bpB0126Q1[Q18Q1<Q18Q17Q1GQ18Q1GQ1^Q1^f0Q1AO2Q1fO2Q1dQ1]n0100000020100Q1dO3pB0126Q1[Q18Q1<Q18Q17Q1GQ18Q1GQ1^Q1^Q1<f0O2Q1fO2Q1dQ1]n0100000020100Q1dO3pB0126Q1[Q18Q1<Q18Q17Q1GQ18Q1Gf0Q1dQ1]n0100000020100Q1dO3pB0126g00d^S1gQ1GQ1bO2Q1ag01Q5Q17Q18Q1aQ1<O3Q17Q1EQ1RO1S1hQ1eQ1eO3pB1000Q17Q1hQ1VQ1VO3Q17Q18Q1fQ1<O3pB1000g01QPQ1VQ1VO2Q1gQ1hQ1VO2O4O6Q17Q1GQ18Q1GQ1^Q1^Q1<Q1<O2Q1aO2Q1bQ1]n0100000020100Q1bO3eQ1Af1O6Q1_f2O6Q1\g01RYQ1:p,2mof3Q1;p,3lenO1g01TRg01VLf2O7O6Q17Q1GQ1cQ1bO3eQ1HQ1NQ1Wp,2moO3g01XEQ1WO1O6O6i271HpB2127i282HbpB0128i292HgpB0129i2:1apB012:o").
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
  spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 222)) mo (mkEffectU r [] [] [] [] []).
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
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
      (mkEffectU a [] [(a, Z_to_bv 64 (page_round_up_Z len))] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a Hg.
  apply spurious_refusal_not_refusal. cbn [eff_ret].
  rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) a Z_to_bv_222_no).
  exact (pin_errno_false (ms_gpr ms 0) mo a (page_round_up_Z len) pru34_pos pru34_al Hg).
Qed.

(** The same, in [Lib.NodesA_mm]'s terms. lps 727298f3: the granted addresses are the pin's (Linux's one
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
  spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 222)) mo (mkEffectU r [] [] [] [] []).
Proof using Hlen H1 H2 H3 H5 Hdecl.
  intros a r Hg Hb Er. exact (mmap34_spurious a r Hg Hb Er).
Qed.

Lemma rw34_grant_ns : forall a,
  grant_ok_na_pin (ms_gpr ms 0) mo a (page_round_up_Z len) = true ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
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
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p%2p%3p%4p%5p%6p'2g01<mS10g01ZBg007;S11p,2moO1O1g003OS12g00<BQ11p,2moO1O1S13g00ElS14O2g01[=p,3leng00I9g00IaS15g0011S16g001VS17O1O1S18Q15Q16Q16Q16Q16Q16Q16Q17O1O1S19O1S1:O1O1O1S1;O1S1<O2S1=Q12g003kS1>Q18O2g00;IS1?Q1>Q1<O2Q12Q1>g00J?Q18Q1<O2S1@O2pB1000pB1000S1AQ1?Q1>Q18O2S1Bg00J\S1Cg00K8Q18Q1<f1O3pB0000i202HapB0120S1DQ1BQ1CQ1?Q1>Q1@O2pB1000pB1120S1Eg00HHg00f`S1Fg000SS1GQ1;O1S1Hp,4addrO2S1Ig005CS1JO2S1KQ1?Q1>Q1IO2S1LQ1?Q1>Q1JO2S1MQ1?Q1>g004cS1NQ1IQ1JO2S1OO2S1PpB1000pB1000S1Qg00K\Q1IQ1JO2S1Rg00L=S1Sg004IS1Tg0031S1UQ1JQ1>O3S1VO1Q1TQ1UQ1Ig00;eS1Wg00LVS1XQ1Jg00M3Q1IQ1JO2S1YO2Q1OO2O3pB1000S1Zg00MPQ1IQ1JO2S1[Q12Q1>Q1JO2g00:nS1\Q1PQ12Q1OQ1JO2O2pB1000S1]g00N7Q1IQ1JO2S1^Q12Q1JQ1>O2Q1\Q12Q1JQ1OO2Q1?Q1OQ1>O2O2pB1000S1_g00N^Q1IQ1JO2S1`Q1VQ1TQ1UQ1YQ1>O3pB1000S1ag00ODQ1IQ1JO2S1bQ1VQ1TQ1UQ1OQ1IO3pB1000S1cQ1YQ1UQ1OQ1UQ1Ug00T^S1dg00PJS1eO1g00U>S1fQ1eO1g00V<S1gQ1Uf1O2S1hg00W8S1iQ1UO1g00WVS1jg00X:S1kQ1UO1g00XeS1lg00YDS1mQ1mg00YdS1ng00ZDS1oQ1kQ1UO1Q1lQ1mQ1mQ1ng00ZhS1pQ1Ug00]BS1qQ1UQ1>O2S1rg00^gS1sg00[SS1tQ1UQ17O2S1uO4g00]eS1vO7S1wg00^ES1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1rg00bcS1yQ1uO4Q1vO7S1zO8g00cJQ1kQ1UO1Q1nO2S1{g00clf0f2g00d^S1|g00=:S1}g00AgS1~O2Q1TQ1}g00e8f0f2O2Q1~O3dg00edQ1UQ1>f1O3O4S20i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124Q1UQ12Q1>f0O2Q1?Q1>f1O2S21pB1000pB1124f0p,3lenp,4HlenO2i257__arithpB2125i261rpB2126i271qpB2127i282H8pB2128i292H7pB2129i2:2H6pB212:i2;2H4pB212;i2<1HpB212<i2=6__sat6pB212=i2>6__sat7pB212>i2?6__sat8pB212?O2Q1\Q1?p,3leng019eS22p,3lenO1O2Q1?Q22p,3lenO1g01\oS23Q1Wp,3lenQ1JO2Q15Q17O1O2O2O2g01]LS24p,4addrO1Q1\Q1LQ12Q1IQ1@O2S25O2S26Q1=Q1AQ1DQ1EQ1KQ1QQ1RQ1ZQ1[Q1]Q1^Q1_Q1`Q1aQ1bQ1cQ1YQ1UQ1OQ1UQ1\Q1LQ25Q12p,3lenQ1@O2S27f:Q1LQ25f;f1O1Q1MQ1?Q1>f5O2pB1000S28p-0p-0Q1UQ1UQ1UQ1UQ1UQ1UQ1Ug00OjS29Q1eg00Q6S2:g00QbS2;Q1Ug00RKS2<Q1Ug00S4S2=Q2=Q2=Q2=Q2=Q2=g00SSS2>O1O1S2?O1S2@O1S2AO1S2BO1O2Q2;Q1UQ2<Q1UQ2AO2S2CQ2;Q1UQ2<Q1UQ2@O2S2DQ2;Q1UQ2<Q1UQ2?O2S2EQ2<Q1UQ2>O2S2FO3O3O3O3g00T2S2GO2S2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ29Q1eQ2HQ1dQ1eO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1fQ1eO1g00U^S2IQ1UQ2IQ1UQ2IQ1UQ1gQ1Uf7O2f3g00VZS2JQ1UO1O4f7Q1gQ1Uf5O2S2KO4f1Q2IQ1UQ1gQ1Uf4O2S2Lf2Q1gQ1Uf6O2S2MO4O4Q1iQ1UO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1tQ1Ug00\6S2NQ2NQ17O1O1O2S2Og00\[S2PQ1rO4Q1vO7S2QQ1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1tQ1UQ2NQ17O1O2S2RQ2PQ1tQ1UQ19O2S2SO4Q1vO7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2QQ1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1tQ1UQ1:O2S2TQ2PQ1rO4Q1vO7S2UO8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2OQ1sQ1rO4Q1vO7S2VQ1xQ1mO1g00_NS2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2OQ1sQ2RO4Q1vO7g00`2S2XQ1kQ1UO1Q1lQ1mQ1mQ1nf9O6S2YO7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1rQ1sQ2OO4Q1vO7S2ZQ1xQ1mO1Q2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ2XQ1kQ1UO1Q1lQ1mQ1mQ1nf:O6Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2RQ1sQ2OO4Q1vO7O7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1ng00`VS2[Q1kQ1UO1Q1lQ1mQ1mQ1nQ2QO6Q1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2SQ2Pg00a:S2\Q1Ug00a]S2]Q1UQ2OQ2TO3Q2RO3O4Q1vO7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1uQ1yQ1tQ1UQ2NQ16Q17O1O1S2^O2S2_O4Q1vO7Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2_Q1yg01_1Q1UQ2\Q1UQ1uQ2OO3Q1qQ1UQ15Q17O1O2O3O4Q1vO7O7Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1tQ1UQ16Q2NQ17O1O1S2`O2S2aQ1sg00b@Q1UQ1qQ1UQ18O2Q1HO3S2bO4Q1vO7S2cQ1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2\Q1UQ2SQ2_O3Q1yQ2aO4Q1vO7Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1rQ1sQ2SO4Q1vO7S2dQ1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2RQ2PQ1rO4Q1vO7Q1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1uQ1sQ2bO4Q1vO7S2eO8O8O8O8O8O8O8O8O8O8Q1{Q20pB2121pB2122pB2123pB0124i2@4__x2pB012@i2A4__x3pB012Ai2B4__x4pB012Bi2C4__x5pB012Ci2D4__x6pB012Di2E4__x7pB012Ei2F4__p1pB012Fi2G4__p2pB012Gp-0p-0Q1UQ1UQ1UQ1UQ1UQ1UQ1UQ1TQ1Uf5Q1>O3S2fQ1TQ1Uf2f3O3pB1000Q1TQ1Uf6Q1>O3Q1TQ1Uf8Q1>O3S2gpB1000Q12f7Q1>O2Q1\Q12f8f4O2f:O2pB1000Q12Q1>f8O2Q1\f<Q12f5f9O2O2pB1000Q1TQ1Uf9Q1>O3g00fCS2hpB1000Q1TQ1Uf7Q1WQ1Xf:f;O2f6O2O3pB1000Q1\Q1?f5f8O2Q1?f8Q23Q1Wf5f:O2Q15Q17O1O2O2O2Q12f:Q1@O2S2iQ1?Q1Wf9f:O2S2jf;O2Q12Q1>f:O2Q1TQ1Uf:Q1>O3S2kQ2ipB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB112@pB112ApB112BpB112CpB112DpB112EpB112FpB112Gf0Q1?Q1>f6O2S2lQ1?f6Q1>O2S2mf7Q1JQ13Q22p,3lenO1Q1If6p,3lenf8f9f:f;f<fAfBp,4Htopp,4Hposp,3HalOCpB2125pB212=i2H3H11pB012HpB012;f1f0O2n2001000000121000000pB2126pB2127i2I3H10pB212Ii2J2H9pB212JpB2128pB2129pB212:pB212=pB212>pB212?pB212;pB212<Q27g00i^S2ng0000S2oQ1HO1S2pg00AAS2qQ1Hp,3lenO2Q2pQ1TQ1UQ1FQ1Hf0O2S2rp,3lenO3i2K1bpB012KS2sg00Fep,3lenQ1=Q1AQ1DQ1EQ1KQ1QQ1RQ1ZQ1[Q1]Q1^Q1_Q1`Q1aQ1bQ1cQ1YQ1UQ1OQ1UQ1UQ1dQ1eO1Q1fQ1eO1Q1hQ1iQ1UO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2eQ1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1wQ1xQ1mO1Q2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ1zQ2eO7O8O8Q1{Q20pB2121pB2122pB2123pB0124Q1UQ12f0Q1@O2Q12Q1>f1O2Q1\Q1?Q1>f2O2Q12f2Q1@O2O2pB1000pB1000pB1124f0p,3lenf;p,4HlenO3pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?O2g018gS2tp,2msQ2=Q2>O1O2S2up,2H1O6Q1TQ1UQ1FQ1HQ2uO2S2vp,3lenO3Q2ng01>aS2wg01_TQ2tp,2msQ2>O2S2xQ2uQ2tp,2msQ2?O2S2yQ2tp,2msQ2@O2S2zQ2tp,2msQ2AO2S2{Q2tp,2msQ2BO2S2|f3p,2moO8S2}Q2wQ1TQ2wf0Q10Q2wf4Q1fg00?1S2~Q2pQ1fQ2oQ1GQ1:O1O1O1O2S30Q2wf4Q1fg01G]S31Q2wf1Q1fQ2~Q2pg01HUO2S32Q2wf0Q1}Q2wg01K_g01Lgf5O2S33Q1fQ2~Q2pQ2pO2S34Q2wf3Q1fQ34Q2wf2g01A8S35p,2moQ1dg01=kS36O1O2S37Q1}Q2wg01OOS38f4Q29Q34g01G=S39Q2pQ2pp,4addrQ2qQ1HQ22p,3lenO1O2S3:O4S3;Q1dQ34O1S3<O3S3=O2Q35g01`ZS3>p,4addrQ3:g01abS3?Q11p,2moO1p,4addrQ3:O3p,2moO4Q1dQ36O1O2g01MgS3@n0100000020000i2L2usi2M1pi2N1ln10112L0002002112M12NS3AQ3@i2O2zsn10112O0002012012M12NS3BQ1fQ34Q2wf2Q1}Q2wg01O1S3CQ3Cg01c0S3DQ1Hf5p,4addrO3S3EQ38f3Q3=O2O2S3Fg01c]S3Gp,5flagsp,2mop,4addrQ3:O4O2Q35g01diS3Hp,5flagsp,4addrQ3:g01f3S3Ig01fmS3JQ11p,2moO1p,4addrQ3:O3p,2moO2O4Q1dQ36O1O2Q3@n0100000020000Q3@n10112L0002012012M12Nn0100000020101Q3@i2P;eff_copyinsn10112P0002012012M12NS3KQ3@i2Q:eff_copiesi2R1mn10112Q0002012012R12NQ3@i2S:eff_writesn10112S0002012012M12NS3Li2T3effn0112T00016112612S12O12L12Q12PO3i2U1cpB012Ug01h4Q1HQ2uQ2qQ1HQ1>O2S3MQ1TQ2pQ2uQ3MO3S3Ng00lTQ2pQ2uQ2sf1Q3Mf0O6Q1TQ1UQ1FQ1HQ3MO2p,3lenO3Q1=Q1AQ1DQ1EQ1KQ1QQ1RQ1ZQ1[Q1]Q1^Q1_Q1`Q1aQ1bQ1cQ1YQ1UQ1OQ1Up-0p-0p-0Q1UQ1UQ1UQ1UQ29Q1eQ2:Q2;Q1Ug00nMQ1Ug00o6Q1Ug00oWQ17O1O2Q2EO3Q2<Q1UQ2=Q2>O1O2O3Q2GO2S3OQ29Q1eQ3OQ29Q1eQ3OQ1dQ1eO1O3O3O3Q1fQ1eO1Q2IQ1UQ2IQ1UQ1gQ1Uf3O2f1Q2JQ1UO1O4f4Q2IQ1UQ2JQ1UO1f2Q2LO4O4Q1iQ1UO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2VQ1xQ1mO1Q2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2OQ1sQ1tQ1UQ16Q17O1O2S3PO4Q1vO7Q2XQ1kQ1UO1Q1lQ1mQ1mQ1nf6O6O7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2ZQ1xQ1mO1Q2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ2XQ1kQ1UO1Q1lQ1mQ1mQ1nf7O6Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ3PQ1sQ2OO4Q1vO7O7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1rQ2PQ2SO4Q1vO7Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2dQ1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1rQ1sQ2RO4Q1vO7Q1xQ1mO1Q2XQ1kQ1UO1Q1lQ1mQ1mQ1nf8O6S3QO8O8O8O8O8Q1{Q20pB2121pB2122pB2123pB0124pB012@pB012ApB012BpB012FpB012Gi2V4__p3pB012Vp-0p-0p-0Q1UQ1UQ1UQ1UQ12f3Q1>O2Q1\Q12f4f1O2f5O2pB1000Q12Q1>f4O2Q1\f7Q12f2f5O2O2pB1000Q1TQ1UQ1>f4O3Q12Q1>f5O2S3RQ3Rf;pB1000pB1000pB1000pB1000pB1000pB1124pB112@pB112ApB112BpB112FpB112GpB112Vf0Q2hQ21Q1?f1Q1>O2Q1Jp,3lenQ1If1f5f6f;p,4Hlenp,4HposO<pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?i2W3Hu1pB212Wi2X2HzpB012XQ1SQ3NO1eO4Q1TQ1}g01iZQ2uO1S3Sg01PUS3TO3S3UeQ3UQ2nQ1}Q3TQ1}Q1TQ2wQ1}Q2wg01jTS3Vg01k2S3WQ2|O1O1S3Xg01l9S3Yf5g01mCS3Zg01n;S3[O1p,2moQ1dQ36O1O4S3\Q1}Q2wQ3Vg01o0S3]Q2zO1O1S3^g0200S3_g020RS3`Q2wg021Jg022Bp,2moO1g0236Q2{O1O2S3ag023oS3bQ3Yf5Q3Zg0259S3cO1p,2moQ1dQ36O1O4i2Y1xi2Z1fn10112Y00021012Z00S3dQ1}Q2wf0Q1}Q2wg025mQ2zO1Q3\Q3bn0100000020000Q1}Q2wg0273S3eQ2yQ2zQ2|O3Q1}Q2wg0286S3fg008gS3gp,2moO1Q11p,2moO1Q2xQ22Q2vO1S3hO4S3iQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf3Q37Q3@n10112O0002002012M12NS3jQ1}Q2wQ3CQ3Cg00gJS3kQ11p,2moO1g0082Q3gp,2moO1O1S3lQ2xQ3hf5O5S3mg01:cS3nQ2zp,2moQ3hO3S3oO2Q38f3Q29Q34Q39Q2pQ2pf5Q2qQ1HQ3hO2S3pO4S3qQ3<O3S3rO2S3sO2Q35g01I4S3tQ2zf5Q3pQ3Ig029;S3ug00?QQ11p,2moO1O1S3vQ29Q34Q3qg00@KQ11p,2moO1O1S3wO3S3xg02:2Q11p,2moO1O1S3yg02:lQ11p,2moO1O1S3zg02;gQ11p,2moO1O1S3{g02<\Q11p,2moO1O1S3|g02=SQ11p,2moO1O1S3}g02>NQ11p,2moO1O1S3~O8p,2moO2S40O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@i2[2m0n10112Q0002012012[12NQ3@i2\:eff_unmapsn10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12Pn0100000020001S41Q1}Q2wg02?GS42Q2yQ2zQ2|O3Q1}Q2wQ3iQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf2Q37Q3@n10112L0002002012M12NS43Q1}Q2wQ3CQ3mQ38f2Q3rO2S44O2S45Q35Q3tQ2zf5Q3pQ3IQ3uQ3vQ3xQ29Q34Q3qQ3yO3Q3zQ3{Q3|Q3}Q3~O8p,2moO2S46O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@i2]9eff_zerosn10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12Pn0100000020001S47Q1}Q2wg02@KS48Q2yQ2zQ2|O3Q1}Q2wg02AUS49Q14Q1WQ1FQ1HQ2xO2S4:Q3hO2S4;O2S4<g02B2S4=Q2xQ3hf5p,2moO4S4>Q1}Q2wQ3VQ49Q4;Q13O2O1S4?Q3bQ1}Q2wQ3Vg02CGS4@Q1NQ4:Q1JO2Q1>O2O1S4AQ3\Q1}Q2wQ3Vg02CdS4BQ1>Q4:O2O1S4CQ3bQ1}Q2wQ3Cg00=ZS4DQ3vQ2xQ3pO3S4Eg02DAS4FQ3wQ2xQ3pO3O2S4GQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf2Q37Q1}Q2wQ38f4Q29Q34Q39Q2pQ2pQ2xQ3pO4S4HQ3<O3S4IO2Q35Q3>Q2xQ3pQ3?Q11p,2moO1Q2xQ3pO3p,2moO4Q1dQ36O1O2Q3@n0100000020100n10112L0002002112M12NS4JQ1}Q2wQ3CQ3DQ1Hf5Q2xO3S4KQ38f2Q4IO2O2S4LQ35Q3HQ2zQ2xQ3pQ3IQ3uQ3vQ3wQ29Q34Q4Hg02E<S4MQ3yQ4:Q1WQ4:Q1FQ1HQ3pO2S4NO2O3O3Q3zQ3{Q3|Q3}Q3~O8p,2moO2S4OO4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ1}Q2wQ4Dg00>TQ34Q3vQ3wO3S4PQ2xQ3pO3S4QQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ4LQ35Q3tQ2zQ2xQ3pQ3IQ3uQ3vQ29Q34Q4HQ3wO3S4RQ29Q34Q4HQ3yO3Q3zQ3{Q3|Q3}Q3~O8p,2moO2S4SO4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PS4TQ1}Q2wQ4EQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4JQ1}Q2wQ4LQ35Q3HQ2zQ2xQ3pQ3Ig02F8S4UQ11p,2moO1Q2xQ3pO3p,2moO2S4VO4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001S4WQ1}Q2wg02GJS4XQ2yQ2zQ2|O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4GQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf3Q4JQ3@n10112O0002012012M12NS4YQ1fQ34Q2wf2Q1}Q2wQ3CQ3CQ4KQ38f3Q4IO2O2S4ZQ3GQ2zp,2moQ2xQ3pO4O2Q35Q3HQ2zQ2xQ3pQ3IQ3JQ11p,2moO1Q2xQ3pO3p,2moO2S4[O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ1}Q2wQ4QQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ4ZQ3oO2Q35Q3tQ2zQ2xQ3pQ3IQ3uQ3vQ4RQ3yQ3zQ3{Q3|Q3}Q3~O8p,2moO2S4\O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12PS4]Q1}Q2wQ4EQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4YQ1fQ34Q2wf2Q1}Q2wQ3CQ4Zg02HNS4^Q2zp,2moQ2xQ3pO4O2Q35Q3HQ2zQ2xQ3pQ3Ig02I_S4_Q11p,2moO1Q2xQ3pO3p,2moO2S4`O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001S4aQ1}Q2wg02JkS4bQ2yQ2zQ2|O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4QQ4TQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wg02L9Q33Q3DQ1Hf5Q3Zg02LVO1O3O2Q37Q3@n0100000020000Q3@n10112P0002002012M12NQ3@n10112Q0002002012[12NQ3@n10112\0002012012M12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12NS4cn0112T00016112612S12]12\12Q12PS4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001S4eQ1}Q2wg02MKS4fQ2yQ2zQ2|O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4QQ4]Q4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001S4gQ3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001Q10Q2wf5Q3Ln0112T00016112612S12O12L12Q12PS4hO3pB012KQ2nQ2pQ2qQ1HQ15Q2NQ17O1O1O2S4iQ2pQ1TQ2wQ1}Q2wQ3XQ3\Q1}Q2wQ3^Q3dQ1}Q2wQ3ef0Q2zQ2|O3Q41Q1}Q2wQ42f0Q2zQ2|O3Q47Q1}Q2wQ48f0Q2zQ2|O3Q4WQ1}Q2wQ4Xf0Q2zQ2|O3Q4aQ1}Q2wQ4bf0Q2zQ2|O3Q4eQ1}Q2wQ4ff0Q2zQ2|O3Q4gQ3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q4hO3pB012KQ2nQ2pp,5flagsQ2pQ1TQ2wQ1}Q2wQ3XQ3\Q1}Q2wQ3VQ3]f0O1O1Q3dQ1}Q2wQ3eQ4if0Q2|O3Q1}Q2wQ3iQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ3CQ3mQ3nf6p,2moQ3hO3S4jO2Q3sO2Q35Q3tf6f5Q3pQ40O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ42Q4if0Q2|O3Q1}Q2wQ3iQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ45Q35Q3tf6f5Q3pQ46O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ48Q4if0Q2|O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4GQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4JQ1}Q2wQ4LQ35Q3Hf6Q2xQ3pQ4OO4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ1}Q2wQ4QQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ4LQ35Q3tf6Q2xQ3pQ4SO4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PS4kQ1}Q2wQ4EQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4JQ1}Q2wQ4LQ35Q3Hf6Q2xQ3pQ4VO4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4XQ4if0Q2|O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4GQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4YQ1fQ34Q2wf2Q1}Q2wQ3CQ4ZQ3Gf6p,2moQ2xQ3pO4O2Q35Q3Hf6Q2xQ3pQ4[O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ1}Q2wQ4QQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ4ZQ4jO2Q35Q3tf6Q2xQ3pQ4\O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12PS4lQ1}Q2wQ4EQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4YQ1fQ34Q2wf2Q1}Q2wQ3CQ4ZQ4^f6p,2moQ2xQ3pO4O2Q35Q3Hf6Q2xQ3pQ4`O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4bQ4if0Q2|O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4QQ4kQ4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4fQ4if0Q2|O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4QQ4lQ4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q4hO3pB012KQ2nQ2pQ3MQ2pQ1TQ2wQ1}Q2wQ3VQ3Wf0O1O1Q3\Q1}Q2wQ3VQ3]p,5flagsO1O1S4mQ3dQ1}Q2wQ3eQ4ip,5flagsf0O3Q1}Q2wQ3iQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ3CQ3mQ3np,5flagsp,2moQ3hO3S4nO2Q3sO2Q35Q3tp,5flagsf5Q3pQ40O4Q1dQ36O1O2S4oQ3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ42Q4ip,5flagsf0O3Q1}Q2wQ3iQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ45Q35Q3tp,5flagsf5Q3pQ46O4Q1dQ36O1O2S4pQ3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ48Q4ip,5flagsf0O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4GQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4JQ1}Q2wQ4LQ35Q3Hp,5flagsQ2xQ3pQ4OO4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ1}Q2wQ4QQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ4LQ35Q3tp,5flagsQ2xQ3pQ4SO4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PS4qQ1}Q2wQ4EQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4JQ1}Q2wQ4LQ35Q3Hp,5flagsQ2xQ3pQ4VO4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4XQ4ip,5flagsf0O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4GQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4YQ1fQ34Q2wf2Q1}Q2wQ3CQ4ZQ3Gp,5flagsp,2moQ2xQ3pO4O2Q35Q3Hp,5flagsQ2xQ3pQ4[O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ1}Q2wQ4QQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ4ZQ4nO2Q35Q3tp,5flagsQ2xQ3pQ4\O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12PS4rQ1}Q2wQ4EQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q4YQ1fQ34Q2wf2Q1}Q2wQ3CQ4ZQ4^p,5flagsp,2moQ2xQ3pO4O2Q35Q3Hp,5flagsQ2xQ3pQ4`O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4bQ4ip,5flagsf0O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4QQ4qQ4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4fQ4ip,5flagsf0O3Q1}Q2wQ4<Q4>Q1}Q2wQ4?Q3bQ1}Q2wQ4AQ3\Q1}Q2wQ4CQ3bQ1}Q2wQ4QQ4rQ4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q4hO3pB012KQ2nQ2pp,4addrQ2pQ1TQ2wQ1}Q2wQ3VQ3WQ3MO1S4sO1S4tQ3\Q1}Q2wQ4mQ3dQ1}Q2wQ3eQ4ip,5flagsQ3MO3S4uQ1}Q2wQ3fQ3gp,2moO1Q11p,2moO1f0Q3hO4S4vQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ3CQ3kQ11p,2moO1Q3lf6Q3hf5O5S4wQ4nO2Q3sO2Q4oQ3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ42Q4ip,5flagsQ3MO3S4xQ1}Q2wQ4vQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ3CQ4wQ44O2Q4pQ3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ48Q4ip,5flagsQ3MO3S4yQ1}Q2wQ49Q14Q1WQ2rQ3hO2S4zO2S4{Q4=f0Q3hf5p,2moO4S4|Q1}Q2wQ3VQ49Q4zQ13O2O1S4}Q3bQ1}Q2wQ3VQ4@Q1NQ2rQ1JO2Q1>O2O1S4~Q3\Q1}Q2wQ3VQ4BQ1>Q2rO2O1S50Q3bQ1}Q2wQ3CQ4DQ3vf0Q3pO3S51Q4FQ3wf0Q3pO3O2S52Q10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf2Q37Q1}Q2wQ38f4Q29Q34Q39Q2pQ2pf8Q3pO4Q3<O3O2Q35Q3>f8Q3pQ3?Q11p,2moO1f8Q3pO3p,2moO4Q1dQ36O1O2Q3@n0100000020100n10112L0002002112M12NS53Q1}Q2wQ3CQ3DQ1Hf5f6O3S54Q38f2Q29Q34Q39Q2pQ2pf6Q3pO4S55Q3<O3S56O2O2S57Q35Q3Hp,5flagsf6Q3pQ3IQ3uQ3vQ3wQ29Q34Q55Q4MQ3yQ1FQ1Hf6O2S58Q1WQ58Q4NO2O3O3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ1}Q2wQ4DQ4Pf0Q3pO3S59Q10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ57Q35Q3tp,5flagsf6Q3pQ3IQ3uQ3vQ29Q34Q55Q3wO3S5:Q29Q34Q55Q3yO3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PS5;Q1}Q2wQ51Q10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q53Q1}Q2wQ57Q35Q3Hp,5flagsf6Q3pQ3IQ4UQ11p,2moO1f6Q3pO3p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4XQ4ip,5flagsQ3MO3S5<Q1}Q2wQ4{Q4|Q1}Q2wQ4}Q3bQ1}Q2wQ4~Q3\Q1}Q2wQ50Q3bQ1}Q2wQ52Q10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf3Q53Q3@n10112O0002012012M12NS5=Q1fQ34Q2wf2Q1}Q2wQ3CQ3CQ54Q38f3Q56O2O2S5>Q3Gp,5flagsp,2mof6Q3pO4O2Q35Q3Hp,5flagsf6Q3pQ3IQ3JQ11p,2moO1f6Q3pO3p,2moO2O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ1}Q2wQ59Q10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ5>Q4nO2Q35Q3tp,5flagsf6Q3pQ3IQ3uQ3vQ5:Q3yQ3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12PS5?Q1}Q2wQ51Q10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q5=Q1fQ34Q2wf2Q1}Q2wQ3CQ5>Q4^p,5flagsp,2mof6Q3pO4O2Q35Q3Hp,5flagsf6Q3pQ3IQ4_Q11p,2moO1f6Q3pO3p,2moO2O4Q1dQ36O1O2Q3@n0100000020100Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4bQ4ip,5flagsQ3MO3S5@Q1}Q2wQ4{Q4|Q1}Q2wQ4}Q3bQ1}Q2wQ4~Q3\Q1}Q2wQ50Q3bQ1}Q2wQ59Q5;Q4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ4fQ4ip,5flagsQ3MO3S5AQ1}Q2wQ4{Q4|Q1}Q2wQ4}Q3bQ1}Q2wQ4~Q3\Q1}Q2wQ50Q3bQ1}Q2wQ59Q5?Q4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q4hO3pB012KQ2nQ1Up,3lenQ1UQ1TQ2wQ1}Q2wQ4tQ3\Q1}Q2wQ4mQ3dQ1}Q2wQ4uQ1}Q2wQ3fQ3gp,2moO1Q11p,2moO1p,4addrQ22f0O1O4S5BQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ3CQ3kQ11p,2moO1Q3lp,4addrQ22f6O1f5O5S5CQ3np,5flagsp,2moQ22f6O1O3S5DO2Q38f3Q29Q34Q39Q2pQ2pf5Q2qQ1HQ22f6O1O2S5EO4S5FQ3<O3S5GO2O2Q35Q3tp,5flagsf5Q5EQ3IQ3uQ3vQ29Q34Q5FQ3wO3S5HQ3yQ3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ4xQ1}Q2wQ5BQ3bQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ3CQ5CQ38f2Q5GO2O2Q35Q3tp,5flagsf5Q5EQ3IQ3uQ3vQ5HQ29Q34Q5FQ3yO3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ4yQ1}Q2wQ49Q14Q1WQ1IQ22f0O1O2S5IO2S5JQ4=p,4addrQ22f0O1f5p,2moO4S5KQ1}Q2wQ3VQ49Q5IQ13O2O1S5LQ3bQ1}Q2wQ3VQ4@Q1OQ1>O2S5MO1S5NQ3\Q1}Q2wQ3VQ4BQ1>Q1IO2S5OO1S5PQ3bQ1}Q2wQ3CQ4DQ3vp,4addrQ2qQ1HQ22f0O1O2S5QO3S5RQ4FQ3wp,4addrQ5QO3O2S5SQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf2Q37Q1}Q2wQ38f4Q29Q34Q39Q2pQ2pp,4addrQ2qQ1HQ22f8O1O2S5TO4Q3<O3O2Q35Q3>p,4addrQ5TQ3?Q11p,2moO1p,4addrQ5TO3p,2moO4Q1dQ36O1O2Q3@n0100000020000n10112L0002002112M12NS5UQ1}Q2wQ3CQ3EQ38f2Q29Q34Q39Q2pQ2pp,4addrQ5EO4S5VQ3<O3S5WO2O2S5XQ35Q3Hp,5flagsp,4addrQ5EQ3IQ3uQ3vQ3wQ29Q34Q5VQ4MQ3yQ1IQ1WQ1IQ1FQ1HQ5EO2O2O3O3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ1}Q2wQ4DQ4Pp,4addrQ5QO3S5YQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ5XQ35Q3tp,5flagsp,4addrQ5EQ3IQ3uQ3vQ29Q34Q5VQ3wO3S5ZQ29Q34Q5VQ3yO3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PS5[Q1}Q2wQ5RQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q5UQ1}Q2wQ5XQ35Q3Hp,5flagsp,4addrQ5EQ3IQ4UQ11p,2moO1p,4addrQ5EO3p,2moO2O4Q1dQ36O1O2Q3@n0100000020000n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5JQ5KQ1}Q2wQ5LQ3bQ1}Q2wQ5NQ3\Q1}Q2wQ5PQ3bQ1}Q2wQ5SQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q1fQ34Q2wf3Q5UQ3@n10112O0002012012M12NS5\Q1fQ34Q2wf2Q1}Q2wQ3CQ3CQ3EQ38f3Q5WO2O2S5]Q3Gp,5flagsp,2mop,4addrQ5EO4O2Q35Q3Hp,5flagsp,4addrQ5EQ3IQ3JQ11p,2moO1p,4addrQ5EO3p,2moO2O4Q1dQ36O1O2Q3@n0100000020000Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ1}Q2wQ5YQ10Q2wf5Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ5]Q5DO2Q35Q3tp,5flagsp,4addrQ5EQ3IQ3uQ3vQ5ZQ3yQ3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12\12Q12PS5^Q1}Q2wQ5RQ10Q2wf5Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q5\Q1fQ34Q2wf2Q1}Q2wQ3CQ5]Q4^p,5flagsp,2mop,4addrQ5EO4O2Q35Q3Hp,5flagsp,4addrQ5EQ3IQ4_Q11p,2moO1p,4addrQ5EO3p,2moO2O4Q1dQ36O1O2Q3@n0100000020000Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12Nn0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5@Q1}Q2wQ5JQ5KQ1}Q2wQ5LQ3bQ1}Q2wQ5NQ3\Q1}Q2wQ5PQ3bQ1}Q2wQ5YQ5[Q4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5JQ5KQ1}Q2wQ5LQ3bQ1}Q2wQ5NQ3\Q1}Q2wQ5PQ3bQ1}Q2wQ5YQ5^Q4dn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q4hO3i2^1zpB012^g02NSp,5flagsQ4ip,5HcoreO3Q1\Q1TQ1}Q4uQ3TO3S5_Q1\Q1TQ1}Q4xQ3TO3S5`Q1\Q1TQ1}Q48Q3Mp,5flagsQ3MO3Q1~O3S5aQ1\Q1TQ1}Q4yQ3TO3S5bQ1TQ1}Q5<Q1~O3S5cO2S5dO2S5eO2S5fO2Q1\Q5_Q5fQ1TQ2wQ1}Q2wQ4tQ3Yf6Q3ZQ3[O1p,2moQ1dQ36O1O4S5gQ1}Q2wQ4mQ3_Q3`Q2wQ3aQ3bQ3Yf6Q3ZQ3cO1p,2moQ1dQ36O1O4n10112Y00021012Z00Q1}Q2wQ4uQ1}Q2wQ3fQ3gp,2moO1Q11p,2moO1p,4addrQ22p,3lenO1O4S5hQ3bQ10Q2wf6Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ3CQ3kQ11p,2moO1Q3lp,4addrQ22p,3lenO1f5O5S5iQ3np,5flagsp,2moQ22p,3lenO1O3S5jO2Q38f3Q29Q34Q39Q2pQ2pf5Q3:O4S5kQ3<O3S5lO2O2Q35Q3tp,5flagsf5Q3:Q3IQ3uQ3vQ29Q34Q5kQ3wO3S5mQ3yQ3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12NS5nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ4xQ1}Q2wQ5hQ3bQ10Q2wf6Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ3CQ5iQ38f2Q5lO2O2Q35Q3tp,5flagsf5Q3:Q3IQ3uQ3vQ5mQ29Q34Q5kQ3yO3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12NS5on0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ4yQ1}Q2wQ49Q14Q1WQ1IQ22p,3lenO1O2S5pO2S5qQ4=p,4addrQ22p,3lenO1f6p,2moO4S5rQ1}Q2wQ3VQ49Q5pQ13O2S5sO1S5tQ3bQ1}Q2wQ5NQ5gQ1}Q2wQ5PQ3bQ1}Q2wQ3CQ4DQ3vp,4addrQ3:O3S5uQ4FQ3wp,4addrQ3:O3S5vO2S5wQ10Q2wf6Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3AQ1}Q2wQ3CQ3EQ38f2Q3=O2O2S5xQ35Q3Hp,5flagsp,4addrQ3:Q3IQ3uQ3vQ3wQ29Q34Q3;Q4MQ3yQ1IQ1WQ1IQ1FQ1HQ3:O2O2O3O3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12NS5yn0112T00016112612S12]12L12Q12PQ1}Q2wQ4DQ4Pp,4addrQ3:O3S5zQ10Q2wf6Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q43Q1}Q2wQ5xQ35Q3tp,5flagsp,4addrQ3:Q3IQ3uQ3vQ29Q34Q3;Q3wO3S5{Q29Q34Q3;Q3yO3Q3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12NS5|n0112T00016112612S12]12L12Q12PS5}Q1}Q2wQ5uQ10Q2wf6Q1fQ30Q2wf4Q1fQ34Q2wf3Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3AQ1}Q2wQ5xQ35Q3Hp,5flagsp,4addrQ3:Q3IQ4UQ11p,2moO1p,4addrQ3:O3p,2moO2O4Q1dQ36O1O2Q3@n0100000020000n0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112]0002012012M12NQ3@n10112S0002012012M12NS5~n0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5qQ5rQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ5gQ1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wf6Q1fQ30Q2wf4Q1fQ31Q2wf1Q3KQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12NS60n0112T00016112612S12O12L12Q12PQ1}Q2wQ5zQ10Q2wf6Q1fQ30Q2wf4Q1fQ34Q2wf2Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3jQ1}Q2wQ3CQ3FQ5jO2Q35Q3tp,5flagsp,4addrQ3:Q3IQ3uQ3vQ5{Q3yQ3zQ3{Q3|Q3}Q3~O8p,2moO2O4Q1dQ36O1O2Q3@n0100000020100n0100000020001Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112\0002012012M12NQ3@n10112S0002012012M12NS61n0112T00016112612S12O12\12Q12PS62Q1}Q2wQ5uQ10Q2wf6Q1fQ30Q2wf4Q1fQ31Q2wf1Q1fQ32Q2wf0Q1}Q2wQ33Q3BQ1fQ34Q2wf2Q1}Q2wQ3CQ3FQ4^p,5flagsp,2mop,4addrQ3:O4O2Q35Q3Hp,5flagsp,4addrQ3:Q3IQ4_Q11p,2moO1p,4addrQ3:O3p,2moO2O4Q1dQ36O1O2Q3@n0100000020000Q3@n10112L0002012012M12Nn0100000020101Q3@n10112P0002012012M12NQ3@n10112Q0002012012[12NQ3@n10112S0002012012M12NS63n0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5@Q1}Q2wQ5qQ5rQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ5gQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ5}Q10Q2wf6Q4cn0112T00016112612S12]12\12Q12PS64n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5qQ5rQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ5gQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ62Q64n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q10Q2wf6Q3Ln0112T00016112612S12O12L12Q12PO3f0Q5_Q5fQ1\Q5`Q5eQ1TQ2wQ1}Q2wQ4tQ3Yf:Q3ZQ3[O1p,2moQ1dQ36O1O4S65Q1}Q2wQ4mQ3_Q3`Q2wQ3aQ3bQ3Yf:Q3ZQ3cO1p,2moQ1dQ36O1O4n10112Y00021012Z00Q1}Q2wQ4uQ1}Q2wQ5hQ3bQ10Q2wf:Q5nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ4xQ1}Q2wQ5hQ3bQ10Q2wf:Q5on0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ4yQ1}Q2wQ5qQ4=p,4addrQ22p,3lenO1f:p,2moO4S66Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ65Q1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wf:Q5yn0112T00016112612S12]12L12Q12PQ1}Q2wQ5zQ10Q2wf:Q5|n0112T00016112612S12]12L12Q12PS67Q1}Q2wQ5uQ10Q2wf:Q5~n0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5qQ66Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ65Q1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wf:Q60n0112T00016112612S12O12L12Q12PQ1}Q2wQ5zQ10Q2wf:Q61n0112T00016112612S12O12\12Q12PS68Q1}Q2wQ5uQ10Q2wf:Q63n0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5@Q1}Q2wQ5qQ66Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ65Q1}Q2wQ5PQ3bQ1}Q2wQ5zQ67Q10Q2wf:Q4cn0112T00016112612S12]12\12Q12PS69n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5qQ66Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ65Q1}Q2wQ5PQ3bQ1}Q2wQ5zQ68Q69n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q10Q2wf:Q3Ln0112T00016112612S12O12L12Q12PO3f0Q5`Q5eQ1\Q5aQ5dQ1TQ2wQ1}Q2wQ4tQ3Yf>Q3ZQ3[O1p,2moQ1dQ36O1O4S6:Q1}Q2wQ4mQ3_Q3`Q2wQ3aQ3bQ3Yf>Q3ZQ3cO1p,2moQ1dQ36O1O4n10112Y00021012Z00Q1}Q2wQ4uQ1}Q2wQ5hQ3bQ10Q2wf>Q5nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ4xQ1}Q2wQ5hQ3bQ10Q2wf>Q5on0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ4yQ1}Q2wQ5qQ4=p,4addrQ22p,3lenO1f>p,2moO4S6;Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6:Q1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wf>Q5yn0112T00016112612S12]12L12Q12PQ1}Q2wQ5zQ10Q2wf>Q5|n0112T00016112612S12]12L12Q12PS6<Q1}Q2wQ5uQ10Q2wf>Q5~n0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5qQ6;Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6:Q1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wf>Q60n0112T00016112612S12O12L12Q12PQ1}Q2wQ5zQ10Q2wf>Q61n0112T00016112612S12O12\12Q12PS6=Q1}Q2wQ5uQ10Q2wf>Q63n0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5@Q1}Q2wQ5qQ6;Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6:Q1}Q2wQ5PQ3bQ1}Q2wQ5zQ6<Q10Q2wf>Q4cn0112T00016112612S12]12\12Q12PS6>n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5qQ6;Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6:Q1}Q2wQ5PQ3bQ1}Q2wQ5zQ6=Q6>n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q10Q2wf>Q3Ln0112T00016112612S12O12L12Q12PO3f0Q5aQ5dQ1\Q5bQ5cQ1TQ2wQ1}Q2wQ4tQ3YfBQ3ZQ3[O1p,2moQ1dQ36O1O4S6?Q1}Q2wQ4mQ3_Q3`Q2wQ3aQ3bQ3YfBQ3ZQ3cO1p,2moQ1dQ36O1O4n10112Y00021012Z00Q1}Q2wQ4uQ1}Q2wQ5hQ3bQ10Q2wfBQ5nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ4xQ1}Q2wQ5hQ3bQ10Q2wfBQ5on0112T00016112612S12]12L12Q12Pn0100000020001Q1}Q2wQ4yQ1}Q2wQ5qQ4=p,4addrQ22p,3lenO1fBp,2moO4S6@Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6?Q1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfBQ5yn0112T00016112612S12]12L12Q12PQ1}Q2wQ5zQ10Q2wfBQ5|n0112T00016112612S12]12L12Q12PS6AQ1}Q2wQ5uQ10Q2wfBQ5~n0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5qQ6@Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6?Q1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfBQ60n0112T00016112612S12O12L12Q12PQ1}Q2wQ5zQ10Q2wfBQ61n0112T00016112612S12O12\12Q12PS6BQ1}Q2wQ5uQ10Q2wfBQ63n0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5@Q1}Q2wQ5qQ6@Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6?Q1}Q2wQ5PQ3bQ1}Q2wQ5zQ6AQ10Q2wfBQ4cn0112T00016112612S12]12\12Q12PS6Cn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5qQ6@Q1}Q2wQ5tQ3bQ1}Q2wQ5NQ6?Q1}Q2wQ5PQ3bQ1}Q2wQ5zQ6BQ6Cn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q10Q2wfBQ3Ln0112T00016112612S12O12L12Q12PO3f0Q5bQ5cQ2nQ1}Q3TQ1}Q1TQ2wQ1}Q2wQ4tQ3YfFQ3ZQ3[O1p,2moQ1dQ36O1O4S6DQ1}Q2wQ4mQ3_Q3`Q2wQ3aQ3bQ3YfFQ3ZQ3cO1p,2moQ1dQ36O1O4n10112Y00021012Z00S6EQ1}Q2wf0Q1}Q2wQ5hQ3bQ10Q2wfFQ5nn0112T00016112612S12O12\12Q12Pn0100000020001Q1}Q2wQ4xQ1}Q2wQ5hQ3bQ10Q2wfFQ5on0112T00016112612S12]12L12Q12Pn0100000020001S6FQ1}Q2wQ4yQ1}Q2wQ5qQ4=p,4addrQ22p,3lenO1fFp,2moO4S6GQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6DQ1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfFQ5yn0112T00016112612S12]12L12Q12PQ1}Q2wQ5zQ10Q2wfFQ5|n0112T00016112612S12]12L12Q12PS6HQ1}Q2wQ5uQ10Q2wfFQ5~n0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5qQ6GQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6DQ1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfFQ60n0112T00016112612S12O12L12Q12PS6IQ1}Q2wQ5zQ10Q2wfFQ61n0112T00016112612S12O12\12Q12PS6JQ1}Q2wQ5uQ10Q2wfFQ63n0112T00016112612S12O12L12Q12PS6KQ3bn0100000020100n0100000020101n0100000020101S6Ln0100000020001S6Mn0100000020001S6Nn0100000020001n0100000020001S6OQ1}Q2wQ5@Q1}Q2wQ5qQ6GQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6DQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ6HQ10Q2wfFQ4cn0112T00016112612S12]12\12Q12PS6Pn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5qQ6GQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6DQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ6JQ6Pn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101S6Qn0100000020101n0100000020101n0100000020001n0100000020001Q10Q2wfFQ3Ln0112T00016112612S12O12L12Q12PS6RO3pB012KQ2nQ1}Q3TQ1}Q1TQ2wQ1}Q2wQ4tQ6DQ1}Q2wQ4mQ6EQ1}Q2wf0Q6FQ6Qn0100000020101n0100000020001n0100000020001Q6RO3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wQ3Vf0O1Q6DQ1}Q2wQ4mQ6EQ6Qn0100000020001n0100000020001Q6RO3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wQ3VQ1~O1Q6DQ1}Q2wQ3Vf0O1Q6EQ6Qn0100000020001n0100000020001Q6RO3pB012KQ24p,4addrO1Q26Q2nQ1}Q3TQ1}Q1TQ2wQ1}Q2wf0Q1}Q2wQ5qQ4=p,4addrQ22p,3lenO1fGp,2moO4S6SQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ3YfGQ3ZQ3[O1p,2moQ1dQ36O1O4S6TQ1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfGQ5yn0112T00016112612S12]12L12Q12PQ1}Q2wQ5zQ10Q2wfGQ5|n0112T00016112612S12]12L12Q12PS6UQ1}Q2wQ5uQ10Q2wfGQ5~n0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5qQ6SQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6TQ1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfGQ60n0112T00016112612S12O12L12Q12PS6VQ1}Q2wQ5zQ10Q2wfGQ61n0112T00016112612S12O12\12Q12PS6WQ1}Q2wQ5uQ10Q2wfGQ63n0112T00016112612S12O12L12Q12PS6XQ3bn0100000020100n0100000020101n0100000020101S6Yn0100000020001S6Zn0100000020001S6[n0100000020001S6\n0100000020001S6]Q1}Q2wQ5@Q1}Q2wQ5qQ6SQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6TQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ6UQ10Q2wfGQ4cn0112T00016112612S12]12\12Q12PS6^n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5qQ6SQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6TQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ6WQ6^n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101S6_n0100000020101n0100000020101Q10Q2wfGQ3Ln0112T00016112612S12O12L12Q12PS6`O3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wf0Q6]Q6_n0100000020101Q6`O3pB012KQ2nQ1}Q3TQ1}Q1TQ2wQ1}Q2wf0Q6SQ6\n0100000020001Q6`O3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wQ3Vf0O1Q3bQ6[n0100000020001Q6`O3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wQ3Vf0O1Q6TQ6Zn0100000020001Q6`O3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wQ3Vf0O1Q3bQ6Yn0100000020001Q6`O3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wQ3Cf0Q5vO2Q6VQ1}Q2wQ5zQ6WQ1}Q2wf0Q6XQ3bn0100000020100n0100000020101n0100000020101Q6`O3pB012KQ2nQ1}Q1~Q1}Q1TQ2wQ1}Q2wQ3CQ1~f0O2Q6VQ1}Q2wQ5zQ6WQ6Xn0100000020101n0100000020101Q6`O3pB012KQ1|Q2wQ6RO2Q1TQ2wQ1}Q2wQ3CQ1~Q1~O2Q6IQ1}Q2wQ5zQ6JQ6Kn0100000020101n0100000020101Q6RO3eQ5vp,3HmcO6Q5up,3HrfO6Q1TQ2wQ1}Q2wQ3VQ1~O1Q3bQ6Ln0100000020001Q6RO3eQ5Og01Q5S6aQ1TQ1}Q5OQ1~O3S6bQ12Q1>Q1IO2S6cpB1000Q6cQ6bpB1000g02P>Q1>Q1IO2p,4HposO4O6Q1TQ2wQ1}Q2wQ3VQ1~O1Q6DQ6Mn0100000020001Q6RO3eQ5MQ6aQ1TQ1}Q5MQ1~O3S6dQ1TQ1UQ1OQ1>O3S6epB1000Q6eQ6dpB1000g02P^Q1OQ1>O2p,3HalO4O6Q1TQ2wQ1}Q2wQ3VQ1~O1Q3bQ6Nn0100000020001Q6RO3eQ5sQ6aQ1TQ1}Q5sQ1~O3S6fQ1?Q5pQ13O2S6gpB1000Q6gQ6fpB1000g02Q>Q5pQ13O2p,4HtopO4O6Q5qQ6aQ1TQ1}Q5qQ3TO3S6hQ12Q5pQ14O2S6ipB1000Q6iQ6hpB1000g02Q^Q14Q5pO2Q1=Q1AQ1DQ1EQ1KQ1QQ1RQ1ZQ1[Q1]Q1^Q1_Q1`Q1aQ1bQ1cQ1YQ1UQ1OQ1UQ1\Q1LQ25Q12Q5pQ1@O2f:Q1LQ25f;f1O1Q28p-0p-0Q1UQ1UQ1UQ1UQ1UQ1UQ29Q1eQ2:Q2;Q1UQ2CQ2;Q1UQ2DQ2FO3O3Q2GO2S6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ29Q1eQ6jQ1dQ1eO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1fQ1eO1Q2IQ1UQ2IQ1UQ2IQ1UQ2Kf3Q2JQ1UO1O4f2Q2LO4f1Q2IQ1UQ2IQ1UQ2Mf6Q2JQ1UO1O4f6Q2JQ1UO1O4O4Q1iQ1UO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2UQ1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2SQ2PQ1uO4Q1vO7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2UQ1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1tQ1UQ2NQ19O1O2S6kQ2PQ1rO4Q1vO7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2TQ1sQ1rO4Q1vO7Q1xQ1mO1Q2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2TQ1sQ2SO4Q1vO7Q3QO7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1rQ1sQ2TO4Q1vO7Q1xQ1mO1Q2WQ1kQ1UO1Q1lQ1mQ1mQ1nQ2YQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2SQ1sQ2TO4Q1vO7O7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2[Q1kQ1UO1Q1lQ1mQ1mQ1nQ2UO6Q1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ1uQ2PQ2\Q1UQ2]Q1UQ2TQ6kO3Q2SO3O4Q1vO7O8Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ2cQ1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2\Q1UQ1uQ3PO3S6lQ1yQ2aO4Q1vO7Q1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1wQ1xQ1mO1Q1jQ1kQ1UO1Q1lQ1mQ1mQ1nQ1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ2SQ2PQ1rO4Q1vO7Q1xQ1mO1Q1oQ1kQ1UO1Q1lQ1mQ1mQ1nQ1pQ1UQ6lQ1sQ2bO4Q1vO7O8O8O8O8O8O8O8O8O8Q1{Q20pB2121pB2122pB2123pB0124pB012@pB012ApB012BpB012CpB012DpB012FpB012Gp-0p-0Q1UQ1UQ1UQ1UQ1UQ1UQ1TQ1Uf4Q1>O3Q1TQ1Uf3f1O3pB1000Q2fQ1TQ1Uf7Q1>O3pB1000Q12f6Q1>O2Q1\Q12f7f5O2f9O2pB1000Q12Q1>f7O2S6mQ1\f;Q12f6f8O2O2pB1000Q2gQ2hpB1000Q1TQ1Uf5Q1WQ1Xf9f:O2f7O2O3pB1000Q12f8Q1@O2Q1?Q1Wf6f7O2f9O2Q6mQ2kQ12Q2jQ1@O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB112@pB112ApB112BpB112CpB112DpB112FpB112Gf0Q2lQ2mf7Q1JQ13f6Q22p,3lenO1Q1If8f9f:f;f<fUp,4Htopp,4Hposp,3HalOApB2125pB212=pB012IpB012Jf1f0O2n2001000000121000000pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?Q6ieO4O6Q1TQ2wQ6OQ6RO3eQ5<f1O6Q4yf2O6i2_3HarpB212_Q1TQ2wQ1}Q2wQ3VQ1~O1Q3YfEQ3ZQ3[O1p,2moQ1dQ36O1O4S6nQ1}Q2wQ3VQ1~O1Q3_Q3`Q2wQ3aQ3bQ3YfEQ3ZQ3cO1p,2moQ1dQ36O1O4n10112Y00021012Z00Q1}Q2wQ4yQ1}Q2wQ5qQ4=p,4addrQ22p,3lenO1fEp,2moO4S6oQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6nQ1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfEQ5yn0112T00016112612S12]12L12Q12PQ1}Q2wQ5zQ10Q2wfEQ5|n0112T00016112612S12]12L12Q12PS6pQ1}Q2wQ5uQ10Q2wfEQ5~n0112T00016112612S12]12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5<Q1}Q2wQ5qQ6oQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6nQ1}Q2wQ5PQ3bQ1}Q2wQ5wQ10Q2wfEQ60n0112T00016112612S12O12L12Q12PQ1}Q2wQ5zQ10Q2wfEQ61n0112T00016112612S12O12\12Q12PS6qQ1}Q2wQ5uQ10Q2wfEQ63n0112T00016112612S12O12L12Q12PQ3bn0100000020100n0100000020101n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5@Q1}Q2wQ5qQ6oQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6nQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ6pQ10Q2wfEQ4cn0112T00016112612S12]12\12Q12PS6rn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1}Q2wQ5AQ1}Q2wQ5qQ6oQ1}Q2wQ5tQ3bQ1}Q2wQ5NQ6nQ1}Q2wQ5PQ3bQ1}Q2wQ5zQ6qQ6rn0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q3bn0100000020100n0100000020101n0100000020101n0100000020101n0100000020001n0100000020001Q10Q2wfEQ3Ln0112T00016112612S12O12L12Q12PO3eQ3]p,5flagsO1g02R>p,5flagsQ15Q16Q2NQ16Q2`O1O1O1O1S6sp,5HcoreQ1|Q1}g02SmQ6sQ15Q2^O1O2O2O4O6Q4sg02TNO6Q4xf9O6Q4uf=O6i2`2G5pB012`i2a2G4pB012af1f0O2n2001000010121000000pB012<i2b2G3pB012bf1f0O2n2011000010121000000pB012<i2c2G2pB012cf1f0O2n2011000010121000000pB012<i2d2G1pB012df1f0O2n2011000010121000000i2e1apB212eQ2vf1O6Q2xp,2H0O6Q2|p,2H5O6Q2zp,2H3O6Q2yp,2H2O6Q3Sf0O6i2f2E1pB212fQ1TQ2wQ2}Q10Q2wf3Q3Ln0112T00016112612S12O12L12Q12PO3eg01?kg01EIp,4segsp,2msQ2qQ1HQ15Q16Q2NQ2NQ2NQ2NQ2`O1O1O1O1O1O1O2S6tO3f3p,2moO3g02V>p,4segsp,2msQ6tp,2mof3g02WdO6O6pB212Wi2g5Hlen'pB212gi2h3HcvpB212hpB012To").
Qed.

Lemma fixedrw_grant_spec :
  mmap_fixed_rw_budget_ok flags mo addr (Z_to_bv 64 (page_round_up_Z len)) = true ->
  syscall_spec (sys_input segs ms (Z_to_bv 64 222)) mo
    (Ok (mkEffectU addr [] [(addr, Z_to_bv 64 (page_round_up_Z len))] [] [] [])
        (with_mmap_replacement flags addr (Z_to_bv 64 (page_round_up_Z len))
           (with_vmmaps (mmap_fixed_rw_next (m_vmmaps mo) addr (Z_to_bv 64 (page_round_up_Z len))) mo)) []).
Proof using Hcore H0 Hal Hpos H1 Hlen H2 H3 H5 Htop Hrf Hmc.
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p'2g004IS10g00=:S11g01c]p,5flagsp,2mop,4addrg00AAS12g000SS13g0011S14Q14Q14Q14Q14Q14g001VS15O1O1O1S16O1O1O1O1S17g019ep,3lenO1O2S18O4S19g00AgS1:O3g01<0S1;g01<mS1<g002;S1=Q1=g00U>S1>g01=kS1?O1g00:nQ10g01>aS1@g01?kS1Af4f3f2O3g01A8S1Bf1f0O2O3g01BBS1Cf5f3g01C=S1DQ1<f4f2f1O4O3pB1000S1EQ1Cf4f2Q1DQ1<f3f1f0O4O3Q10Q1@Q1Af5f4f3O3Q1Bf2f1O2O3S1FpB1000Q1FQ1Cf6f4Q1DQ1<f5f3f2O4O3pB1000g01D5f4f3f2f1f0O5f1n2001000000120000000i203evspB0120i212m'pB0121i221mpB0122i233effpB0123i241ipB0124Q1;Q1<Q1=Q1=Q1>Q1?O1Q1EpB1120pB1121pB1122pB1123pB1124f0g01EIp,4segsp,2msQ12Q17g00IaQ14g00\6S1GQ1GQ1GQ1GQ14Q1GQ15O1O1O1O1O1O1O1O1O2O3S1Hg01F?p,4addrg00T^S1Ig00?1S1Jg0000S1KQ17O1S1LQ1>Q1KQ13Q16O1O1O1O2O1g00OjQ1JQ1LQ1LO2S1Mg01G=Q1LQ1Lp,4addrQ18O4Q1IQ1MO1S1NO3S1OQ1NQ1Ig01G]O1Q1IQ1JQ1Lg01HUO2O1O6S1Pp,2mog01dip,5flagsp,4addrQ18g01f3g01fmg007;p,2moO1p,4addrQ18O3p,2moO2O4S1QQ1IQ1?O1g00i^S1RQ1@Q11Q1@g01K_g01Lgp,4addrO2S1Sg01MgS1TQ11Q1@g01O1S1UQ1Ug01c0Q17p,4addrp,4addrO3S1Vg01OOQ1OQ1OO2S1WO2Q19O2Q1BQ1QQ1IQ1?O1O2S1XQ1Tn0100000020000S1Yn0100000020001S1ZQ1@Q10Q1@f0Q1XO3i251cpB0125Q1RQ11g01PUQ11Q10Q1@Q11Q1@f0Q1TQ1Yn0100000020001Q1XO3i261bpB0126Q1RQ11Q1:Q11Q10Q1@Q11Q1@Q1UQ1Uf0Q1WO2Q19O2Q1XQ1Tn0100000020000Q1XO3pB0126Q1RQ11Q1:Q11Q10Q1@Q11Q1@Q1UQ1UQ1:f0O2Q19O2Q1XQ1Tn0100000020000Q1XO3pB0126Q1RQ11Q1:Q11Q10Q1@Q11Q1@Q1UQ1UQ1:Q1:O2f0O2Q1XQ1Tn0100000020000Q1XO3pB0126g00d^S1[Q1@Q1XO2Q19f1O6Q1Wg01Q5Q10Q11Q1WQ1:O3S1\Q10Q1>Q1MO1S1]Q1OQ1OO3S1^pB1000Q1^Q1\pB1000g01QPQ1OQ1OO2Q1[Q1]Q1OO2O4O6Q1Vg02Y\Q17p,4addrO2O6Q1Sg02[Cp,2mop,4addrp,3lenp,4Hlenp,4HtopO5O6Q10Q1@Q1ZQ1XO3eQ1AQ1HQ1Pp,2moO3g02]>Q1PO1O6O6i271HpB2127i284HbudpB0128o").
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
  spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 222)) mo e.
Proof using Hcore H0 Hal Hpos H1 Hlen H2 H3 H5 Htop Hrf Hmc.
  intros e Hbud Er.
  eapply (spurious_of_witness _ _ _ _ _ _ (family_off_fo segs ms (Z_to_bv 64 222) 222 Z_to_bv_222_no in_alloc_mmap)).
  - rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) _ Z_to_bv_222_no). exact Er.
  - exact (fixedrw_grant_spec Hbud).
  - cbn [eff_ret]. rewrite (refusal_b_mmap_fo segs ms mo (Z_to_bv 64 222) addr Z_to_bv_222_no).
    exact (fixed_errno_false mo addr len Hlen Htop).
Qed.

Lemma fixedrw_grant_ns :
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms (Z_to_bv 64 222)) mo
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
