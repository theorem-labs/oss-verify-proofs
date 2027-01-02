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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  PropExec MmapSim AllocSim ShapeAlg AgentLib RefNodes AsanCeil NodesFO.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_NodesAmmFO () := "I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC4ELinuxProcessSemantics?LinuxProcessSem5State9page_sizeC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;linux_placeC4ELinuxProcessSemantics?LinuxProcessSem5State8m_vmmapsC4ELinuxProcessSemantics?LinuxProcessSem5State6kb_thpC4ELinuxProcessSemantics?LinuxProcessSem5State8m_kernelC5ELinuxProcessSemantics?LinuxProcessSem6Checks9PlacementFlinux_place_admissibleI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z3addC4ELinuxProcessSemantics?LinuxProcessSem5State9alloc_topI47Corelib4Init9Datatypes4bool00C4ELinuxProcessSemantics?LinuxProcessSem5State;region_freeC47Corelib4Init9Datatypes3appI47Corelib4Init9Datatypes4prod00C4ELinuxProcessSemantics?LinuxProcessSem5State;vm_reservedC4ELinuxProcessSemantics?LinuxProcessSem5State7vm_mapsC45stdpp9bitvector;definitions7Z_to_bvK47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8RefNodes?grant_ok_na_pinC4ELinuxProcessSemantics?LinuxProcessSem5State>alloc_top_roomC4ELinuxProcessSemantics?LinuxProcessSem5State>stack_max_sizeC4ELinuxProcessSemantics?LinuxProcessSem5State:two_pow_64C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8AgentLib7u64_litC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega7EnvRing5PExpr01K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr07K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C45stdpp9bitvector;definitions;bv_unsignedC5ELinuxProcessSemantics?LinuxProcessSem6Checks9Placement>linux_place_isC5ELinuxProcessSemantics?LinuxProcessSem6Checks9PlacementBlinux_place_is_iffC47Corelib4Init5Logic8eq_ind_rI47Corelib4Init5Logic2ex00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBtask_unmapped_baseC4ELinuxProcessSemantics?LinuxProcessSem5State8mmap_topC47Corelib4Init5Logic6eq_indC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegK46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8RefNodes=u64_roundtripK47Corelib4Init5Logic2ex01I47Corelib4Init5Logic2or00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap8gap_fitsC46Stdlib6ZArith:ZArith_dec;Z_lt_le_decI47Corelib4Init6Specif7sumbool00K47Corelib4Init5Logic2or01K47Corelib4Init5Logic3and01K47Corelib4Init5Logic2or02C5ELinuxProcessSemantics?LinuxProcessSem6Checks9PlacementBlinux_place_existsC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO<pin_of_placeC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics6ms_gprC4ELinuxProcessSemantics?LinuxProcessSem5State?page_round_up_ZC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapHmmap_noreserve_backed_okI4ELinuxProcessSemantics?LinuxProcessSem5State<SyscallInput00I4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect00I4ELinuxProcessSemantics?LinuxProcessSem5State5event00I6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result00C5ELinuxProcessSemantics?LinuxProcessSem6Checks?ExecutableSpecs=check_syscallK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result01C4ELinuxProcessSemantics?LinuxProcessSem5Specs<syscall_specK4ELinuxProcessSemantics?LinuxProcessSem5Monad7outcome01C5ELinuxProcessSemantics?LinuxProcessSem6Checks?ExecutableSpecsDcheck_syscall_ok_iffC4ELinuxProcessSemantics?LinuxProcessSem3Run9sys_inputK4ELinuxProcessSemantics?LinuxProcessSem5State=SyscallEffect01K47Corelib4Init9Datatypes4prod01I4ELinuxProcessSemantics?LinuxProcessSem5State7MemCopy00I47Corelib4Init9Datatypes3nat00C6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapAwith_mmap_backingC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS7MmapSim:mmap_modelC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<errno_ret_inC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4Mmap;mmap_errnosK6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude<check_result02C47Corelib4Init9Datatypes4andbC6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude:listNN_eqbK47Corelib4Init9Datatypes4bool02C47Corelib4Init5Logic5proj2C6ELinuxProcessSemantics?LinuxProcessSem6Checks3Sys7Prelude=listNN_eqb_eqC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO?pin_errno_falseC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO6Anon349pru34_posC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO6Anon348pru34_alC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO6Anon34<mmap34_checkC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapGmmap_fixed_rw_budget_okC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapEwith_mmap_replacementC4ELinuxProcessSemantics?LinuxProcessSem5State;with_vmmapsC6ELinuxProcessSemantics?LinuxProcessSem3Sys2Mm4MmapBmmap_fixed_rw_nextC4ELinuxProcessSemantics5Riscv7Prelude6bv_eqbC99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8PropExec;bv_eqb_reflC:9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFOAfixed_errno_falseC;9OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib:NodesAmmFO:NodesAmmFO7FixedRW=fixedrw_check".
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
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p%2p'2g0000g000Sg0011S10Q10Q10Q10Q10Q10g001VS11O1O1S12O1S13O1O1O1S14O1S15O1S16g002;g0031S17Q17g003OS18g003kS19f1O2g004IS1:Q17g004cS1;f2g005CS1<O2Q19O3g006;S1=g007;S1>f4O1g0082S1?g008gS1@f4O1O1f5f3f2O5g009^Q1>f5O1Q1?Q1@f5O1O1f6f4f3f2f1f0O8g00:nS1AQ1:Q17Q1;f3Q1<O2Q19O3Q1AQ18Q19f3O2Q1Ag00;IS1Bg00;eS1Cf3f4O2g00<BS1DQ1>f5O1O1O2Q1:g00=:S1Eg00=ZS1Fg00>TS1Gg00?1Q16Q16O2S1Hg00?QS1IQ1>f5O1O1g00@KS1JQ1>f5O1O1O3g00AAS1KQ15f3O2Q1KQ15f4O2S1LO3g00AgS1MO3O2O2O2Q1AQ1:Q17Q1;f4Q1<O2Q19O3Q1AQ18Q19f4O2Q1AQ1BQ1Cf4f5O2Q1DQ1>f6O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f6O1O1Q1JQ1>f6O1O1O3Q1LQ1KQ15f5O2S1NO3Q1MO3O2O2Q1:Q1Eg00BGS1Of8f7Q1Nf6O4Q1MO3f0Q1:Q17Q1;f6Q1<O2Q19O3Q1AQ18Q19f7O2Q1AQ1BQ1Cf7f8O2Q1DQ1>f9O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f9O1O1Q1JQ1>f9O1O1O3Q1KQ15f7O2Q1KQ15f8O2S1PO3Q1MO3O2O2Q1AQ18Q19f8O2S1QQ1AQ1BQ1Cf8f9O2Q1DQ1>f:O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f:O1O1Q1JQ1>f:O1O1O3Q1PQ1KQ15f9O2S1RO3Q1MO3O2Q1:Q1EQ1Of<f;Q1Rf:O4Q1MO3f0Q18Q19f:O2Q1AQ1BQ1Cf;f<O2S1SQ1DQ1>f=O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f=O1O1Q1JQ1>f=O1O1O3Q1KQ15f;O2Q1KQ15f<O2S1TO3Q1MO3O2Q1AQ1BQ1Cf<f=O2Q1DQ1>f>O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>f>O1O1Q1JQ1>f>O1O1O3Q1TQ1KQ15f=O2S1UO3Q1MO3Q1:Q1EQ1Of@f?Q1Uf>O4Q1MO3f0Q1BQ1Cf>f?O2Q1DQ1>f@O1O1O2Q1:Q1EQ1FQ1GQ1HQ1IQ1>fAO1O1Q1JQ1>fAO1O1O3Q1KQ15f?O2Q1KQ15f@O2O3Q1MO3g00D8Q1>fBO1O1Q18Q1CQ1DQ1>fBO1O1g00E5O2g00F2O2g00FkfAg00HTS1VfBQ1<O2Q1BQ19fBO2Q1BQ19Q1<O2S1WQ1BQ19Q1;fDQ1<O2O2pB1000pB1000g00IEg00ImS1XQ10Q11O1O1S1YQ1XQ14O1S1ZO2Q18Q19Q1YO2Q1BQ19Q1ZO2Q18Q19g00JKQ1YQ1ZO2S1[O2pB1000pB1000Q1BQ19Q1YO2S1\g00JhS1]g00KDQ1YQ1Zf1O3pB0000i202HapB0120Q1\Q1]Q1BQ19Q1[O2pB1000pB1120Q1VfDQ1<O2Q1BQ19fDO2Q1WQ1BQ19Q1;fFQ1<O2S1^O2pB1000pB1000g00KhS1_fEQ1<O2g00LIQ1:Q17Q1<Q19O3S1`O1S1aQ1:Q17fFQ1Cg00LbS1bQ1<g00M?S1cfFQ1<O2O2Q1^O2O3pB1000g00M\S1dfFQ1<O2Q18Q19Q1<O2S1eQ1AQ1BQ19Q1;fGQ1<O2S1fO2Q18Q1fQ1<O2O2pB1000g00NCS1gfGQ1<O2Q18Q1<Q19O2S1hQ1AQ18Q1<Q1;fHQ1<O2S1iO2Q1BQ1iQ19O2O2pB1000g00NjS1jfHQ1<O2Q1`Q1:Q17Q1cfIQ1<O2Q19O3pB1000g00OPS1kfIQ1<O2Q1`Q1:Q17Q1;fJQ1<O2fJO3pB1000Q1cfJQ1<O2Q17Q1;fKQ1<O2Q17Q1_fMQ1<O2Q1aQ1:Q17fNQ1CQ1bQ1<Q1cfNQ1<O2O2Q1;fNQ1<O2O2O3pB1000Q1dfNQ1<O2Q1eQ1AQ1BQ19Q1;fOQ1<O2S1lO2Q18Q1lQ1<O2O2pB1000Q1gfOQ1<O2Q1hQ1AQ18Q1<Q1;fPQ1<O2S1mO2Q1BQ1mQ19O2O2pB1000Q1jfPQ1<O2Q1`Q1:Q17Q1cfQQ1<O2Q19O3pB1000Q1kfQQ1<O2Q1`Q1:Q17Q1;fRQ1<O2fRO3pB1000Q1cfRQ1<O2Q17Q1;fSQ1<O2Q17p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17g00P6S1ng00PVS1og00QBg00QnS1pQ17g00RWS1qQ17g00S@S1rQ1rQ1rQ1rQ1rQ1rg00S_S1sO1O1O1O1O1S1tO1O2Q1pQ17Q1qQ17Q1tO2Q1pQ17Q1qQ17Q1rQ1sO1O2Q1qQ17Q1sO2O3O3O3g00T>O2S1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1uQ1nQ1oQ1ug00TjQ1oO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3g00UJQ1oO1g00UjS1vQ17Q1vQ17Q1vQ17g00VHS1wQ17f8O2f4g00VfQ17O1O4f2Q1wQ17f6O2O4f1Q1vQ17Q1wQ17f5O2f3Q1wQ17f7O2O4O4g00WDQ17O1g00WbS1xg00XFS1yQ17O1g00Y1S1zg00YPS1{Q1{g00Z0S1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|g00ZPS1}Q1yQ17O1Q1zQ1{Q1{Q1|g00[4S1~Q17g00[_S20Q17Q10g00\BS21Q11O1O1O2S22g00\gS23g00]NS24Q17Q19O2S25O4g00^1S26O7S27g00^QS28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q21Q11O1O2S29Q23Q20Q17Q10Q11O1O2S2:O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q27Q28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q13O2S2;Q23Q25O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22g00_3S2<Q25O4Q26O7S2=Q28Q1{O1g00_ZS2>Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22Q2<Q29O4Q26O7g00`>S2?Q1yQ17O1Q1zQ1{Q1{Q1|f:O6O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2<Q22O4Q26O7S2@Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q2?Q1yQ17O1Q1zQ1{Q1{Q1|f;O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q29Q2<Q22O4Q26O7O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|g00`bQ1yQ17O1Q1zQ1{Q1{Q1|Q27O6S2AQ28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2:Q23g00aFS2BQ17g00aiS2CQ17Q22Q2;O3Q29O3O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q27Q28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q12O2S2DQ23Q20Q17Q11O2S2EO4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q27Q28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q20Q17Q21Q21Q11O1O1O2S2FQ23Q25O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q2=Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22Q2<Q2DO4Q26O7Q2?Q1yQ17O1Q1zQ1{Q1{Q1|f<O6O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q2@Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q2?Q1yQ17O1Q1zQ1{Q1{Q1|f=O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2DQ2<Q22O4Q26O7O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q2AQ28Q1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2EQ23Q2BQ17Q2CQ17Q22Q2FO3Q2DO3O4Q26O7O8Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2BQ17Q20Q17Q21Q10Q11O1O1O2S2GQ2CQ17Q2CQ17Q24Q17Q1XQ13O1S2HO2Q24Q17Q1XQ10Q10Q10Q10Q14O1O1O1O1O1S2IO2S2JO3Q2JO3O3Q2<g00bLQ17Q24Q17Q1YO2Q15O3S2KO4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2BQ17Q2EQ2:O3g00boS2LQ2GO4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2<Q2EO4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2DQ23Q25O4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q29Q23Q25O4Q26O7Q28Q1{O1Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2<Q2:O4Q26O7Q28Q1{O1Q2>Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q25Q2LQ2EO4Q26O7Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2EQ2<Q2KO4Q26O7O7O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8g00cVQ1yQ17O1Q1|O2g00d8f0f2g00djQ1EQ1MO2Q1:Q1Eg00eDf0f2O2Q1MO3dg00f0Q17Q19f1O3O4i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126i274__x4pB0127i284__x5pB0128i294__x6pB0129i2:4__x7pB012:i2;4__x8pB012;i2<4__p1pB012<i2=4__p2pB012=i2>4__p3pB012>i2?4__p4pB012?p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q1:Q17f5Q19O3Q1:Q17f3f2O3pB1000Q1:Q17f6Q19O3Q1:Q17f9Q19O3S2MpB1000Q18f7Q19O2Q1AQ18f8f5O2f;O2pB1000Q1QQ1Af=Q18f6f9O2O2pB1000Q2Mg00fOS2NpB1000Q1:Q17f6Q1CQ1bf:f<O2f7O2O3pB1000Q1:Q17f:Q19O3Q1:Q17f9f6O3pB1000Q1:Q17f;Q19O3Q1:Q17f=Q19O3pB1000Q18f<Q19O2Q1AQ18f=f;O2fBO2pB1000Q18Q19f=O2Q1AfDQ18f<f>O2O2pB1000Q1:Q17f>Q19O3Q2NpB1000Q1:Q17f:Q1CQ1bf?f@O2f=O2O3pB1000Q18Q1Cf>Q1bQ1bQ2HQ2IO2Q2IO2O2Q1[O2Q1BQ1Sf?O2Q18Q19f<O2Q1:Q17f@Q19O3S2OQ2OQ18Q19f@O2Q1AQ1BQ19f@O2Q18f@Q1[O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?f0Q1BQ19f8O2Q1Bf8Q19O2Q1BQ19f1O2Q1Bf1Q19O2f2f9Q1<Q1DQ1>fVO1O1f8f1fUfTf3f4f5f6f7f:f;f<f=f>fCfEfIfMfRfSOLi2@7__arithpB212@i2A2r0pB212Ai2B2q0pB212Bi2C2H8pB212Ci2D2H7pB212Di2E2H6pB212Ei2F2H5pB212Fi2G2H4pB212Gi2H1rpB212Hi2I1qpB212Ii2J2H3pB212Ji2K2H2pB212Ki2L2H1pB212Li2M2H0pB212Mi2N1HpB212Ni2O6__sat5pB212Oi2P6__sat6pB212Pi2Q6__sat7pB212Qi2R6__sat8pB212RO2Q1:Q17g00flS2PQ15Q1KQ15fAO2O2fAO3Q1AQ1:Q1Eg00gVS2QQ1>fDO1Q1?Q1@fDO1O1S2RfEfCQ1KQ15fBO2S2SO5Q1MO3Q1=Q1>fEO1Q1?Q1@fEO1O1S2TfFfDQ2PQ15Q1KQ15fCO2S2UO2S2VO5S2WpB1000Q1=Q1>fDO1Q2RfEfCQ2PQ15Q2SO2O5Q1:Q1EQ2QQ1>fEO1Q2TfFfDQ2UO5Q1MO3pB1000S2XQ2WQ1:Q1EQ2QQ1>fFO1Q1?Q1@fFO1O1S2YfGfEQ1KQ15fDO2O5Q1MO3pB1000g00h^Q1>fDO1Q2RfEfCQ2SfAf@O7f0n2111000010120000000Q2Xf0g00ijQ17fCQ17Q1=Q1>fFO1Q2YfGfEf0O5i2S1zpB012Sf@Q2Vf1O6O1pB212NQ1:Q1EQ1OfEfDQ2SfCO4Q1MO3ei2T2UppB212Ti2U5HroompB212Ui2V2B4pB012Vi2W2B3pB012Wf1f0O2n2011000000121000000pB012Ni2X2B2pB012Xf1f0O2n2011000000121000000pB012Ni2Y2B1pB012Yf1f0O2n2011000000121000000i2Z1apB212Zi2[2HppB012[i2\3HalpB012\i2]3HnZpB012]i2^1ppB012^i2_2nZpB012_i2`2mopB012`i2a4hintpB012ao").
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
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p%2p%3p'2g0000g000Sg0011S10Q10Q10Q10Q10Q10g001VS11O1O1S12O1S13O1O1O1S14O1S15O1S16g002;g0031S17g003OS18g003kS19f0O2g004IS1:Q17g004cS1;f1g005CS1<O2Q19O3g00jHS1=Q16Q16g00:nS1>Q1:Q17Q1;g00flS1?Q15f0O2S1@Q1<O2Q19O3S1AQ1>Q18Q19Q1@O2S1BQ1>g00;IS1Cg00;eS1DQ1@f3O2g00<BS1Eg007;S1Ff4O1O1O2Q1:g00=:S1Gg00=ZS1Hg00>TS1Ig00?1Q16Q16O2S1Jg00?QS1KQ1Ff4O1O1g00@KS1LQ1Ff4O1O1O3f0g00AAS1MQ15f3O2O3g00AgS1NO3O2O2O2i201apB0120O2Q1=Q16Q16Q1>Q1AQ1>Q1BQ1>Q1CQ1DQ1@f4O2Q1EQ1Ff5O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff5O1O1Q1LQ1Ff5O1O1O3f0Q1MQ15f4O2O3Q1NO3O2O2O2pB0120Q1CQ1Dg00jbS1Of4O2g00kiS1PQ1Ff5O1O1O2Q1=Q16Q16Q1:Q1Gg00BGS1Qf8f7f0f6O4Q1NO3pB0120O2pB1000f0Q16Q1>Q1AQ1>Q1BQ1>Q1CQ1DQ1@f6O2Q1EQ1Ff7O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff7O1O1Q1LQ1Ff7O1O1O3f0Q1MQ15f6O2O3Q1NO3O2O2O2Q1>Q1:Q17Q1;Q1?Q15f1O2S1RQ1<O2Q19O3Q1>Q18Q19Q1RO2Q1>Q1CQ1DQ1Rf7O2Q1EQ1Ff8O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff8O1O1Q1LQ1Ff8O1O1O3f1Q1MQ15f7O2O3Q1NO3O2O2Q1CQ1DQ1Of8O2Q1PQ1Ff9O1O1O2Q1=Q16Q16Q1:Q1GQ1Qf<f;f0f:O4Q1NO3pB0120O2pB1000f0Q1:Q17Q1;Q1?Q15f3O2Q1<O2Q19O3Q1>Q18Q19Q1?Q15f4O2S1SO2Q1>Q1CQ1DQ1Sf:O2Q1EQ1Ff;O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff;O1O1Q1LQ1Ff;O1O1O3f4Q1MQ15f:O2O3Q1NO3O2O2Q1>Q18Q19Q1?Q15f5O2S1TO2Q1>Q1CQ1DQ1Tf;O2Q1EQ1Ff<O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff<O1O1Q1LQ1Ff<O1O1O3f5Q1MQ15f;O2O3Q1NO3O2Q1CQ1DQ1Of<O2Q1PQ1Ff=O1O1O2Q1=Q16Q16Q1:Q1GQ1Qf@f?f0f>O4Q1NO3pB0120O2pB1000f0Q18Q19Q1?Q15f7O2O2Q1>Q1CQ1DQ1?Q15f8O2f>O2Q1EQ1Ff?O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff?O1O1Q1LQ1Ff?O1O1O3f8Q1MQ15f>O2O3Q1NO3O2Q1>Q1CQ1DQ1?Q15f9O2f?O2Q1EQ1Ff@O1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1Ff@O1O1Q1LQ1Ff@O1O1O3f9Q1MQ15f?O2O3Q1NO3Q1CQ1DQ1Of@O2Q1PQ1FfAO1O1O2Q1=Q16Q16Q1:Q1GQ1QfDfCf0fBO4Q1NO3pB0120O2pB1000f0Q1CQ1DQ1?Q15f;O2fAO2Q1EQ1FfBO1O1O2Q1:Q1GQ1HQ1IQ1JQ1KQ1FfCO1O1Q1LQ1FfCO1O1O3f<Q1MQ15fBO2O3Q1NO3Q1CQ1DQ1OfCO2Q1PQ1FfDO1O1O2g00KhS1UQ1?Q15f>O2S1VQ1<g00HTS1WfDQ1<O2Q1CQ19fDO2Q1CQ19Q1<O2S1XQ1CQ19Q1;fFQ1<O2O2pB1000pB1000Q1WQ1?Q15f?O2S1YQ1<O2Q1CQ19Q1YO2Q1XQ1CQ19Q1;Q1?Q15fAO2S1ZQ1<O2S1[O2pB1000pB1000Q1UQ1?Q15f@O2S1\Q1<O2g00LIS1]Q1:Q17Q1<Q19O3S1^O1S1_Q1:Q17Q1ZQ1Dg00LbS1`Q1<g00M?S1aQ1ZQ1<O2O2Q1[O2O3pB1000g00M\S1bQ1ZQ1<O2Q18Q19Q1<O2S1cQ1>Q1CQ19Q1;Q1?Q15fBO2S1dQ1<O2S1eO2Q18Q1eQ1<O2O2pB1000g00NCS1fQ1dQ1<O2Q18Q1<Q19O2S1gQ1>Q18Q1<Q1;Q1?Q15fCO2S1hQ1<O2S1iO2Q1CQ1iQ19O2O2pB1000g00NjS1jQ1hQ1<O2Q1^Q1:Q17Q1aQ1?Q15fDO2S1kQ1<O2Q19O3pB1000g00OPS1lQ1kQ1<O2Q1^Q1:Q17Q1;Q1?Q15fEO2S1mQ1<O2Q1mO3pB1000Q1aQ1mQ1<O2Q17Q1;Q1?Q15fFO2S1nQ1<O2S1oQ17Q1UfMQ1<O2Q1_Q1:Q17fNQ1DQ1`Q1<Q1afNQ1<O2O2Q1;fNQ1<O2O2O3pB1000Q1bfNQ1<O2Q1cQ1>Q1CQ19Q1;fOQ1<O2S1pO2Q18Q1pQ1<O2O2pB1000Q1ffOQ1<O2Q1gQ1>Q18Q1<Q1;fPQ1<O2S1qO2Q1CQ1qQ19O2O2pB1000Q1jfPQ1<O2Q1^Q1:Q17Q1afQQ1<O2Q19O3pB1000Q1lfQQ1<O2Q1^Q1:Q17Q1;fRQ1<O2fRO3pB1000Q1afRQ1<O2Q17Q1;fSQ1<O2S1rQ17g00TjS1sg00PVS1tO1g00UJS1uQ1tO1g00VfS1vQ17O1g00WDS1wQ17O1g00`bS1xg00XFS1yQ17O1g00Y1S1zg00YPS1{Q1{g00Z0S1|g00ZPS1}Q1yQ17O1Q1zQ1{Q1{Q1|g00[4S1~Q17g00]NS20Q17g00ImQ10Q10Q10Q10Q10Q10Q14O1O1O1O1O1O1O1S21O2S22g00\gS23Q20Q17Q19O2S24O4g00^1S25O7O6g00cVQ1yQ17O1Q1|O2S26g00d8f0f2g00djQ1GQ1NO2Q1:Q1Gg00eDf0f2O2Q1NO3dg00f0Q17Q19f1O3O4S27i214__ffpB2121i228__varmappB2122i235__witpB2123Q1:Q17Q21Q19O3S28g00fOS29pB1000f0i247__arithpB2124i252r0pB2125i262q0pB2126i272H8pB2127i282H7pB2128i292H6pB2129i2:2H5pB212:i2;2H4pB212;i2<1rpB212<i2=1qpB212=i2>2H3pB212>i2?2H2pB212?i2@2H1pB212@i2A2H0pB212Ai2B1HpB212Bi2C6__sat5pB212Ci2D6__sat6pB212DQ1_eO3Q1:Q17Q1VQ1DQ1`Q1<Q1aQ1VQ1<O2O2Q1;Q1VQ1<O2O2O3g00l`Q17Q1;Q1YQ1<O2Q17Q1:Q17Q1\Q1DQ1`Q1<Q1aQ1\Q1<O2O2f0O2O3i2E1zpB012Ef0Q19f;O6Q1:Q17Q1YQ1DQ1`Q1<Q1aQ1YQ1<O2O2Q19O2O3Q1WQ1\Q21O2Q1CQ19Q1\O2Q1CQ19Q21O2S2:Q1CQ19Q1;Q1dQ21O2O2pB1000pB1000g00m<Q1ZQ21O2Q1CQ19Q1ZO2Q2:Q1CQ19Q1aQ1hQ21O2O2pB1000pB1000Q1WfHQ21O2Q1CQ19fHO2Q2:Q1CQ19Q1;fJQ21O2O2pB1000pB1000Q1UQ1hQ21O2Q1]Q28O1S2;Q1:Q17Q1kQ1DQ1`Q21Q1aQ1kQ21O2O2Q1;Q1kQ21O2O2O3pB1000Q1bQ1kQ21O2Q18Q19Q21O2S2<Q1>Q1CQ19Q1;Q1mQ21O2S2=O2Q18Q2=Q21O2O2pB1000Q1fQ1mQ21O2Q18Q21Q19O2S2>Q1>Q18Q21Q1;Q1nQ21O2S2?O2Q1CQ2?Q19O2O2pB1000Q1jQ1nQ21O2Q28Q1:Q17Q1aQ1?Q15fGO2S2@Q21O2Q19O3pB1000Q1lQ2@Q21O2Q28Q1:Q17Q1;Q1?Q15fHO2S2AQ21O2Q2AO3pB1000Q1aQ2AQ21O2Q17Q1;Q1?Q15fIO2S2BQ21O2Q17Q1UfPQ21O2Q2;Q1:Q17fQQ1DQ1`Q21Q1afQQ21O2O2Q1;fQQ21O2O2O3pB1000Q1bfQQ21O2Q2<Q1>Q1CQ19Q1;fRQ21O2S2CO2Q18Q2CQ21O2O2pB1000Q1ffRQ21O2Q2>Q1>Q18Q21Q1;fSQ21O2S2DO2Q1CQ2DQ19O2O2pB1000Q1jfSQ21O2Q28Q1:Q17Q1afTQ21O2Q19O3pB1000Q1lfTQ21O2Q28Q1:Q17Q1;fUQ21O2fUO3pB1000Q1afUQ21O2Q17Q1;fVQ21O2Q17Q17Q17Q17g00P6S2EQ1tg00mmS2Fg00QnS2GQ17g00nYQ17g00oBQ17g00ocQ11O1O2g00RWS2HQ17g00S@S2IQ2IQ2Ig00S_S2JO1O1O1S2KO2S2LO3Q2HQ17Q2JO2S2MO3Q2FQ2GQ17Q2HQ17Q2IQ2KO1S2NO2Q2LO3g00QBS2OQ2GQ17Q2HQ17Q2IQ2JO1O2Q2MO3g00T>S2PO2O2O2Q1sQ1tO1O3Q1uQ1tO1g00UjS2QQ17Q2QQ17Q2QQ17g00VHS2RQ17f3O2f3Q1vQ17O1O4f2Q1vQ17O1O4f1Q1vQ17O1O4Q1wQ17O1g00WbS2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17g00[_S2TQ17Q11O2S2UQ23g00aFS2VQ17g00aiS2WQ17Q22Q2TQ17Q13O2S2XO3Q24O3O4Q25O7g00^QS2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q24g00_3S2ZQ2UO4Q25O7S2[Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q24Q2ZQ2TQ17Q10Q11O1O2S2\O4Q25O7S2]Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q22g00boS2^Q2UO4Q25O7O8O8O8Q26Q27pB2121pB2122pB2123i2F4__x1pB012Fi2G4__x2pB012Gi2H4__x3pB012HQ17Q17Q17Q1:Q17f0Q1DQ1`Q21f2O2Q19O2O3Q18Q19f1O2Q18Q19f3O2Q1CQ21f3O2pB1000pB1000pB1000pB112FpB112GpB112Hf0f9fXQ1?Q15fRO2fBfJfWO6pB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212Di2I6__sat7pB212IQ1CQ1<Q1\O2ei2J1EpB212JpB212JQ1CQ1<Q1VO2g00ijQ16f?Q16Q1:Q1GQ1HQ1IQ1JQ1KQ1FfGO1O1Q1LQ1FfGO1O1O3f0Q1MQ15fFO2O3Q1NO3i2K1bpB012Kf2Q1MQ15Q1YO2S2_g010Af?O1O6Q1:Q1GQ1HQ1IQ1JQ1KQ1FfFO1O1Q1LQ1FfFO1O1O3Q2_Q1MQ15fEO2O3Q1NO3g0120S2`Q17Q17g012JS2ag012dS2bQ1IQ1JQ1KQ1FfHO1O1Q1LQ1FfHO1O1O3S2cQ1<Q1PQ1FfHO1O1fGf0O5Q2bQ2cQ1OQ1EQ1FfHO1O1fGf0O5O2i2L1gpB012LS2dQ1\g013aQ1\Q1OO2g014HS2eQ18Q1\Q1OO2Q1CQ1OQ1\O2O2Q2eQ18Q1ZQ1OO2Q1CQ1OQ1ZO2Q2aQ2bQ1IQ1JQ1KQ1FfIO1O1Q1LQ1FfIO1O1O3S2fQ1<Q1PQ1FfIO1O1fHQ1dO5Q2bQ2fQ1OQ1EQ1FfIO1O1fHQ1dO5O2f0Q18Q1dQ1OO2g014hQ2bQ1IQ1JQ1KQ1FfJO1O1Q1LQ1FfJO1O1O3S2gQ1<Q1PQ1FfJO1O1S2hfIQ1hO5S2iQ2bQ2gQ1OQ1EQ1FfJO1O1S2jfIQ1hO5S2kg015BS2lQ1:Q17Q1iQ19O3S2mQ1>Q1CQ1<Q1hO2S2nQ1>Q1CQ1DQ1hfIO2S2oQ2hO2S2pQ1:Q1GQ1HQ2gQ1MQ15Q1hO2Q1MQ15fIO2O3Q1NO3S2qO2S2rO2f?Q2lQ2nQ2rf4Q2lQ2pQ2qQ1WfIQ1<O2Q1CQ19fIO2Q1XQ1CQ19Q1;fKQ1<O2O2pB1000pB1000Q1WQ1kQ1<O2Q1CQ19Q1kO2Q1XQ1CQ19Q1oO2pB1000pB1000Q1UQ1mQ1<O2Q1_Q1:Q17Q1nQ1DQ1`Q1<Q1aQ1nQ1<O2O2Q1oO2O3pB1000Q1bQ1nQ1<O2Q1cQ1>Q1CQ19Q1;Q2@Q1<O2S2sO2Q18Q2sQ1<O2O2pB1000Q1fQ2@Q1<O2Q1gQ1>Q18Q1<Q1;Q2AQ1<O2S2tO2Q1CQ2tQ19O2O2pB1000Q1jQ2AQ1<O2Q1^Q1:Q17Q1aQ2BQ1<O2Q19O3pB1000Q1lQ2BQ1<O2Q1^Q1:Q17Q1;Q1?Q15fJO2S2uQ1<O2Q2uO3pB1000Q1aQ2uQ1<O2Q17Q1;Q1?Q15fKO2Q1<O2Q17Q1UfRQ1<O2Q1_Q1:Q17fSQ1DQ1`Q1<Q1afSQ1<O2O2Q1rO2O3pB1000Q1bfSQ1<O2Q1cQ1>Q1CQ19Q1;fTQ1<O2S2vO2Q18Q2vQ1<O2O2pB1000Q1ffTQ1<O2Q1gQ1>Q18Q1<Q1;fUQ1<O2S2wO2Q1CQ2wQ19O2O2pB1000Q1jfUQ1<O2Q1^Q1:Q17Q1afVQ1<O2Q19O3pB1000Q1lfVQ1<O2Q1^Q1:Q17Q1;fWQ1<O2fWO3pB1000Q1afWQ1<O2Q17Q1;fXQ1<O2Q17p-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q2EQ1tQ2OQ2GQ17Q2HQ17Q2IQ2IQ2NO1S2xO1O2Q2GQ17Q2HQ17Q2xO2Q2MO3O3Q2PO2S2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ2EQ1tQ2yQ1sQ1tO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1uQ1tO1Q2QQ17Q2QQ17Q2QQ17Q2RQ17f7O2f4Q1vQ17O1O4f2Q1vQ17O1O4f1Q2QQ17Q2QQ17Q2RQ17f8O2f5Q1vQ17O1O4f3Q2RQ17f6O2O4O4Q1wQ17O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ2ZQ24O4Q25O7S2zQ2YQ1{O1g00_ZS2{Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ2ZQ2TQ17Q12O2S2|O4Q25O7g00`>S2}Q1yQ17O1Q1zQ1{Q1{Q1|f:O6O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q24Q2ZQ2XO4Q25O7S2~Q2YQ1{O1Q2{Q1yQ17O1Q1zQ1{Q1{Q1|Q2}Q1yQ17O1Q1zQ1{Q1{Q1|f;O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2|Q2ZQ2XO4Q25O7O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ23Q24O4Q25O7S30Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2TQ17g00\BS31Q10Q11O1O1O2S32Q23Q2UO4Q25O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q30Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2TQ17Q31Q12O1O2S33Q23Q24O4Q25O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2zQ2YQ1{O1Q2{Q1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2XQ2ZQ32O4Q25O7Q2}Q1yQ17O1Q1zQ1{Q1{Q1|f<O6O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2~Q2YQ1{O1Q2{Q1yQ17O1Q1zQ1{Q1{Q1|Q2}Q1yQ17O1Q1zQ1{Q1{Q1|f=O6Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q32Q2ZQ2XO4Q25O7O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1xQ1yQ17O1Q1zQ1{Q1{Q1|Q30O6Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2UQ23Q2VQ17Q2WQ17Q2XQ33O3Q32O3O4Q25O7O8Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2UQ2ZQ2TQ17Q31Q31Q11O1O1O2S34O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2VQ17Q34Q2\O3Q2^Q2TQ17Q31Q11O1O2S35O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2[Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q32Q23Q24O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2|Q23Q24O4Q25O7Q2YQ1{O1Q2SQ1yQ17O1Q1zQ1{Q1{Q1|Q2]Q2YQ1{O1Q1}Q1yQ17O1Q1zQ1{Q1{Q1|Q1~Q17Q2VQ17Q2UQ2\O3Q2^Q35O4Q25O7O8O8O8O8O8O8O8O8O8O8O8O8O8Q26Q27pB2121pB2122pB2123pB012FpB012GpB012Hi2M4__x4pB012Mi2N4__x5pB012Ni2O4__x6pB012Oi2P4__x7pB012Pi2Q4__x8pB012Qi2R4__p1pB012Ri2S4__p2pB012Si2T4__p3pB012Ti2U4__p4pB012Up-0p-0p-0p-0Q17Q17Q17Q17Q17Q17Q17Q17Q18f6Q19O2Q1>Q18f7f4O2f9O2pB1000Q18Q19f7O2Q1>f;Q18f5f8O2O2pB1000Q1:Q17f8Q19O3Q1:Q17f7f3O3pB1000Q1:Q17f9Q19O3Q1:Q17f;Q19O3pB1000Q18f:Q19O2Q1>Q18f;f9O2f?O2pB1000Q18Q19f;O2Q1>fAQ18f:f<O2O2pB1000Q1:Q17f<Q19O3Q29pB1000Q1:Q17f7Q1DQ1`f=f>O2f;O2O3pB1000Q18f7f<O2Q1CQ1Df=f9O2f:O2Q18Q19f9O2Q1:Q17f>Q19O3S36Q36Q18Q19f=O2Q1CQ1Df=f>O2f?O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB112FpB112GpB112HpB112MpB112NpB112OpB112PpB112QpB112RpB112SpB112TpB112Uf0Q1CQ19f8O2Q1Cf8Q19O2Q1CQ19f1O2Q1Cf1Q19O2f9Q1<Q1Of8f1Q1PQ1Ff[O1O1fZQ1?Q15fTO2f5f6f:f;f<f=f>fAfFfLfPfXfYOIpB2124pB2125pB2126pB2127pB2128pB2129pB212:pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212CpB212Df3O4O4O4Q2ieO3i2V3HltpB012Vf0O1Q1CQ1OQ1dO2g015]Q2iQ2kQ2lQ2mQ1>Q1CQ1OQ1hO2S37Q1>Q1CQ2oQ2jO2S38Q2qO2S39O2f?Q2lQ37Q39f0Q2lQ38Q2qf7f3O4O4O4Q2keO3i2W3HgepB012Wf0O1i2X1si2Y1ln200112X01021112Y1112YpB212XO4Q1=Q17Q2dO2g0167Q1FfHO1g0082S3:g008gS3;fHO1O1fIfGfFfEf0O7Q1=Q17Q17g006;S3<Q1FfIO1Q3:Q3;fIO1O1fJfHf0O5pB0120O2Q1=Q17Q17Q3<Q1FfJO1Q3:Q3;fJO1O1fKfIf0O5pB0120Q1=Q16Q16Q1:Q1GQ1QfLfKf0fJO4Q1NO3pB0120O2f0Q17Q3<Q1FfLO1Q3:Q3;fLO1O1fMfKf0O5Q2`Q16Q16Q1:Q1GQ1QfOfNf0fMO4Q1NO3pB0120Q1MQ15f1O2g017CfNfMfLf1fKfJf0O7O4i2Z2HppB012Zi2[1ppB012[f1f0O2i2\1xn200100000012112\000i2]1epB212]i2^3HexpB212^i2_5HfreepB212_i2`4HlowpB212`i2a4HtoppB012ai2b2A4pB012bi2c2A3pB012cf1f0O2n2011000000121000000pB012Bi2d2A2pB012df1f0O2n2011000000121000000pB012Bi2e2A1pB012ef1f0O2n2011000000121000000pB012BpB0120f1f0O2n201100000012112\000pB012Bi2f3HalpB012fi2g3HnZpB012gi2h2nZpB012hi2i2mopB012ii2j4hintpB012jo").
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
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p'2g0000S10g000SS11g0011S12Q12Q12Q12Q12Q12g001VS13O1O1O1S14O1O1O1O1S15O1S16g004IS17g00=:S18g00BGS19g019?p,2msg00S_O2S1:p,2mof0g01:=S1;p,3lenO1O4g00AgS1<O3Q17Q18g01;;g00AAS1=Q15g00ImS1>Q12g00\BS1?Q14O1O1O1O2S1@p,2moQ1;p,3lenO1O3S1AQ1<O3g01<HS1Bg01=ES1Cg002;S1DQ1Dg00UJS1Eg01>CS1FO1g00:nQ17g01?9S1Gg01@CS1Hf4f3f2O3g01APS1If1f0O2O3g01BZS1Jf5f3g01CUS1KQ1Cf4f2f1O4O3pB1000S1LQ1Jf4f2Q1KQ1Cf3f1f0O4O3Q17Q1GQ1Hf5f4f3O3Q1If2f1O2O3S1MpB1000Q1MQ1Jf6f4Q1KQ1Cf5f3f2O4O3pB1000g01DMf4f3f2f1f0O5f1n2001000000120000000i203evspB0120i212m'pB0121i221mpB0122i233effpB0123i241ipB0124Q1BQ1CQ1DQ1DQ1EQ1FO1Q1LpB1120pB1121pB1122pB1123pB1124f0g01Eap,4segsp,2msQ1=Q15Q1>Q12Q1?Q1?Q1?Q1?Q12Q1?Q13O1O1O1O1O1O1O1O1O2O3S1Ng01FWf3g00TjS1Og00?1S1PQ16Q1EQ10Q11Q14O1O1O1O2O1g00P6S1QQ1PQ16Q16O2S1Rg01GUS1SQ16Q16f3Q1=Q15Q1;p,3lenO1O2S1TO4Q1OQ1RO1S1UO3S1VQ1UQ1Og01H5O1Q1OQ1PQ16g01HmO2O1O6S1Wp,2mog01ILS1XQ1@f3Q1Tg01JRS1Yf3Q1Tp,2moO3O4S1ZQ1OQ1FO1g00ijS1[Q1GQ18Q1Gg01L=g01MEf3O2S1\g01NES1]Q18Q1Gg01OOS1^Q1^Q19Q1:p,2mof3Q1;p,3lenO1O4S1_Q1AO2g01OmS1`Q1VQ1VO2S1aO2Q1IQ1ZQ1OQ1FO1O2S1bQ1]n0100000020100n0100000020001S1cQ1GQ17Q1Gf0Q1IQ1XQ1@f4Q1TQ1Yf4Q1Tp,2moO3O4Q1OQ1FO1O2S1dO3i251cpB0125Q1[Q18g01Q3Q18Q17Q1GQ18Q1Gf0Q1]Q18Q1GQ1^Q1^Q19Q1:p,2mof4Q1;p,3lenO1O4Q1AO2Q1`Q1QQ1RQ1SQ16Q16f4Q1TO4Q1UO3S1eQ1eO2S1fO2Q1dQ1]n0100000020100n0100000020001Q1dO3i261bpB0126Q1[Q18Q1<Q18Q17Q1GQ18Q1GQ1^Q1^f0Q1AO2Q1fO2Q1dQ1]n0100000020100Q1dO3pB0126Q1[Q18Q1<Q18Q17Q1GQ18Q1GQ1^Q1^Q1<f0O2Q1fO2Q1dQ1]n0100000020100Q1dO3pB0126Q1[Q18Q1<Q18Q17Q1GQ18Q1Gf0Q1dQ1]n0100000020100Q1dO3pB0126g00djS1gQ1GQ1bO2Q1ag01QSQ17Q18Q1aQ1<O3Q17Q1EQ1RO1S1hQ1eQ1eO3pB1000Q17Q1hQ1VQ1VO3Q17Q18Q1fQ1<O3pB1000g01QnQ1VQ1VO2Q1gQ1hQ1VO2O4O6Q17Q1GQ18Q1GQ1^Q1^Q1<Q1<O2Q1aO2Q1bQ1]n0100000020100Q1bO3eQ1Af1O6Q1_f2O6Q1\g01S7Q1:p,2mof3Q1;p,3lenO1g01U6g01W6f2O7O6Q17Q1GQ1cQ1bO3eQ1HQ1NQ1Wp,2moO3g01Y5Q1WO1O6O6i271HpB2127i282HbpB0128i292HgpB0129i2:1apB012:o").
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
  ltac2:(KReplay.run1 (kr_t_NodesAmmFO ()) [] "p%1p'2g004IS10g00=:S11g01[8p,5flagsp,2mop,4addrg00AAS12g000SS13g0011S14Q14Q14Q14Q14Q14g001VS15O1O1O1S16O1O1O1O1S17g01:=p,3lenO1O2S18O4S19g00AgS1:O3g01<HS1;g01=ES1<g002;S1=Q1=g00UJS1>g01>CS1?O1g00:nQ10g01?9S1@g01@CS1Af4f3f2O3g01APS1Bf1f0O2O3g01BZS1Cf5f3g01CUS1DQ1<f4f2f1O4O3pB1000S1EQ1Cf4f2Q1DQ1<f3f1f0O4O3Q10Q1@Q1Af5f4f3O3Q1Bf2f1O2O3S1FpB1000Q1FQ1Cf6f4Q1DQ1<f5f3f2O4O3pB1000g01DMf4f3f2f1f0O5f1n2001000000120000000i203evspB0120i212m'pB0121i221mpB0122i233effpB0123i241ipB0124Q1;Q1<Q1=Q1=Q1>Q1?O1Q1EpB1120pB1121pB1122pB1123pB1124f0g01Eap,4segsp,2msQ12Q17g00ImQ14g00\BS1GQ1GQ1GQ1GQ14Q1GQ15O1O1O1O1O1O1O1O1O2O3S1Hg01FWp,4addrg00TjS1Ig00?1S1Jg0000S1KQ17O1S1LQ1>Q1KQ13Q16O1O1O1O2O1g00P6Q1JQ1LQ1LO2S1Mg01GUQ1LQ1Lp,4addrQ18O4Q1IQ1MO1S1NO3S1OQ1NQ1Ig01H5O1Q1IQ1JQ1Lg01HmO2O1O6S1Pp,2mog01\Dp,5flagsp,4addrQ18g01]Ng01^Hg007;p,2moO1p,4addrQ18O3p,2moO2O4S1QQ1IQ1?O1g00ijS1RQ1@Q11Q1@g01L=g01MEp,4addrO2S1Sg01NES1TQ11Q1@g01OOS1UQ1Ug01_OQ17p,4addrp,4addrO3S1Vg01OmQ1OQ1OO2S1WO2Q19O2Q1BQ1QQ1IQ1?O1O2S1XQ1Tn0100000020000S1Yn0100000020001S1ZQ1@Q10Q1@f0Q1XO3i251cpB0125Q1RQ11g01Q3Q11Q10Q1@Q11Q1@f0Q1TQ1Yn0100000020001Q1XO3i261bpB0126Q1RQ11Q1:Q11Q10Q1@Q11Q1@Q1UQ1Uf0Q1WO2Q19O2Q1XQ1Tn0100000020000Q1XO3pB0126Q1RQ11Q1:Q11Q10Q1@Q11Q1@Q1UQ1UQ1:f0O2Q19O2Q1XQ1Tn0100000020000Q1XO3pB0126Q1RQ11Q1:Q11Q10Q1@Q11Q1@Q1UQ1UQ1:Q1:O2f0O2Q1XQ1Tn0100000020000Q1XO3pB0126g00djS1[Q1@Q1XO2Q19f1O6Q1Wg01QSQ10Q11Q1WQ1:O3S1\Q10Q1>Q1MO1S1]Q1OQ1OO3S1^pB1000Q1^Q1\pB1000g01QnQ1OQ1OO2Q1[Q1]Q1OO2O4O6Q1Vg01`<Q17p,4addrO2O6Q1Sg01aip,2mop,4addrp,3lenp,4Hlenp,4HtopO5O6Q10Q1@Q1ZQ1XO3eQ1AQ1HQ1Pp,2moO3g01cjQ1PO1O6O6i271HpB2127i284HbudpB0128o").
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
