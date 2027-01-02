(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface RT_state RT_rep RT_contracts Zlib_iface Zd_h_ifaceA Zlib_closedD TopA_final.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require Import ProofBase.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require ThmAsan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_halts Require Import HaltsOkr TopA_final_okr.
Theorem halts_asan_okr : forall S, okr_codes S ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg S
    (mkImage Tgt_example_dict_fuzzer_asan.M.loaded_segments Tgt_example_dict_fuzzer_asan.M.init_pc Tgt_example_dict_fuzzer_asan.M.phdrs).
Proof. intros S HS. exact (TopA_final_okr.halts_asan_okr S HS RDA ThmAsan.ZOKA). Qed.
