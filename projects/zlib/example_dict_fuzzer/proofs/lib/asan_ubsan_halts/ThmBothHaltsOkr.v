(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_example_dict_fuzzer_both.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_contracts Zlib_iface Zd_h_ifaceA Zlib_closedD TopA_start TopB_final.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require ThmBoth.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts Require Import HaltsOkr TopB_final_okr.
Theorem halts_both_okr : forall S, okr_codes S ->
  halts_allowed_T_scfg FOCore.alloc_forced_cfg S
    (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs).
Proof. intros S HS. exact (TopB_final_okr.halts_both_okr S HS RDA ThmBoth.ZOKB). Qed.
