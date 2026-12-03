(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/A/TopA_cert.v, with its module paths and fuzz target names changed. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_agrees_alloc_forced_only/A/TopA_cert.v of zlib/example_dict_fuzzer: its halting realization read with the exit set narrowed to statuses 0 and 2. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesA AsanStartup
  StartupHSAsan StartupPlanAsan AsanStartupCert AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA TopA_cert.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_halts Require Import HaltsOkr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

Theorem halts_asan_rc_lim_okr : forall S, okr_codes S ->
  rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_dict_fuzzer_asan.M.loaded_segments Tgt_example_dict_fuzzer_asan.M.init_pc Tgt_example_dict_fuzzer_asan.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg S
      (mkImage Tgt_example_dict_fuzzer_asan.M.loaded_segments Tgt_example_dict_fuzzer_asan.M.init_pc Tgt_example_dict_fuzzer_asan.M.phdrs) lim en inp.
Proof.
  intros S HS RC FUZZ CKX lim Hlim en inp He Hi.
  exact (halts_of_S3r_okr S HS _ _ _ lim
           (s3r_A_lim IT0 IT0_ok HS_asan727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes
              HS_asan727_ok RC rta_io FUZZ CKX lim Hlim)
           en inp He Hi).
Qed.
