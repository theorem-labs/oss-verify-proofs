(* SPDX-License-Identifier: MIT *)
(** * TopB_cert_okr: B/TopB_cert's halting reading with the exit set narrowed to [Exits.ok_or_refused]

    [halts_both_rc_lim_okr] is [B/TopB_cert.halts_both_rc_lim] with the same premises and the same startup
    certificate: [B/TopA.s3r_A_lim] at TopB_cert's arguments, read through [HaltsOkr.halts_of_S3r_okr] in place of
    [TopHaltsA.halts_of_S3r]. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_flush_fuzzer_both.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_example_flush_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesB AsanStartupB
  StartupHSBoth StartupPlanBoth BothStartupCert AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Spec.ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import TopB_cert.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_halts Require Import HaltsOkr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

Theorem halts_both_rc_lim_okr : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
      (mkImage Tgt_example_flush_fuzzer_both.M.loaded_segments Tgt_example_flush_fuzzer_both.M.init_pc Tgt_example_flush_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros RC FUZZ CKX lim Hlim en inp Hve Hvi.
  exact (halts_of_S3r_okr _ _ _ lim
           (s3r_A_lim IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes
              HS_both727_ok RC rta_io FUZZ CKX lim Hlim) en inp Hve Hvi).
Qed.
