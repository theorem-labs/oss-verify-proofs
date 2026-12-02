(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/A/TopA_cert.v of this fuzz target: its halting realization read with the exit set narrowed to statuses 0 and 2. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts/TopA_cert_okr.v of this fuzz target: the same reading of the realization with exits 0 and 2, for the ASan+UBSan build's TopB_cert.v. *)
(** * TopB_cert_okr: [B.TopB_cert.halts_both_rc_lim] with the exit set narrowed to [Exits.ok_or_refused]

    The same realization ([s3r_A_lim], at the same arguments as [halts_both_rc_lim]) read through
    [HaltsOkr.halts_of_S3r_okr]. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_example_small_fuzzer_both.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_example_small_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesB AsanStartupB
  StartupHSBoth StartupPlanBoth BothStartupCert AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require Spec.ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import TopB_cert.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts Require Import HaltsOkr.

Theorem halts_both_rc_lim_okr : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_small_fuzzer_both.M.loaded_segments Tgt_example_small_fuzzer_both.M.init_pc Tgt_example_small_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
      (mkImage Tgt_example_small_fuzzer_both.M.loaded_segments Tgt_example_small_fuzzer_both.M.init_pc Tgt_example_small_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros RC FUZZ lim Hlim en inp He Hi.
  exact (halts_of_S3r_okr _ _ _ lim
           (s3r_A_lim IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes
              HS_both727_ok RC rta_io FUZZ lim Hlim)
           en inp He Hi).
Qed.
