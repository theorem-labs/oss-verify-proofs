(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/PrintfFormats.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 56 of its 73 lines of code are new or changed and 84 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/B/TopB_cert.v, SHA-256
   d0b1650f4cabaa55317033542873a9d9cd13bef242bec6cab46e6ad47d0a9e88 and
   projects/zlib/compress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/B/TopB_final.v, SHA-256
   8f20886d07481581e05468d7c3cd664323d0e6c6f923ada3b9dbc45945d1c495: its loads are in part those of TopB_cert.v;
   s3s_rc has the premises and the proof of halts_both_rc_lim, with s3s_A_of in place of halts_A_lim, and concludes
   S3s_stmt; target_run uses it as halts_both_lim uses that theorem; the rest of both files is left out; files that
   nothing here uses are no longer loaded. *)
(** * Once.TargetRun: every run of the ASan with UBSan build's program realizes [Spec.Canon.canonT]

    [TopLevelA.S3s_stmt] says that every run realizes [canonT] of its input; [T_canon] gives the trace set and that no
    run ends in an error.  The proof is the walk of the halting theorem, read for what the program writes:
    [TopA.s3s_A_of] at the start-up certificate of this build, and then at the contracts of [TargetHalts]. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesB AsanStartupB StartupPlanBoth BothStartupCert AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA TopB_cert TopB_final.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require TargetHalts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

Theorem s3s_rc : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  S3s_stmt Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs.
Proof.
  intros RC FUZZ CKX.
  exact (s3s_A_of IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes HS_both727_ok RC rta_io FUZZ CKX).
Qed.

Theorem target_run : TargetSafeR.NoCkFail ->
  S3s_stmt Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs.
Proof.
  intros NOCK.
  exact (s3s_rc TargetHalts.RCB (fuzz_one_closedC TargetHalts.RCB TargetHalts.U2W NOCK) (ckexit_closedC TargetHalts.RCB)).
Qed.
