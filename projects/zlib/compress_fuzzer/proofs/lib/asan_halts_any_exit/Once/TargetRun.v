(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_fuzzer/proofs/lib/asan_halts_any_exit/A/TopA_cert.v, SHA-256
   7d89e6a378e3401ade364dfa7f514da59a851d5d016d59f654d26f081e862a53 and
   projects/zlib/compress_fuzzer/proofs/lib/asan_halts_any_exit/A/TopA_final.v, SHA-256
   ded0c46c3a99d283b3668a3be16742e4ef7f556c2ae45e38c77761de9bd970b8: its loads are in part those of TopA_cert.v;
   s3s_rc has the premises and the proof of halts_asan_rc_lim, with s3s_A_of in place of halts_A_lim, and concludes
   S3s_stmt; target_run uses it as halts_asan_lim uses that theorem; the rest of both files is left out; files that
   nothing here uses are no longer loaded. *)
(** * Once.TargetRun: every run of the ASan build's program realizes [Spec.Canon.canonT]

    [TopLevelA.S3s_stmt] says that every run realizes [canonT] of its input; [T_canon] gives the trace set and that no
    run ends in an error.  The proof is the walk of the halting theorem, read for what the program writes:
    [TopA.s3s_A_of] at the start-up certificate of this build, and then at the contracts of [TargetHalts]. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesA AsanStartup
  StartupHSAsan StartupPlanAsan AsanStartupCert AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA TopA_cert TopA_final.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require TargetHalts.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

Theorem s3s_rc : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  S3s_stmt Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs.
Proof.
  intros RC FUZZ CKX.
  exact (s3s_A_of IT0 IT0_ok HS_asan727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes HS_asan727_ok RC rta_io FUZZ CKX).
Qed.

Theorem target_run : TargetSafeR.NoCkFail ->
  S3s_stmt Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs.
Proof.
  intros NOCK.
  exact (s3s_rc TargetHalts.RCA (fuzz_one_closedC TargetHalts.RCA TargetHalts.U2W NOCK) (ckexit_closedC TargetHalts.RCA)).
Qed.
