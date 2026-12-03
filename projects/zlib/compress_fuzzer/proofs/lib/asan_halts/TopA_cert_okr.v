(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/A/TopA_cert.v of this fuzz target: the ASan halting realization read with the exit set narrowed to statuses 0 and 2. *)
(** * TopA_cert_okr: [TopA_cert.halts_asan_rc_lim] with the exit set narrowed to [Exits.ok_or_refused]

    The same realization ([TopA.s3r_A_lim], at the arguments of [halts_A_lim] in [halts_asan_rc_lim]) read through
    [HaltsS3rOkr.halts_of_S3r_okr], under the no-check-failure premise. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_compress_fuzzer_asan.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesA AsanStartup
  StartupHSAsan StartupPlanAsan AsanStartupCert AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Spec.ProgNoEnomem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.A Require Import TopA_cert.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts Require Import HaltsS3rOkr.

Theorem halts_asan_rc_lim_okr : TargetSafeR.NoCkFail -> rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
      (mkImage Tgt_compress_fuzzer_asan.M.loaded_segments Tgt_compress_fuzzer_asan.M.init_pc Tgt_compress_fuzzer_asan.M.phdrs) lim en inp.
Proof.
  intros NOCK RC FUZZ CKX lim Hlim en inp He Hi.
  exact (halts_of_S3r_okr NOCK _ _ _ lim
           (s3r_A_lim IT0 IT0_ok HS_asan727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes
              HS_asan727_ok RC rta_io FUZZ CKX lim Hlim)
           en inp He Hi).
Qed.
