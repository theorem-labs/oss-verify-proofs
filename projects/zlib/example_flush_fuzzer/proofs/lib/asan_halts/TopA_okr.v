(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_agrees_alloc_forced_only/A/TopA_cert.v and A/TopA_final.v, their halting chain with the exit set narrowed to exit 0 or 2. *)
(** * TopA_okr: the ASan build halts with status 0 or 2 (the chain of [A.TopA_cert] and [A.TopA_final]).

    [TopA.halts_A_lim] is [TopHaltsA.halts_of_S3r] at [TopA.s3r_A_lim]; here the same startup realization
    [s3r_A_lim], with the same arguments as [TopA_cert.halts_asan_rc_lim], goes through
    [HaltsOkrA.halts_of_S3r_okr].  The fuzz entry and the check-exit contract are [TopA_final]'s. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_flush_fuzzer_asan.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_example_flush_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesA AsanStartup
  StartupHSAsan StartupPlanAsan AsanStartupCert AsanRenumLarge StartupPlanAsan727 StartupHSAsanLarge727.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only Require Spec.ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import TopA_cert.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require TopA_final TopA_members.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_halts Require HaltsOkrA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

Theorem halts_asan_rc_lim_okr : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_flush_fuzzer_asan.M.loaded_segments Tgt_example_flush_fuzzer_asan.M.init_pc Tgt_example_flush_fuzzer_asan.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
      (mkImage Tgt_example_flush_fuzzer_asan.M.loaded_segments Tgt_example_flush_fuzzer_asan.M.init_pc Tgt_example_flush_fuzzer_asan.M.phdrs) lim en inp.
Proof.
  intros RC FUZZ CKX lim Hlim en inp He Hi.
  exact (HaltsOkrA.halts_of_S3r_okr _ _ _ lim
           (s3r_A_lim IT0 IT0_ok HS_asan727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes
              HS_asan727_ok RC rta_io FUZZ CKX lim Hlim)
           en inp He Hi).
Qed.

Theorem halts_asan_lim_okr : forall RC : rt_contracts RTA,
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_flush_fuzzer_asan.M.loaded_segments Tgt_example_flush_fuzzer_asan.M.init_pc Tgt_example_flush_fuzzer_asan.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
      (mkImage Tgt_example_flush_fuzzer_asan.M.loaded_segments Tgt_example_flush_fuzzer_asan.M.init_pc Tgt_example_flush_fuzzer_asan.M.phdrs) lim en inp.
Proof.
  intros RC.
  exact (halts_asan_rc_lim_okr RC (TopA_members.fuzz_one_membersF RC) (TopA_final.ckexit_closedF RC)).
Qed.

Theorem halts_asan_okr : forall RC : rt_contracts RTA,
  halts_allowed_T_scfg FOCore.alloc_forced_cfg OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_example_flush_fuzzer_asan.M.loaded_segments Tgt_example_flush_fuzzer_asan.M.init_pc Tgt_example_flush_fuzzer_asan.M.phdrs).
Proof.
  intros RC en inp Hve Hvi.
  exact (halts_asan_lim_okr RC source_alloc_limit LIMIT_le_source en inp Hve Hvi).
Qed.
