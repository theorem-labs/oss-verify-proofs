(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/PrintfFormats.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 56 of its 73 lines of code are new or changed and 84 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesB AsanStartupB
  StartupHSBoth StartupPlanBoth BothStartupCert AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Spec.ProgNoEnomem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.

Lemma hs_ok_0_r0 : hs_all_ok (rseq_z false) HS_both727_0_r0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hs_ok_0_r1 : hs_all_ok (rseq_z true) HS_both727_0_r1 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hs_ok_1000_r0 : hs_all_ok (rseq_z false) HS_both727_1000_r0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hs_ok_1000_r1 : hs_all_ok (rseq_z true) HS_both727_1000_r1 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hs_ok_2000_r0 : hs_all_ok (rseq_z false) HS_both727_2000_r0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hs_ok_2000_r1 : hs_all_ok (rseq_z true) HS_both727_2000_r1 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hs_ok_3000_r0 : hs_all_ok (rseq_z false) HS_both727_3000_r0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma hs_ok_3000_r1 : hs_all_ok (rseq_z true) HS_both727_3000_r1 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hs_if_some_ok : forall (P : acs -> Prop) (b : bool) (s : acs) (r : option acs) (ch : acs),
  P s -> (r = Some ch -> P ch) -> (if b then Some s else r) = Some ch -> P ch.
Proof. intros P b s r ch Ps Pr H. destruct b; [injection H as <-; exact Ps | exact (Pr H)]. Qed.

Lemma HS_both727_ok : forall b h ch, HS_both727 (rseq_z b) h = Some ch -> hs_all_ok (rseq_z b) ch = true.
Proof.
  intros b h ch H. unfold HS_both727 in H.
  destruct (Nat.eqb h 3000); [injection H as <-; destruct b; unfold rsel; [exact hs_ok_3000_r1| exact hs_ok_3000_r0]|].
  destruct (Nat.eqb h 2000); [injection H as <-; destruct b; unfold rsel; [exact hs_ok_2000_r1| exact hs_ok_2000_r0]|].
  destruct (Nat.eqb h 1000); [injection H as <-; destruct b; unfold rsel; [exact hs_ok_1000_r1| exact hs_ok_1000_r0]|].
  destruct (Nat.eqb h 0); [injection H as <-; destruct b; unfold rsel; [exact hs_ok_0_r1| exact hs_ok_0_r0]|].
  discriminate H.
Qed.

Lemma startup_shape_holes : holes_only startup_shape = true.
Proof. reflexivity. Qed.

Theorem base_both_of : rt_contracts RTA -> (forall Σ m, ART RTA Σ m -> io_consts m) -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  TargetSafeR.NoCkFail ->
  impl_P_stmt ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs).
Proof.
  intros RC IOC FUZZ CKX NoCk IMPLP.
  exact (base_asan_of_cert IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes HS_both727_ok
           RC IOC FUZZ CKX NoCk IMPLP Spec.ProgNoEnomem.prog_no_enomem_P_2G).
Qed.

Theorem base_both_rc : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A -> ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) -> TargetSafeR.NoCkFail -> impl_P_stmt ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs)
    (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs).
Proof. intros RC FUZZ CKX NoCk IMPLP. exact (base_both_of RC rta_io FUZZ CKX NoCk IMPLP). Qed.

Theorem halts_both_rc_lim : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB X_xdefs.XENVA X_xdefs.XENV_FPA) ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros RC FUZZ CKX.
  exact (halts_A_lim IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes
           HS_both727_ok RC rta_io FUZZ CKX).
Qed.
