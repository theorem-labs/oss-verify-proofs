(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_example_dict_fuzzer_both.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_example_dict_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_malcore_stmt RT_refillstmt RT_sys_stmt RT_sys_fixed
  RT_sys_grant RT_sys_madvise RT_sys_munmap RT_refill RT_contracts RT_malsec RT_freestmt RT_drain_ldefs RT_drain_istmt RT_drain_fin
  RT_freeFin RT_dsec RT_io I_iodefs L_libA D_libiface TopA_io Zlib_iface Zd_h_ifaceA Zd_needsA Zh_closed N_calz N_needsD D_trdefs X_xdefs TopB_cert.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_TopB_final () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;Zd_h_ifaceA9zlib_okDAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface8rc_factsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B7TopA_io7rta_drvC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6N_calz>rta_calloc_secC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8N_needsD=zd_needsA_RTAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9Zh_closed@fuzz_one_of_zlibC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B6RT_rep3RTAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs8OUT_repAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs8ERR_repAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs6IO_FPAc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:TopB_final3RCAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs8OUT_locAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs8ERR_locAC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B8I_iodefs7IO_imgAI99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:Zlib_iface6zrepsA00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B5RT_io6rta_ioC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<RT_sys_grant=grant_node_okC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B<RT_sys_fixedCfixed_commit_pab_okc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B:TopB_final<fuzz_one_zdBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9TopB_cert<base_both_rcC89OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit9ProofBase;impl_P_stmtC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B9TopB_cert8s3s_B_rcC89OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit9TopLevelAAerror_free_of_S3sC79OSSVerify4zlibCexample_dict_fuzzer6images9AsanUbsan1M?loaded_segmentsC79OSSVerify4zlibCexample_dict_fuzzer6images9AsanUbsan1M7init_pcC79OSSVerify4zlibCexample_dict_fuzzer6images9AsanUbsan1M5phdrsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit4Spec<ProgNoEnomem@prog_no_enomem_P".
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition RCA : rt_contracts RTA :=
  rta_contracts (refill_ok fixed_commit_ok) (mal_core_sec grant_node_ok fixed_commit_pab_ok)
                (rta_free (drain_ok fixed_commit_ok ((fun MN AN p HOK => item_sec_ok p MN AN HOK) munmap_ok madvise_ok)) fixed_commit_ok).

Theorem fuzz_one_zdB : forall R : zrepsA, zlib_okDA RTA R -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A.
Proof.
ltac2:(KReplay.run1 (kr_t_TopB_final ()) [] "h01Rh13ZOKp;2p;3p;<g0000j26Tg001Rj25Tg0030j20Tg004Lj21Tg005nj34Tg007Ql<3Tg0098R0g00:Og00;mg00=Kf3g00>gR1f2g00@Bg00A`g00C>f1R2f0R3M<3p=2g00D[1603P21501g00F;R0'0P3g00GTg00I;'19410C2W1W0o"). Qed.

Lemma ckexit_closedD : forall RC : rt_contracts RTA, ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB XENVA XENV_FPA).
Proof. intros _. exact ck_unused_i. Qed.

Theorem base_both : forall R : zrepsA, zlib_okDA RTA R -> impl_P_stmt ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc Src_zlib_example_dict_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs).
Proof.
  intros R ZOK IMPLP.
  exact (base_both_rc RCA (fuzz_one_zdB R ZOK) (ckexit_closedD RCA) IMPLP).
Qed.

Theorem base_both_pinned : forall R : zrepsA, zlib_okDA RTA R -> impl_P_stmt ->
  strong_universal_error_free_T_scfg FOCore.alloc_forced_cfg
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc Src_zlib_example_dict_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs).
Proof.
  intros R ZOK IMPLP.
  exact (error_free_of_S3s _ _ _ IMPLP OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.ProgNoEnomem.prog_no_enomem_P
           (s3s_both_of RCA OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.RT_io.rta_io (fuzz_one_zdB R ZOK) (ckexit_closedD RCA))).
Qed.

Theorem halts_both_lim : forall R : zrepsA, zlib_okDA RTA R ->
  forall lim, (AsanInit.LIMIT <= lim)%Z -> forall en inp,
    valid_entry (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_example_dict_fuzzer_both.M.loaded_segments Tgt_example_dict_fuzzer_both.M.init_pc Tgt_example_dict_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros R ZOK. exact (halts_both_rc_lim RCA (fuzz_one_zdB R ZOK) (ckexit_closedD RCA)).
Qed.
