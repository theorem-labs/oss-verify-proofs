(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_both.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanTablesB AsanStartupB
  StartupHSBoth StartupPlanBoth BothStartupCert AsanRenumLarge StartupPlanBoth727 StartupHSBothLarge727.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import RT_iface RT_rep D_libiface I_iodefs L_libA TopA_iodefs RT_io TopA_start TopA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require Import ProofBase TopLevelA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require Spec.ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TopB_cert () := "K47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA9hs_all_okI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=StartupHSBoth9HS_both_0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=StartupHSBoth<HS_both_1000C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=StartupHSBoth<HS_both_2000C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=StartupHSBoth<HS_both_3000I47Corelib4Init9Datatypes6option00C47Corelib4Init5Logic7f_equalC47Corelib4Init5Logic6eq_indK47Corelib4Init9Datatypes6option01I:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP3acs00C56Stdlib5Arith8PeanoNat3Nat3eqbK47Corelib4Init9Datatypes6option02C47Corelib4Init5Logic9False_indc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert=hs_if_some_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=StartupHSBoth7HS_bothK47Corelib4Init9Datatypes3nat02I47Corelib4Init9Datatypes3nat00K47Corelib4Init9Datatypes3nat01c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert:hs_ok_3000c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert:hs_ok_2000c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert:hs_ok_1000c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert7hs_ok_0I47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface<rt_contracts00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;TopA_iodefs9io_constsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:D_libiface<fuzz_one_cpsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA8s3s_A_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert3IT0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert6IT0_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?StartupPlanBoth<startup_planC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert=startup_shapeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert3KC0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert5BFUELC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert4FUELC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?BothStartupCert<startup_certc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_certCstartup_shape_holesc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert:HS_both_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6RT_rep3RTAK47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8I_iodefs8OUT_repAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8I_iodefs8ERR_repAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8I_iodefs6IO_FPAC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopAAbase_asan_of_certC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec<ProgNoEnomemCprog_no_enomem_P_2GC89OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only9ProofBase;impl_P_stmtc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert5s3s_BC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5RT_io6rta_ioc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9TopB_cert<base_both_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA;halts_A_lim".
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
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
Proof.
ltac2:(KReplay.run1 (kr_t_TopB_cert ()) [] "p'0h01Hh12Prh22chh32H0h41Ph52Psh61bi001bh71eh81rh91si011ai021op;1p;3p;6p;7p;2g00:5R0j15Tg001jj30Tg00:Wj62Tg00;4j74Tg00;Pj23Tg00<2R1f0R2'3p=1p-0\1g002DR3%51R4f4R5f2R6O1f1R7#19046f6R8P6O1[P3P4f5R9%15R:f3R;n0110000020000%16504P3P3P4P2%18R3P9n0110000020000=04:f9R<P9O1]0P8%19%1;R;504P4P1P0P1P1P2P2f7R0n10110200021010100X74P3P:P2E2A0185A0109P1f8R9%129049f<P7O1R7[P7]1X21%199040f;P<O1[P8W1P8P2P5F4W0P2O1b3W0A045;P6P2O1W0n0110000020000P2O1W0W1W5X21W8X91W6W4o"). Qed.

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
Proof.
ltac2:(KReplay.run1 (kr_t_TopB_cert ()) [] "p;2g0000j20Tg002Dg002d'0o"). Qed.

Theorem s3s_B : rt_contracts RTA -> (forall Σ m, ART RTA Σ m -> io_consts m) -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  S3s_stmt Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs.
Proof.
  intros RC IOC FUZZ.
  exact (s3s_A_of IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes HS_both727_ok RC IOC FUZZ).
Qed.

Theorem base_both_of : rt_contracts RTA -> (forall Σ m, ART RTA Σ m -> io_consts m) -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  impl_P_stmt ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_example_large_fuzzer_repro.M.loaded_segments Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs).
Proof.
  intros RC IOC FUZZ IMPLP.
  exact (base_asan_of_cert IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes HS_both727_ok RC IOC FUZZ IMPLP
           Spec.ProgNoEnomem.prog_no_enomem_P_2G).
Qed.

Theorem s3s_B_rc : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  S3s_stmt Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs.
Proof.
  intros RC FUZZ.
  exact (s3s_B RC rta_io FUZZ).
Qed.

Theorem base_both_rc : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A -> impl_P_stmt ->
  strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage Src_zlib_example_large_fuzzer_repro.M.loaded_segments Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs)
    (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs).
Proof.
  intros RC FUZZ IMPLP.
  exact (base_both_of RC rta_io FUZZ IMPLP).
Qed.

Theorem halts_both_rc_lim : rt_contracts RTA -> fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A ->
  forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs) lim en inp.
Proof.
  intros RC FUZZ.
  exact (halts_A_lim IT0 IT0_ok HS_both727 startup_plan727 startup_shape KC0 BFUEL FUEL startup_cert startup_shape_holes HS_both727_ok RC rta_io FUZZ).
Qed.

