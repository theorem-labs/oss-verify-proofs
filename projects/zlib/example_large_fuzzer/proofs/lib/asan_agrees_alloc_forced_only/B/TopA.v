(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_both.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_iface D_defs D_libiface I_iodefs X_xdefs L_libA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec.
Local Instance topa2_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanImagesB AsanInit AsanTablesB AsanStartupB.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import HandoffKit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import HandoffStart HandoffImage HandoffArgv HandoffCLX HandoffA RT_state RT_rep RT_init RT_init_mem HandoffRT HandoffLIB TopA_iodefs TopA_io TopA_start.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel Obligations ProofBase TopLevelA TopHaltsA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ProgDetIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Image Stage.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_example_large_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TopA () := "C4ELinuxProcessSemantics?LinuxProcessSem2Fs2FsC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init5Logic2eq01I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface8SEGTOP_AC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_state7VMLIMITK47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes4list00C4ELinuxProcessSemantics?LinuxProcessSem3Run8valid_spC4ELinuxProcessSemantics?LinuxProcessSem3Run:valid_argvC4ELinuxProcessSemantics?LinuxProcessSem3Run:valid_envpC4ELinuxProcessSemantics?LinuxProcessSem3Run@entry_stack_fitsI47Corelib4Init9Datatypes6option00K47Corelib4Init9Datatypes6option01I47Corelib4Init5Logic2eq00K47Corelib7Numbers7BinNums8positive01C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanInit5SINV0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanInit5argH0I:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS5cs_ok00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA9hs_all_okC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8HandoffA;hs_start_okC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:HandoffLIB9hs_lib_okC47Corelib4Init9Datatypes9andb_propI47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP2pcC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS6cfg_ofC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec4Prog6argv_ZC4ELinuxProcessSemantics?LinuxProcessSem5State4m_fsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon6canonTC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z6eqb_eqC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanInit:argH0_highC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:HandoffLIB6hs_libC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7TopA_io8main_rtaC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS5co_fsC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlanSound3APS:holes_stmtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B;RT_init_mem8hs_rt_okI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS7SpinAlg9srealizes00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B9HandoffRT:hs_hole_rtI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Layout6a_mainC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS;AsanTablesB6ASAN_BC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB5ASEGSC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP3NX0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanInit5LIMITC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB3APHC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB<asan_in_hullC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS?AsanPlanImagesB<asan_hull_okc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA;asan_segtopc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA:asan_shoffc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA8asan_limC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6L_libA5LIB_AK47Corelib7Numbers7BinNums8positive03I4ELinuxProcessSemantics?LinuxProcessSem;StackLayout9EntryDraw00I47Corelib4Init9Datatypes3nat00I:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS8AsanPlan2AP3acs00I:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only2AS:AxSymExec33AX23env00I4ELinuxProcessSemantics?LinuxProcessSem5State5Model00K4ELinuxProcessSemantics?LinuxProcessSem<MemImageType5Image01C4ELinuxProcessSemantics?LinuxProcessSem3Run;valid_entryC4ELinuxProcessSemantics?LinuxProcessSem3Run;valid_inputC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec5Canon:canonT_nilC4ELinuxProcessSemantics?LinuxProcessSem3RunQvalid_input_either_of_valid_inputC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:TopA_start@asan_startup_genC89OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only9TopLevelA8S3s_stmtI4ELinuxProcessSemantics?LinuxProcessSem3Run9ExecEntry00I4ELinuxProcessSemantics?LinuxProcessSem5State9ProcInput00C79OSSVerify4zlibDexample_large_fuzzer6images9AsanUbsan1M?loaded_segmentsC79OSSVerify4zlibDexample_large_fuzzer6images9AsanUbsan1M7init_pcC79OSSVerify4zlibDexample_large_fuzzer6images9AsanUbsan1M5phdrsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA:topA_holesC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:TopA_start@asan_startup_limC89OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only9TopHaltsA8S3r_stmtC4ELinuxProcessSemanticsEEquivalenceDefinition8MustExit<must_exit_inC4ELinuxProcessSemanticsEEquivalenceDefinition8MustExitAmust_exit_in_scfgc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA9s3r_A_limC89OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only9TopHaltsA<halts_of_S3rC47Corelib4Init5Logic5proj2C5ELinuxProcessSemanticsEEquivalenceDefinition<HaltsAllowed7AnyExit5codesC4ELinuxProcessSemantics?LinuxProcessSem3Run<may_fail_cfgc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA;halts_A_limC4ELinuxProcessSemantics?LinuxProcessSem5StateBtarget_alloc_limitC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B:TopA_start?LIMIT_le_targetC89OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only9TopHaltsADhalts_budgets_of_S3rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only4Spec<ProgDetIfaceCprog_no_enomem_stmtC89OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only9TopLevelAIerror_free_of_S3s_budgetsC89OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only9ProofBase;impl_P_stmtC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Image5psegsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Stage6pstageC79OSSVerify4zlibDexample_large_fuzzer6images5Plain1M7init_pcC79OSSVerify4zlibDexample_large_fuzzer6images5Plain1M5phdrsC5ELinuxProcessSemanticsEEquivalenceDefinition;Equivalence@SanitizerBudgets:lim_sourcec99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B4TopA8s3s_A_of".
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Definition hs_all_ok (rz : Z) (ch : acs) : bool :=
  (Z.eqb (pc ch) a_main && hs_start_ok rz ch && hs_rt_ok ASAN_B ch && hs_lib_ok ch)%bool.

Lemma asan_segtop : img_hi ASAN_B = SEGTOP_A.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA ()) [] "p;2p10000p4p70p1000^p4p710p8g001<j20Tg001Vg0024'0o"). Qed.
Lemma asan_shoff : shadow_off ASAN_B = SHB.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA ()) [] "p;2g001<j20Tg001Vg003W'0o"). Qed.
Lemma asan_nresx : (n_resx ASAN_B <= 2)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma asan_resxb : resx_bytes ASAN_B <= 81920.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma asan_lim : AsanInit.LIMIT = VMLIMIT.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA ()) [] "p;2g001<j20Tg001Vg0053'0o"). Qed.

Section Cert.

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.
  Variable HS_both : Z -> nat -> option acs.
  Variable startup_plan : Z -> plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert : forall b : bool,
    check ASEGS IT0 ASAN_B NX0 AsanInit.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_both (rseq_z b)) KC0 BFUEL FUEL None (asan_b_init (rseq_z b))
          (startup_plan (rseq_z b))
    = COk startup_shape.
  Hypothesis Hshape : holes_only startup_shape = true.
  Hypothesis HS_ok : forall b h ch, HS_both (rseq_z b) h = Some ch -> hs_all_ok (rseq_z b) ch = true.

  Hypothesis RC : rt_contracts RTA.
  Hypothesis IOC : forall Σ m, ART RTA Σ m -> io_consts m.
  Hypothesis FUZZ : fuzz_one_cps RTA OUT_repA ERR_repA IO_FPA LIB_A.

  Lemma topA_holes : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte)) (fs : Fs.Fs)
      (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue) (nof sigm : word) (abt : bool)
      (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp argv envp ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    APS.holes_stmt ASEGS (vdso_segments (recorded_kernel kb) sp mbase) ASAN_B NX0 AsanInit.LIMIT (HS_both (rseq_z (kb_rseq kb)))
               (SINV0 APH Tgt_example_large_fuzzer_both.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                      nof sigm abt urnd kb efn sigdef)
               (argH0 sp rdraw argv envp kb efn)
               (fun _ _ fs' => canonT (argv_Z argv) fs') fs.
Proof using HS_ok RC IOC FUZZ.
    intros sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef
           Hsp Hva Hve Hfit Hvl Hlau.
    intros h ch Hh E R FULL model HC.
    pose proof (HS_ok (kb_rseq kb) h ch Hh) as HT. unfold hs_all_ok in HT.
    apply andb_prop in HT as [HT HTL]. apply andb_prop in HT as [HT HTR]. apply andb_prop in HT as [Hpc HTS].
    apply Z.eqb_eq in Hpc. rewrite Hpc. cbv beta.
    pose proof HC as Hfs. apply APS.co_fs in Hfs. rewrite Hfs.
    exact (hs_hole_rt ASAN_B NX0 AsanInit.LIMIT fs APH Tgt_example_large_fuzzer_both.M.init_pc sp rdraw brk0 mbase argv envp fs stdin
             uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve Hfit Hvl Hlau asan_in_hull asan_hull_ok
             asan_segtop asan_shoff asan_lim asan_nresx asan_resxb E ch R FULL model HC HTS HTR LIB_A
             (hs_lib ASAN_B NX0 AsanInit.LIMIT _ _ fs asan_in_hull asan_hull_ok
                (argH0_high Tgt_example_large_fuzzer_both.M.init_pc sp rdraw argv envp Hsp Hva kb efn)
                E ch R FULL model HC HTL)
             (canonT (argv_Z argv) fs) (main_rta RC IOC FUZZ argv fs Hva)
             (vdso_segments (recorded_kernel kb) sp mbase) (tail_ok_vdso (recorded_kernel kb) sp mbase)).
  Qed.

  Theorem s3s_A_of : S3s_stmt Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs.
Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ.
  intros en inp Hve Hvi.
  exact (asan_startup_gen IT0 IT0_ok HS_both startup_plan startup_shape KC0 BFUEL FUEL startup_cert Hshape
           (fun argv fs => canonT (argv_Z argv) fs) (fun argv fs => canonT_nil (argv_Z argv) fs) topA_holes
           en inp Hve (valid_input_either_of_valid_input _ Hvi)).
Qed.

  Theorem s3r_A_lim : forall lim, AsanInit.LIMIT <= lim ->
    S3r_stmt Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs lim.
Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ.
  intros lim Hlim en inp Hve Hvi.
  exact (asan_startup_lim IT0 IT0_ok HS_both startup_plan startup_shape KC0 BFUEL FUEL startup_cert Hshape
           (fun argv fs => canonT (argv_Z argv) fs) (fun argv fs => canonT_nil (argv_Z argv) fs) topA_holes
           lim Hlim en inp Hve (valid_input_either_of_valid_input _ Hvi)).
Qed.

  Theorem halts_A_lim : forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs) lim en inp.
Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ.
  intros lim Hlim en inp Hve Hvi.
  exact (halts_of_S3r _ _ _ lim (s3r_A_lim lim Hlim) en inp Hve Hvi).
Qed.

  Theorem halts_A_of_cert : forall en inp,
    valid_entry (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs) en inp ->
    valid_input inp ->
    must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
      (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs) target_alloc_limit en inp.
Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ.
  exact (halts_A_lim target_alloc_limit LIMIT_le_target).
Qed.

  Theorem halts_budgets_A_of_cert :
    halts_allowed_T_scfg_budgets FOCore.alloc_forced_cfg target_alloc_limit AnyExit.codes
      (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs).
Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ.
  exact (halts_budgets_of_S3r _ _ _ target_alloc_limit (s3r_A_lim target_alloc_limit LIMIT_le_target)).
Qed.

  Theorem base_asan_of_cert :
    impl_P_stmt ->
    prog_no_enomem_stmt Image.psegs Stage.pstage Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs SanitizerBudgets.lim_source ->
    strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
      (mkImage Src_zlib_example_large_fuzzer_repro.M.loaded_segments Src_zlib_example_large_fuzzer_repro.M.init_pc Src_zlib_example_large_fuzzer_repro.M.phdrs)
      (mkImage Tgt_example_large_fuzzer_both.M.loaded_segments Tgt_example_large_fuzzer_both.M.init_pc Tgt_example_large_fuzzer_both.M.phdrs).
Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ.
ltac2:(KReplay.run1 (kr_t_TopA ()) ["Cert"] "h02HPh13Hnep;5p;6g01Xnj51Tg01Zcj60Tg01\Vg01^;g01_Zg01a:g01b7g01c2D1g01Blg01D5g01E6f1f0g01dHE0W1W0o"). Qed.
End Cert.
