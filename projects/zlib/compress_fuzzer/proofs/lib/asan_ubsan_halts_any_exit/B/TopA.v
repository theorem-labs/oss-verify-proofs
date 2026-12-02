(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the top level over the launch input ProcInput and the CONFIG_RSEQ flag). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/TopA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 75 of its 116 lines of code are new or changed and 109 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_iface D_defs D_libiface I_iodefs X_xdefs L_libA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec.
Local Instance topa2_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound
  AsanPlanCore AsanPlan AsanPlanSound AsanPlanImagesB AsanInit AsanTablesB AsanStartupB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import HandoffKit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import HandoffStart HandoffImage HandoffArgv HandoffCLX HandoffA RT_state RT_rep RT_init RT_init_mem HandoffRT HandoffLIB TopA_iodefs TopA_io TopA_start.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import TopLevel Obligations ProofBase TopLevelA TopHaltsA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ProgDetIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Image Stage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Definition hs_all_ok (rz : Z) (ch : acs) : bool :=
  (Z.eqb (pc ch) a_main && hs_start_ok rz ch && hs_rt_ok ASAN_B ch && hs_lib_ok ch)%bool.

Lemma asan_segtop : img_hi ASAN_B = SEGTOP_A.
Proof. reflexivity. Qed.
Lemma asan_shoff : shadow_off ASAN_B = SHB.
Proof. reflexivity. Qed.
Lemma asan_nresx : (n_resx ASAN_B <= 2)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Lemma asan_resxb : resx_bytes ASAN_B <= 81920.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma asan_lim : AsanInit.LIMIT = VMLIMIT.
Proof. reflexivity. Qed.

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
  Hypothesis CKX : ckexit_contract RTA OUT_repA ERR_repA (D_trdefs.XCB XENVA XENV_FPA).

  Lemma topA_holes : forall (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte)) (fs : Fs.Fs)
      (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue) (nof sigm : word) (abt : bool)
      (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool),
    valid_sp sp -> valid_argv argv -> valid_envp envp -> entry_stack_fits sp argv envp ->
    valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef) ->
    APS.holes_stmt ASEGS (vdso_segments (recorded_kernel kb) sp mbase) ASAN_B NX0 AsanInit.LIMIT (HS_both (rseq_z (kb_rseq kb)))
               (SINV0 APH Tgt_compress_fuzzer_both.M.init_pc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                      nof sigm abt urnd kb efn sigdef)
               (argH0 sp rdraw argv envp kb efn)
               (fun _ _ fs' => canonT (argv_Z argv) fs') fs.
  Proof using HS_ok RC IOC FUZZ CKX.
    intros sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef
           Hsp Hva Hve Hfit Hvl Hlau.
    intros h ch Hh E R FULL model HC.
    pose proof (HS_ok (kb_rseq kb) h ch Hh) as HT. unfold hs_all_ok in HT.
    apply andb_prop in HT as [HT HTL]. apply andb_prop in HT as [HT HTR]. apply andb_prop in HT as [Hpc HTS].
    apply Z.eqb_eq in Hpc. rewrite Hpc. cbv beta.
    pose proof HC as Hfs. apply APS.co_fs in Hfs. rewrite Hfs.
    exact (hs_hole_rt ASAN_B NX0 AsanInit.LIMIT fs APH Tgt_compress_fuzzer_both.M.init_pc sp rdraw brk0 mbase argv envp fs stdin
             uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve Hfit Hvl Hlau asan_in_hull asan_hull_ok
             asan_segtop asan_shoff asan_lim asan_nresx asan_resxb E ch R FULL model HC HTS HTR LIB_A
             (hs_lib ASAN_B NX0 AsanInit.LIMIT _ _ fs asan_in_hull asan_hull_ok
                (argH0_high Tgt_compress_fuzzer_both.M.init_pc sp rdraw argv envp Hsp Hva kb efn)
                E ch R FULL model HC HTL)
             (canonT (argv_Z argv) fs) (main_rta RC IOC FUZZ CKX argv fs Hva)
             (vdso_segments (recorded_kernel kb) sp mbase) (tail_ok_vdso (recorded_kernel kb) sp mbase)).
  Qed.

  Theorem s3s_A_of : S3s_stmt Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs.
  Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ CKX.
    intros en inp Hve Hvi.
    exact (asan_startup_gen IT0 IT0_ok HS_both startup_plan startup_shape KC0 BFUEL FUEL startup_cert Hshape
             (fun argv fs => canonT (argv_Z argv) fs) (fun argv fs => canonT_nil (argv_Z argv) fs) topA_holes en inp Hve (valid_input_either_of_valid_input _ Hvi)).
  Qed.

  Theorem base_asan_of_cert : TargetSafeR.NoCkFail ->
    impl_P_stmt ->
    prog_no_enomem_stmt Image.psegs Stage.pstage Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs SanitizerBudgets.lim_source ->
    strong_universal_error_free_T_scfg_budgets FOCore.alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
      (mkImage Src_zlib_compress_fuzzer_repro.M.loaded_segments Src_zlib_compress_fuzzer_repro.M.init_pc Src_zlib_compress_fuzzer_repro.M.phdrs)
      (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs).
  Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ CKX.
    intros NoCk HP Hne. exact (error_free_of_S3s_budgets _ _ _ NoCk HP Hne s3s_A_of).
  Qed.
  Theorem s3r_A_lim : forall lim, AsanInit.LIMIT <= lim ->
    S3r_stmt Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs lim.
  Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ CKX.
    intros lim Hlim en inp Hve Hvi.
    exact (asan_startup_lim IT0 IT0_ok HS_both startup_plan startup_shape KC0 BFUEL FUEL startup_cert Hshape
             (fun argv fs => canonT (argv_Z argv) fs) (fun argv fs => canonT_nil (argv_Z argv) fs) topA_holes
             lim Hlim en inp Hve (valid_input_either_of_valid_input _ Hvi)).
  Qed.

  Theorem halts_A_lim :
    forall lim, AsanInit.LIMIT <= lim -> forall en inp,
      valid_entry (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs) en inp ->
      valid_input inp ->
      must_exit_in_scfg FOCore.alloc_forced_cfg AnyExit.codes
        (mkImage Tgt_compress_fuzzer_both.M.loaded_segments Tgt_compress_fuzzer_both.M.init_pc Tgt_compress_fuzzer_both.M.phdrs) lim en inp.
  Proof using IT0_ok startup_cert Hshape HS_ok RC IOC FUZZ CKX.
    intros lim Hlim en inp Hve Hvi.
    exact (halts_of_S3r _ _ _ lim (s3r_A_lim lim Hlim) en inp Hve Hvi).
  Qed.
End Cert.
