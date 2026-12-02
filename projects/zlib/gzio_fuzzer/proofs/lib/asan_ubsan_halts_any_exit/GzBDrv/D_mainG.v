(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_main.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 22 of its 71 lines of code are new or changed and 127 lines of the source are left out. *)
(** * GzBDrv.D_mainG — gzio's driver walk from main's entry realizes [T_gz]

    A/D_main's [main_realizesA] on gzio's run: MainSkelG's skeleton, compress's walks for the usage, open-failed,
    directory and cannot-open branches (A/D_usage, D_open, D_dir, unchanged: they run before any harness call), the
    input's open at forced_only (GzBDrv/D_openG), and gzio's file branch [FILE_G] (GzBDrv/D_fileG: the read loop,
    the header checks and target_run's calls of gzio's harness). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import MainSkel. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import D_usage D_open D_dir D_trpro D_main.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT MainSkelG D_openG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section MainG.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
(** One call's result and the file system it leaves ((A1); at the instance, GzM/MUniqH's [call_abs] / [fs_end]). *)
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis RDIR : read_icontract_dir RT.
Hypothesis FPR : fprintf_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis OPCF : open_contract_fo RT.
Hypothesis OPR : open_refused_contract RT.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis VARGV : valid_argv argvb.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

(** gzio's file branch (GzBDrv/D_fileG). *)
Hypothesis FILE_G : Z.of_nat (length argvb) = 2 -> forall data, open_class (nth 1 (argv_Z argvb) []) fs = OCFile data ->
  cpsE bsegs (OPENED RT OUT_rep ERR_rep XENV LIB argvb fs)
    (evws (ct_chunks (fst (gz_file_trace rc_of fs_of (map bv_unsigned data) fs))))
    (EXIT (snd (gz_file_trace rc_of fs_of (map bv_unsigned data) fs))
          (ct_code (fst (gz_file_trace rc_of fs_of (map bv_unsigned data) fs)))).

Theorem main_realizesG : forall c, START RT OUT_rep ERR_rep XENV LIB argvb fs c -> rz bsegs c (T_gz rc_of fs_of argvb fs).
Proof using All.
  intros c HS. eapply rz_conseq'; [| apply t_eq_sym, T_gz_shape].
  apply (main_realizes_g bsegs rc_of fs_of (argv_Z argvb) fs (START RT OUT_rep ERR_rep XENV LIB argvb fs)
           (OPEN RT OUT_rep ERR_rep XENV LIB argvb fs) (FAILED RT OUT_rep ERR_rep XENV LIB argvb fs)
           (OPENED RT OUT_rep ERR_rep XENV LIB argvb fs) EXIT); [| | | | | | | | exact HS].
  - intros fs' code c' (A & Pm & PM & HA & HPm & HPM).
    exact (ast_exit bsegs SEGTOP_A asegs_wx asegs_below A Pm PM c' (Z_to_bv 64 code) fs' HA HPm HPM).
  - intros HL. rewrite length_argv_Z in HL.
    exact (usage_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs AF AF_DRV FPR EXC VARGV OUT_loc ERR_loc XENV_loc LIB_loc
             IO_img XENV_img HL).
  - intros HL. rewrite length_argv_Z in HL.
    exact (to_open_cps RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs AF OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img HL).
  - intros HL HCL. rewrite length_argv_Z in HL.
    exact (open_fail_cps RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs AF AF_DRV OPR VARGV OUT_loc ERR_loc XENV_loc LIB_loc
             IO_img XENV_img HL HCL).
  - intros HL HCL. rewrite length_argv_Z in HL.
    exact (open_cps_fo RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs AF AF_DRV OPCF VARGV OUT_loc ERR_loc XENV_loc LIB_loc
             IO_img XENV_img HL HCL).
  - intros HL. rewrite length_argv_Z in HL.
    exact (failed_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs AF AF_DRV FPR EXC VARGV OUT_loc ERR_loc XENV_loc LIB_loc
             IO_img XENV_img HL).
  - intros HL HCL. rewrite length_argv_Z in HL.
    exact (dir_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs AF AF_DRV MAL RDIR FPR EXC VARGV OUT_loc ERR_loc XENV_loc
             LIB_loc IO_img XENV_img HL HCL).
  - intros HL data HCL. rewrite length_argv_Z in HL. exact (FILE_G HL data HCL).
Qed.

End MainG.
