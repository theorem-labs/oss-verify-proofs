(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_main.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 72 of its 107 lines of code are new or changed and 141 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzADrv/D_topG.v of this fuzz target, with its module paths changed; 20 of its 61 lines of code are new or changed and 66 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx B.D_trdefs B.D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.IcptVpB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzBDrv.DrvDefs GzBDrv.DrvDefsW GzBDrv.D_mainGW GzBDrv.D_fileGW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TopGW.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable rc_of_w : list Z -> Fs -> list bool -> Z.
Variable fs_of_w : list Z -> Fs -> list bool -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis CLS : close_contract RT.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis RFILE : read_icontract_file RT.
Hypothesis RDIR : read_icontract_dir RT.
Hypothesis FPR : fprintf_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis OPC : open_contract RT.
Hypothesis OPR : open_refused_contract RT.
Hypothesis FUZZ : fuzz_one_gW RT OUT_rep ERR_rep IO_FP LIB rc_of_w fs_of_w FSOK.
Hypothesis VPRL : GzB.IcptVpB.vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis EXCL : exit_contract_l RT OUT_rep ERR_rep XENV.
Hypothesis RC01 : forall d FS w, rc_of_w d FS w = 0 \/ rc_of_w d FS w = -1.
Hypothesis FSOK_of : forall d FS w, FSOK FS -> FSOK (fs_of_w d FS w).
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Theorem drv_realizes_gW : forall argvb fs, valid_argv argvb -> FSOK fs ->
  forall c, START RT OUT_rep ERR_rep XENV LIB argvb fs c -> rz bsegs c (T_gzW rc_of_w fs_of_w argvb fs).
Proof using AF AF_DRV CLS MAL FRE FRN MCP RFILE RDIR FPR FWR OPC OPR FUZZ VPRL EXC EXCL RC01 FSOK_of OUT_loc ERR_loc XENV_loc
  LIB_loc IO_img XENV_img XTR.
  intros argvb fs VARGV HFS.
  exact (main_realizesGW RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs rc_of_w fs_of_w AF AF_DRV MAL RDIR FPR OPC OPR EXC
           VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
           (file_cpsE_gW RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs rc_of_w fs_of_w FSOK AF AF_DRV CLS MAL FRE FRN MCP
              RFILE FPR FWR FUZZ VPRL EXC EXCL RC01 FSOK_of HFS VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR)).
Qed.

End TopGW.
