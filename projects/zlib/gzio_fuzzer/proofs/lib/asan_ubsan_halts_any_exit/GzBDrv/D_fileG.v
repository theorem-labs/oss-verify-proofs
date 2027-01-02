(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_file.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 30 of its 77 lines of code are new or changed and 129 lines of the source are left out. *)
(** * GzBDrv.D_fileG — gzio's file branch, from the input's open to the exit

    A/D_file's [file_cpsE] on [gz_file_trace]: compress's open-to-read start and read loop (A/D_file1, D_file2:
    no harness call), then either the too-big message (compress's walk, exit at the initial file system) or the
    done branch with gzio's harness calls (GzBDrv/D_file4G). This discharges D_mainG's [FILE_G]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_open D_rlkit D_loopdefs D_loop D_file1 D_file2 D_trpro D_file4 D_file.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_file4G.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma gft_toobig : forall rc_of fs_of (data : list byte) FS, 67108864 <= Z.of_nat (length data) ->
  gz_file_trace rc_of fs_of (map bv_unsigned data) FS = (mkCT 2 msg_too_big 2, FS).
Proof. intros rc_of fs_of data FS H. unfold gz_file_trace, zlength. rewrite length_map. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity. Qed.

Section FileG.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Variable FSOK : Fs -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis CLS : close_contract RT.
Hypothesis MAL : malloc_contract_ok RT.
Hypothesis FRE : free_contract_ok RT.
Hypothesis FRN : free_null_contract_ok RT.
Hypothesis MCP : memcpy_icontract RT e_memcpy.
Hypothesis RFILE : read_icontract_file RT.
Hypothesis FPR : fprintf_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FUZZ : fuzz_one_g RT OUT_rep ERR_rep IO_FP LIB rc_of fs_of FSOK.
Hypothesis VPRL : vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis EXCL : exit_contract_l RT OUT_rep ERR_rep XENV.
Hypothesis RC01 : forall d FS, rc_of d FS = 0 \/ rc_of d FS = -1.
Hypothesis FSOK_of : forall FS, FSOK FS -> FSOK (fs_of FS).
Hypothesis FSOK0 : FSOK fs.
Hypothesis VARGV : valid_argv argvb.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Theorem file_cpsE_g : Z.of_nat (length argvb) = 2 -> forall data, open_class (nth 1 (argv_Z argvb) []) fs = OCFile data ->
  cpsE bsegs (OPENED RT OUT_rep ERR_rep XENV LIB argvb fs)
    (evws (ct_chunks (fst (gz_file_trace rc_of fs_of (map bv_unsigned data) fs))))
    (EXIT (snd (gz_file_trace rc_of fs_of (map bv_unsigned data) fs))
          (ct_code (fst (gz_file_trace rc_of fs_of (map bv_unsigned data) fs)))).
Proof using AF AF_DRV CLS MAL FRE FRN MCP RFILE FPR FWR FUZZ VPRL EXC EXCL RC01 FSOK_of FSOK0 VARGV OUT_loc ERR_loc XENV_loc LIB_loc
  IO_img XENV_img XTR.
  intros HL data HCL.
  pose proof HCL as HCL'. rewrite nth1_argv_Z in HCL'. pose proof (oc_file _ _ _ HCL') as (_ & HDATA).
  eapply cps_cpsE; [exact (file_start RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data AF MAL VARGV OUT_loc ERR_loc XENV_loc
                             LIB_loc IO_img XENV_img HL HCL)|].
  eapply cps_cpsE; [exact (read_loop RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data HDATA AF AF_DRV MAL FRE MCP RFILE
                             OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img 0 65536)|].
  intros T c [HD|HT] Hk.
  - exact (done_cpsE_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data rc_of fs_of FSOK AF AF_DRV CLS MAL FRE FRN MCP FWR
             FUZZ VPRL EXC EXCL RC01 FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR FSOK0
             (RDONE_len RT OUT_rep ERR_rep XENV LIB argvb fs data c HD) T c HD Hk).
  - pose proof (RTOOBIG_len RT OUT_rep ERR_rep XENV LIB argvb fs data c HT) as Hbig.
    rewrite (gft_toobig rc_of fs_of data fs Hbig) in Hk |- *. unfold mkCT in Hk |- *.
    cbn [ct_chunks ct_code evws fst snd] in Hk |- *.
    exact (toobig_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data AF AF_DRV FPR EXC OUT_loc ERR_loc XENV_loc LIB_loc
             IO_img XENV_img T c HT Hk).
Qed.

End FileG.
