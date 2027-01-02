(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_file.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 31 of its 78 lines of code are new or changed and 129 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzADrv/D_fileG.v of this fuzz target, with its module paths changed; 36 of its 85 lines of code are new or changed and 29 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx B.D_open B.D_rlkit B.D_loopdefs B.D_loop B.D_file1 B.D_file2 B.D_trpro B.D_file4 B.D_file.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.SoLines GzA.RzCPSI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.IcptVpB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzBDrv.DrvDefs GzBDrv.DrvDefsW GzBDrv.D_file4GW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma gftW_toobig : forall rc_of_w fs_of_w (data : list byte) FS ws, 67108864 <= Z.of_nat (length data) ->
  gz_file_traceW rc_of_w fs_of_w (map bv_unsigned data) FS ws = (mkCT 2 msg_too_big 2, FS).
Proof.
  intros rc_of_w fs_of_w data FS ws H. unfold gz_file_traceW, zlength. rewrite length_map.
  rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

Section FileGW.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Variable fs : Fs.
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
Hypothesis FPR : fprintf_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FWR : fwrite_stderr_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis FUZZ : fuzz_one_gW RT OUT_rep ERR_rep IO_FP LIB rc_of_w fs_of_w FSOK.
Hypothesis VPRL : GzB.IcptVpB.vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis EXCL : exit_contract_l RT OUT_rep ERR_rep XENV.
Hypothesis RC01 : forall d FS w, rc_of_w d FS w = 0 \/ rc_of_w d FS w = -1.
Hypothesis FSOK_of : forall d FS w, FSOK FS -> FSOK (fs_of_w d FS w).
Hypothesis FSOK0 : FSOK fs.
Hypothesis VARGV : valid_argv argvb.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Notation gftW d ws := (gz_file_traceW rc_of_w fs_of_w d fs ws).

Theorem file_cpsE_gW : Z.of_nat (length argvb) = 2 -> forall data, open_class (nth 1 (argv_Z argvb) []) fs = OCFile data ->
  cpsIE bsegs (OPENED RT OUT_rep ERR_rep XENV LIB argvb fs)
    (fun ws => evws (ct_chunks (fst (gftW (map bv_unsigned data) ws))))
    (fun ws => EXIT (snd (gftW (map bv_unsigned data) ws)) (ct_code (fst (gftW (map bv_unsigned data) ws)))).
Proof using AF AF_DRV CLS MAL FRE FRN MCP RFILE FPR FWR FUZZ VPRL EXC EXCL RC01 FSOK_of FSOK0 VARGV OUT_loc ERR_loc XENV_loc LIB_loc
  IO_img XENV_img XTR.
  intros HL data HCL.
  pose proof HCL as HCL'. rewrite nth1_argv_Z in HCL'. pose proof (oc_file _ _ _ HCL') as (_ & HDATA).
  eapply cps_cpsIE; [exact (file_start RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data AF MAL VARGV OUT_loc ERR_loc XENV_loc
                              LIB_loc IO_img XENV_img HL HCL)|].
  eapply cps_cpsIE; [exact (read_loop RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data HDATA AF AF_DRV MAL FRE MCP RFILE
                              OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img 0 65536)|].
  intros T c [HD|HT] Hk.
  - exact (done_cpsE_gW RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data rc_of_w fs_of_w FSOK AF AF_DRV CLS MAL FRE FRN MCP
             FWR FUZZ VPRL EXC EXCL RC01 FSOK_of OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR FSOK0
             (RDONE_len RT OUT_rep ERR_rep XENV LIB argvb fs data c HD) T c HD Hk).
  - (* the same for every word: no call *)
    pose proof (RTOOBIG_len RT OUT_rep ERR_rep XENV LIB argvb fs data c HT) as Hbig.
    refine (realizes_alt_const bsegs (@nil (list bool)) _ (evws (ct_chunks (fst (mkCT 2 msg_too_big 2, fs)))) _
              (EXIT (snd (mkCT 2 msg_too_big 2, fs)) (ct_code (fst (mkCT 2 msg_too_big 2, fs)))) T c _ _ Hk _).
    { intros ws. rewrite (gftW_toobig rc_of_w fs_of_w data fs ws Hbig). reflexivity. }
    { intros ws c' H. rewrite (gftW_toobig rc_of_w fs_of_w data fs ws Hbig). exact H. }
    clear Hk T. intros T Hk. unfold mkCT in Hk |- *. cbn [ct_chunks ct_code evws fst snd] in Hk |- *.
    exact (toobig_cpsE RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb fs data AF AF_DRV FPR EXC OUT_loc ERR_loc XENV_loc LIB_loc
             IO_img XENV_img T c HT Hk).
Qed.

End FileGW.
