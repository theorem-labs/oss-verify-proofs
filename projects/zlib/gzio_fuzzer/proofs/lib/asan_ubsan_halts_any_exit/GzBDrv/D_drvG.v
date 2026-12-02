(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_main.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 90 of its 125 lines of code are new or changed and 141 lines of the source are left out. *)
(** * GzBDrv.D_drvG — DRV in GzBT/GzHaltsB's shape, over any runtime, at the ASan instance

    [drv_gz]: from START with valid argv and a file system keeping GzSt's two name premises, gzio_fuzzer's ASan run
    strongly realizes [T_gz (call_abs dvalid vsnprintf) fs_end] (GzBDrv/DrvT: the driver's branches, each harness call
    printing [dec_line] of its result, the file system threading from call to call).  It composes:
    - GzBDrv/D_topG's [drv_realizes_g] (the driver's walk, at the per-call contract [fuzz_one_g]);
    - GzBDrv/D_brG's [fuzz_one_g_of_gz] (that contract from [fuzz_gz]);
    - GzBDrv/D_modelG's [model_g] (D_brG's [MODEL], from (A1) and the warm heap and transfer);
    - [call_abs] is 0 or -1, and [fs_end] keeps the name premises.
    [T_gz_no_kill] / [T_gz_exits] (D_topG) are [T_NOKILL] / [T_EXITS] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v at this [T].
    What is left are the section's hypotheses: the driver's contracts at the runtime (at RTA: compress's
    main for gzio, with the line and exit contracts), [fuzz_gz], and the model side's
    premises of [ok_fuzz_one_w] / [h_fuzz_one_p] at the instance. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_trdefs D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP MApiS MHarness MUniqA MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_topG D_brG D_modelG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma call_abs_01 : forall dvalid vsnprintf d FS, call_abs dvalid vsnprintf d FS = 0 \/ call_abs dvalid vsnprintf d FS = -1.
Proof. intros dvalid vsnprintf d FS. unfold call_abs. cbv zeta. destruct (run_ops_abs _ _ _ _); [right| left]; reflexivity. Qed.

Lemma fs_end_ok : forall FS, gz_fs_ok FS -> gz_fs_ok (fs_end FS).
Proof.
  intros FS H. unfold fs_end. destruct (fs_under FS GZP) eqn:U; [exact H|].
  apply fsok_of_notunder. rewrite h_under_remove, h_under_set. exact U.
Qed.

Section DrvG.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : MHandle.ISInv IS}.
(** The model (GzBT/GzHaltsB's functions at one ceiling) and the harness's line. *)
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> Monad.M GSt unit.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops emit).
Local Notation G := (gzst gptr DS IS).

(** The runtime and the driver's world. *)
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.

(** The driver's contracts (A/D_main's, the open at forced_only, gzio's line and exit contracts). *)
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
Hypothesis OPCF : open_contract_fo RT.
Hypothesis OPR : open_refused_contract RT.
Hypothesis VPRL : vprintf_line_icontract RT OUT_rep ERR_rep IO_FP.
Hypothesis EXC : exit_contract RT XENV OUT_rep ERR_rep.
Hypothesis EXCL : exit_contract_l RT OUT_rep ERR_rep XENV.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis LIB_A_of : forall m, LIB m -> L_libA.LIB_A m.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

(** The harness's contract ([fuzz_gz], at the ASan instance). *)
Hypothesis FUZZ : fuzz_gz gops hops gfuel gaddr genvA gframeA gclientA clA_live clA_frames RT gnstepA.

(** The model side's premises ([ok_fuzz_one_w], [h_fuzz_one_p]): the allocator and inflateInit2 from the warm heap. *)
Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Hypothesis PF80 : pf80 vsnprintf.
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.
Hypothesis U_IINIT_W : u_iinit_w iblocks i_init2 gnstepA.
Hypothesis DB_LEN : forall d, (length (dblocks d) <= 5)%nat.
Hypothesis IB_LEN : forall i, (length (iblocks i) <= 5)%nat.
(* (b') GzM layer (b68's MUniqHW, via D_modelG): inflateReset keeps the stream's blocks, met by the instance. *)
Hypothesis IRES_BLK : forall is, MHandle.iblk iblocks (i_reset is) = MHandle.iblk iblocks is.
Local Notation UW f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel gnstepA dvalid).
Hypothesis UW_PUTC_W : UW uw_putc_w.
Hypothesis UW_PUTS_W : UW uw_puts_w.
Hypothesis UW_FWRITE_W : UW uw_fwrite_w.
Hypothesis UW_FLUSH_W : UW uw_flush_w.
Hypothesis UW_SETPARAMS_W : UW uw_setparams_w.
Hypothesis UW_PRINTF_W : UW uw_printf_w.
(** gzclose's progress from the warm heap (MUniqHW's [uc_close_w]; D_modelG proves the model's progress from it). *)
Hypothesis UC_CLOSE_W : MUniqHW.uc_close_w dblocks iblocks dsinv obound strerror vsnprintf d_init2 d_deflate d_reset
                         d_params d_end i_init2 i_inflate i_reset i_end gfuel gnstepA OB WMAX.

Local Notation T := (T_gz (call_abs dvalid vsnprintf) fs_end).

Theorem fuzz_one_g_gz : fuzz_one_g RT OUT_rep ERR_rep IO_FP LIB (call_abs dvalid vsnprintf) fs_end gz_fs_ok.
Proof using AF FUZZ OUT_loc ERR_loc LIB_loc LIB_A_of IO_img ROWS PF80 OB0 WC WMAX_nn CAP U_IINIT_W DB_LEN IB_LEN
  IRES_BLK UW_PUTC_W UW_PUTS_W UW_FWRITE_W UW_FLUSH_W UW_SETPARAMS_W UW_PRINTF_W UC_CLOSE_W.
  exact (fuzz_one_g_of_gz gops hops gfuel RT OUT_rep ERR_rep IO_FP LIB (call_abs dvalid vsnprintf) fs_end gz_fs_ok AF FUZZ
           (model_g dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
              i_inflate i_reset i_end gfuel emit dvalid ROWS PF80 OB WMAX OB0 WC WMAX_nn CAP U_IINIT_W DB_LEN
              IB_LEN IRES_BLK UW_PUTC_W UW_PUTS_W UW_FWRITE_W UW_FLUSH_W UW_SETPARAMS_W UW_PRINTF_W UC_CLOSE_W)
           OUT_loc ERR_loc LIB_loc IO_img LIB_A_of).
Qed.

Theorem drv_gz : forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
  gzio_name_ok fs /\ gzio_name_canon fs ->
  START RT OUT_rep ERR_rep XENV LIB argv fs c -> rz bsegs c (T argv fs).
Proof using All.
  intros argv fs c VARGV HFS HS.
  exact (drv_realizes_g RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB (call_abs dvalid vsnprintf) fs_end gz_fs_ok AF AF_DRV
             CLS MAL FRE FRN MCP RFILE RDIR FPR FWR OPCF OPR fuzz_one_g_gz VPRL EXC EXCL (call_abs_01 dvalid vsnprintf)
             fs_end_ok OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR argv fs VARGV HFS c HS).
Qed.

End DrvG.
