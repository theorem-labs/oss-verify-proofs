(* SPDX-License-Identifier: MIT *)
(** GzBDrv/D_drvG's [drv_gz] at [RTA], compress_fuzzer's main at RTA, for gzio:
    - the driver's contracts from the walks at [RTA] (close_ok, open_ok_fo, open_refused_ok, read_file_ok,
      read_dir_ok, fprintf_ok, fwrite_ok, exit_ok) and [rt_contracts]' malloc / free / memcpy;
    - their constant cells from ART: [rta_drv_g] (drv_consts) and [rta_icpt_g] (icpt_consts) here, compress_fuzzer's
      rta_drv / rta_icpt on gzio's io rows (A/TopA_iodefs, read through A/RT_io.rta_io), and 
      GzA/ArtIsnSn.rta_pf_consts;
    - the exit's: GzA/ArtXit.rta_xit (the exit's constant cells from ART) and GzA/IcptExitB.rta_exit_l
      (the exit contract on gzio's stdout lines);
    - still hypotheses: [VPRL] (GzB/IcptVpB.rta_vprintf_line, in RT_ART stages only); [fuzz_gz]; and the model side's
      premises of D_drvG. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_state RT_rep RT_artfacts RT_iclifts R_isPoisoned I_consts I_iodefs TopA_iodefs X_xdefs X_open X_close X_exit I_read I_fprintf I_fwrite I_vprintf L_libA X_trinit D_iface D_defs D_kit D_libiface D_clx D_trdefs D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require RT_io.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP MApiS MHarness MUniqA MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import SoLines ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require I_rtaGz ArtXit IcptExitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_drvG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma ro_cells_app_g : forall (m : mem) A cs1 cs2,
  ro_cells bsegs m A (cs1 ++ cs2) <-> ro_cells bsegs m A cs1 /\ ro_cells bsegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold ro_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app.
  split.
  - intros ((W1 & W2) & (B1 & B2)). rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros ((W1 & B1) & (W2 & B2)). rewrite (cells_bytes_length cs1 W1). tauto.
Qed.

Lemma ro_split1_g : forall (m : mem) A c cs, ro_cells bsegs m A (c :: cs) ->
  ro_cells bsegs m A [c] /\ ro_cells bsegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply ro_cells_app_g in H as [H1 H2].
  split; [exact H1|]. cbn [cells_size] in H2. rewrite Nat.add_0_r in H2. exact H2.
Qed.

(** The driver's constant cells at RTA: stderr's GOT and FILE pointers, the stack guard's and LLVMFuzzerInitialize's
    GOT cells, and the two diagnostic strings' blocks. *)
Lemma rta_drv_g : forall (Σ : rts RTA) m, ART RTA Σ m -> drv_consts m.
Proof.
  intros Σ m HA. pose proof (RT_io.rta_io Σ m HA) as IO.
  pose proof (af_got_lib RTA rta_art_facts Σ m HA) as (_ & GSSP).
  pose proof (io_ro_at m IO GOT_STDERR _ ltac:(io_in)) as G1. apply ro_split1_g in G1 as [G1 G2].
  pose proof (io_ro_at m IO STDERR_VAR _ ltac:(io_in)) as G3.
  pose proof (io_acc_at m IO LIT_BLK1 128 ltac:(io_in)) as B1. pose proof (io_acc_at m IO LIT_BLK2 128 ltac:(io_in)) as B2.
  unfold drv_consts, stderr_cells. split; [split; [exact G1 | exact G3]|]. split; [exact GSSP|]. split; [exact G2|].
  split; [apply (acc_sub bsegs m LIT_BLK1 128 S_SHORT 31 B1); unfold LIT_BLK1, S_SHORT; lia|].
  apply (acc_sub bsegs m LIT_BLK2 128 S_OVER 31 B2); unfold LIT_BLK2, S_OVER; lia.
Qed.

(** The interceptors' constant cells at RTA. *)
Lemma rta_icpt_g : forall (Σ : rts RTA) m, ART RTA Σ m -> icpt_consts m.
Proof.
  intros Σ m HA. pose proof (RT_io.rta_io Σ m HA) as IO.
  unfold icpt_consts. split; [exact (I_rtaGz.rta_inited Σ m HA)|].
  split; [exact (io_rw_at m IO g_REAL_read _ ltac:(io_in))|]. split; [exact (I_rtaGz.rta_m2s Σ m HA)|].
  split; [exact (io_acc_at m IO RS_PAD 16 ltac:(io_in))|].
  split; [exact (io_rw_at m IO g_REAL_fwrite _ ltac:(io_in))|].
  split; [exact (io_acc_at m IO LIT_BLK1 128 ltac:(io_in)) | exact (io_acc_at m IO LIT_BLK2 128 ltac:(io_in))].
Qed.

Section RtaG.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : MHandle.ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Monad.M GSt Z.
Variable i_init2 : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Monad.M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Monad.M GSt unit.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops emit).
Local Notation G := (gzst gptr DS IS).

Hypothesis RC : rt_contracts RTA.
(** GzB/IcptVpB.rta_vprintf_line, until that file is in the stage. *)
Hypothesis VPRL : vprintf_line_icontract RTA OUT_repA ERR_repA IO_FPA.
Hypothesis FUZZ : fuzz_gz gops hops gfuel gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepA.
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
(* (b') GzM layer (b68's MUniqHW, via D_modelG / D_drvG): inflateReset keeps the stream's blocks. *)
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

Theorem drv_gz_rta : forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
  gzio_name_ok fs /\ gzio_name_canon fs ->
  START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T_gz (call_abs dvalid vsnprintf) fs_end argv fs).
Proof using All.
  exact (drv_gz dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
           i_inflate i_reset i_end gfuel emit dvalid RTA OUT_repA ERR_repA IO_FPA XENVA XENV_FPA LIB_A
           rta_art_facts rta_drv_g (close_ok RTA rta_art_facts)
           (malloc_contract_ok_of RTA (rc_malloc RTA RC)) (free_contract_ok_of RTA (rc_free RTA RC))
           (free_null_contract_ok_of RTA (rc_free_null RTA RC)) (rc_memcpy RTA RC)
           (read_file_ok RTA rta_art_facts rta_icpt_g rip_proof) (read_dir_ok RTA rta_art_facts rta_icpt_g)
           (fprintf_ok RTA rta_art_facts rip_proof rta_shw rta_pf_consts) (fwrite_ok RTA rta_art_facts rta_icpt_g)
           (open_ok_fo RTA rta_art_facts) (open_refused_ok RTA rta_art_facts) VPRL
           (exit_ok RTA rta_art_facts ArtXit.rta_xit) IcptExitB.rta_exit_l
           OUT_locA ERR_locA XENV_locA LIB_A_loc (fun _ H => H) IO_imgA XENV_imgA tr_xenv_okA FUZZ ROWS PF80 OB WMAX
           OB0 WC WMAX_nn CAP U_IINIT_W DB_LEN IB_LEN IRES_BLK UW_PUTC_W UW_PUTS_W UW_FWRITE_W UW_FLUSH_W UW_SETPARAMS_W UW_PRINTF_W UC_CLOSE_W).
Qed.

End RtaG.
