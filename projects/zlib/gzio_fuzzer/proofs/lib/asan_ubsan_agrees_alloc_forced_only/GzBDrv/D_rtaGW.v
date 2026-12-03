(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ITree Nodes RzCPS ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Layout A.Shadow B.RT_iface B.RT_state B.RT_rep B.RT_artfacts B.RT_iclifts B.R_isPoisoned B.I_consts B.I_iodefs B.TopA_iodefs B.X_xdefs B.X_open B.X_close B.X_exit B.I_read B.I_fprintf B.I_fwrite B.I_vprintf B.L_libA B.X_trinit B.D_iface B.D_defs B.D_kit B.D_libiface B.D_clx B.D_trdefs B.D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require B.RT_io.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzM.MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzB.SoLines GzB.ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzB.I_rtaGz GzB.ArtXit GzB.IcptExitB GzB.IcptVpB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.DrvTW GzBDrv.DrvDefs GzBDrv.DrvDefsW GzBDrv.D_topGW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma ro_cells_app_gW : forall (m : mem) A cs1 cs2,
  ro_cells bsegs m A (cs1 ++ cs2) <-> ro_cells bsegs m A cs1 /\ ro_cells bsegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold ro_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app.
  split.
  - intros ((W1 & W2) & (B1 & B2)). rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros ((W1 & B1) & (W2 & B2)). rewrite (cells_bytes_length cs1 W1). tauto.
Qed.

Lemma ro_split1_gW : forall (m : mem) A c cs, ro_cells bsegs m A (c :: cs) ->
  ro_cells bsegs m A [c] /\ ro_cells bsegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply ro_cells_app_gW in H as [H1 H2].
  split; [exact H1|]. cbn [cells_size] in H2. rewrite Nat.add_0_r in H2. exact H2.
Qed.

(** D_rtaG's [rta_drv_g]: the driver's constant cells at RTA. *)
Lemma rta_drv_gW : forall (Σ : rts RTA) m, ART RTA Σ m -> drv_consts m.
Proof.
  intros Σ m HA. pose proof (B.RT_io.rta_io Σ m HA) as IO.
  pose proof (af_got_lib RTA rta_art_facts Σ m HA) as (_ & GSSP).
  pose proof (io_ro_at m IO GOT_STDERR _ ltac:(io_in)) as G1. apply ro_split1_gW in G1 as [G1 G2].
  pose proof (io_ro_at m IO STDERR_VAR _ ltac:(io_in)) as G3.
  pose proof (io_acc_at m IO LIT_BLK1 128 ltac:(io_in)) as B1. pose proof (io_acc_at m IO LIT_BLK2 128 ltac:(io_in)) as B2.
  unfold drv_consts, stderr_cells. split; [split; [exact G1 | exact G3]|]. split; [exact GSSP|]. split; [exact G2|].
  split; [apply (acc_sub bsegs m LIT_BLK1 128 S_SHORT 31 B1); unfold LIT_BLK1, S_SHORT; lia|].
  apply (acc_sub bsegs m LIT_BLK2 128 S_OVER 31 B2); unfold LIT_BLK2, S_OVER; lia.
Qed.

(** D_rtaG's [rta_icpt_g]: the interceptors' constant cells at RTA. *)
Lemma rta_icpt_gW : forall (Σ : rts RTA) m, ART RTA Σ m -> icpt_consts m.
Proof.
  intros Σ m HA. pose proof (B.RT_io.rta_io Σ m HA) as IO.
  unfold icpt_consts. split; [exact (GzB.I_rtaGz.rta_inited Σ m HA)|].
  split; [exact (io_rw_at m IO g_REAL_read _ ltac:(io_in))|]. split; [exact (GzB.I_rtaGz.rta_m2s Σ m HA)|].
  split; [exact (io_acc_at m IO RS_PAD 16 ltac:(io_in))|].
  split; [exact (io_rw_at m IO g_REAL_fwrite _ ltac:(io_in))|].
  split; [exact (io_acc_at m IO LIT_BLK1 128 ltac:(io_in)) | exact (io_acc_at m IO LIT_BLK2 128 ltac:(io_in))].
Qed.

Section RtaGW.
Variable rc_of_w : list Z -> Fs -> list bool -> Z.
Variable fs_of_w : list Z -> Fs -> list bool -> Fs.
Hypothesis RC : rt_contracts RTA.
(** One harness call per word (GzADrv/D_brGW). *)
Hypothesis FUZZ : fuzz_one_gW RTA OUT_repA ERR_repA IO_FPA LIB_A rc_of_w fs_of_w gz_fs_ok.
Hypothesis RC01 : forall d FS w, rc_of_w d FS w = 0 \/ rc_of_w d FS w = -1.
Hypothesis FSOK_of : forall d FS w, gz_fs_ok FS -> gz_fs_ok (fs_of_w d FS w).

(** DRV at RTA, at may-fail. *)
Theorem drv_gzW_rta : forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
  gzio_name_ok fs /\ gzio_name_canon fs ->
  START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T_gzW rc_of_w fs_of_w argv fs).
Proof using All.
  intros argv fs c VARGV HFS HS.
  exact (drv_realizes_gW RTA OUT_repA ERR_repA IO_FPA XENVA XENV_FPA LIB_A rc_of_w fs_of_w gz_fs_ok rta_art_facts rta_drv_gW
           (close_ok RTA rta_art_facts) (malloc_contract_ok_of RTA (rc_malloc RTA RC)) (free_contract_ok_of RTA (rc_free RTA RC))
           (free_null_contract_ok_of RTA (rc_free_null RTA RC)) (rc_memcpy RTA RC)
           (read_file_ok RTA rta_art_facts rta_icpt_gW rip_proof) (read_dir_ok RTA rta_art_facts rta_icpt_gW)
           (fprintf_ok RTA rta_art_facts rip_proof rta_shw rta_pf_consts) (fwrite_ok RTA rta_art_facts rta_icpt_gW)
           (open_ok RTA rta_art_facts) (open_refused_ok RTA rta_art_facts) FUZZ GzB.IcptVpB.rta_vprintf_line
           (exit_ok RTA rta_art_facts GzB.ArtXit.rta_xit) GzB.IcptExitB.rta_exit_l RC01 FSOK_of
           OUT_locA ERR_locA XENV_locA LIB_A_loc IO_imgA XENV_imgA tr_xenv_okA argv fs VARGV HFS c HS).
Qed.

End RtaGW.
