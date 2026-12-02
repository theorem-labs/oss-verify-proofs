(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ITree Nodes RzCPS Ceiling ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts X_xdefs D_iface D_defs I_iodefs L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarness MUniqA MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MUniqIW MRowsInst MIsInvInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWApi MWCompTop MWInst MWRowsG MWRowsGUW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT DrvDefs D_modelG D_rtaG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** The instance's node relation lies inside the root one. *)
Lemma gnstepA_nstep : forall n mo rsp mo' evs, gnstepA n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs H. exact (GzioNodesFO.nstep_fo_sub _ _ _ _ _ (gnstepA_fo _ _ _ _ _ H)). Qed.

Section InstG.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable emit : list Z -> OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.Monad.M GSt unit.
Local Notation gops := (gzops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
                               gm_i_inflate gm_i_reset gm_i_end).
Local Notation hops := (hzops emit).
Local Notation DSINV := (hd_dsinv mi_dsinv mi_dlive mi_dbud).
Local Notation OBOUND := (MWCompTop.obound mi_dbud 23 105).
Local Notation WCOST := (MWCompTop.wcost 5 23 105).   (* zlib 1.4: wcost takes HB0 (the Z_FINISH reserve) *)

Hypothesis RC : rt_contracts RTA.
Hypothesis VPRL : vprintf_line_icontract RTA OUT_repA ERR_repA IO_FPA.
Hypothesis FUZZ : fuzz_gz gops hops gfuel gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepA.
Hypothesis PF80 : pf80 vsnprintf.

Theorem drv_gz_inst : forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
  gzio_name_ok fs /\ gzio_name_canon fs ->
  START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T_gz (call_abs gm_dvalid vsnprintf) fs_end argv fs).
Proof using GFUEL RC VPRL FUZZ PF80.
  exact (@drv_gz_rta CE__ GDS GIS gm_isinv gm_dblocks gm_iblocks DSINV OBOUND WCOST gm_strerror vsnprintf gm_d_init2
           gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel emit gm_dvalid
           RC VPRL FUZZ
           (gm_api_rows vsnprintf gfuel GFUEL) PF80 138 (105 * KMAX + 114) gm_ob0 gm_wc ltac:(unfold KMAX; lia) gm_cap
           (u_iinit_w_inst gnstepA) gm_db_len ib_len_inst
           (fun is => f_equal (map MHandle.ablk) (i_reset_blk_inst is))
           (guw_putc vsnprintf gfuel GFUEL gnstepA gnstepA_nstep) (guw_puts vsnprintf gfuel GFUEL gnstepA gnstepA_nstep)
           (guw_fwrite vsnprintf gfuel GFUEL gnstepA gnstepA_nstep) (guw_flush vsnprintf gfuel GFUEL gnstepA gnstepA_nstep)
           (guw_setparams vsnprintf gfuel GFUEL gnstepA gnstepA_nstep)
           (guw_printf vsnprintf gfuel GFUEL gnstepA gnstepA_nstep)
           (guc_close_w vsnprintf gfuel GFUEL gnstepA gnstepA_nstep 138 (105 * KMAX + 114)
              (gm_wc 5 ltac:(unfold KMAX; lia)) gm_cap)).
Qed.

End InstG.
