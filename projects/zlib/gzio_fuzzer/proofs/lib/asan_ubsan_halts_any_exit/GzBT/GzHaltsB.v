(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require AsanInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface RT_rep RT_artfacts D_defs I_iodefs X_xdefs L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require GzNameOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBInst Require Import GzEnvB GzObsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBDrv Require Import DrvT D_topG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require StartupGzB StartupGzCertB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAT Require Import RzMustExitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require GzApiInstR1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation IMG :=
  (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).

(** The start-up certificate's limit is at or below the row's source budget (both are [source_alloc_limit]). *)
Lemma LIMIT_le_source : AsanInit.LIMIT <= ShippedBudgets.lim_source.
Proof. vm_compute. discriminate. Qed.

(** Halting at [rz_cfg] at budget [lim], from a realization of [T] over the run's list at every valid start (A's
    lemma at the B image, in GzAT/RzMustExitA's run_segments form). *)
Lemma halts_core_of_srealizes : forall (T : list (list byte) -> Fs -> TSet) (lim : Z),
  (forall argv fs, no_kill (T argv fs)) -> (forall argv fs, exits_in AnyExit.codes (T argv fs)) ->
  (forall en inp, valid_entry IMG en inp -> valid_input inp ->
     srealizes (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       (init_config (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
          Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en)
          (en_draw en) lim inp)
       (T (in_argv inp) (in_fs inp))) ->
  halts_core rz_cfg lim AnyExit.codes IMG.
Proof.
  intros T lim HNK HEX HS en inp Hve Hvi. pose proof (HS en inp Hve Hvi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in Hr.
  exact (realizes_must_exit_in Tgt_gzio_fuzzer_both.M.loaded_segments AnyExit.codes _ _ sp brk mb rnd _ inp _
           (realizes_of_srealizes _ _ _ Hr) (HNK _ _) (HEX _ _)).
Qed.

Section HaltsB.
Context {DS : Type}.
(** The model functions (those that allocate or free take the ceiling), as A's. *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt ((IRealS.istate gptr) + Z).
Variable i_inflate : (IRealS.istate gptr) -> list Z -> Z -> M GSt ((IRealS.istate gptr) * Z * list Z * Z * option (list Z)).
Variable i_reset : (IRealS.istate gptr) -> (IRealS.istate gptr).
Variable i_end : Ceiling -> (IRealS.istate gptr) -> M GSt Z.
Variable gfuel : nat.
Variable emit : list Z -> M GSt unit.

Local Notation GOPS CE :=
  (@gzops CE DS (IRealS.istate gptr) strerror vsnprintf (d_init2 CE) d_deflate d_reset d_params (d_end CE) (i_init2 CE)
     i_inflate i_reset (i_end CE)).

(** The harness's contract at LLVMFuzzerTestOneInput at every ceiling, at the B instance. *)
Definition fuzz_gz_all : Prop :=
  forall CE, fuzz_gz (GOPS CE) (hzops emit) gfuel gaddr genvA gframeA gclientA clA_live clA_frames RTA gnstepA.

(** The reference call's projections ([T_gz]'s). *)
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.

(** The halts row at the B image from DRV (over the run's list) and the harness contract at every ceiling. *)
Theorem gzio_halts_both_inst2 :
  (rt_contracts RTA -> fuzz_gz_all ->
   forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
   gzio_name_ok fs /\ gzio_name_canon fs ->
   START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T_gz rc_of fs_of argv fs)) ->
  fuzz_gz_all ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes IMG.
Proof.
  intros DRV FZ. apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_of_srealizes (T_gz rc_of fs_of) ShippedBudgets.lim_source (T_gz_no_kill rc_of fs_of)
           (T_gz_exits rc_of fs_of)).
  intros en inp Hve Hvi.
  exact (StartupGzB.startup_gz_lim StartupGzCertB.HS_both_ok (T_gz rc_of fs_of)
           (fun argv fs _ => T_gz_nil rc_of fs_of argv fs) (DRV GzApiInstR1.RcaR.RCA FZ)
           ShippedBudgets.lim_source LIMIT_le_source en inp Hve Hvi (GzNameOk.name_ok inp Hvi)).
Qed.

End HaltsB.
