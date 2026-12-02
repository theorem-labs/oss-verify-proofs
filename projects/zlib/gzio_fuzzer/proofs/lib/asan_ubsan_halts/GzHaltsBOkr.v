(* SPDX-License-Identifier: MIT *)
(** * GzHaltsBOkr — GzBT/GzHaltsB's two halting lemmas with the exit set narrowed to [Exits.ok_or_refused]

    [halts_core_of_srealizes_okr] and [gzio_halts_both_inst2_okr] are GzBT/GzHaltsB's [halts_core_of_srealizes]
    and [gzio_halts_both_inst2] with [AnyExit.codes] replaced by [Exits.ok_or_refused], and the trace set's exit
    fact [T_gz_exits] replaced by [D_topGOkr.T_gz_exits_okr].  The proofs are the same. *)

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
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBT Require Import GzHaltsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts Require Import D_topGOkr.

Local Notation IMG :=
  (mkImage Tgt_gzio_fuzzer_both.M.loaded_segments Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs).

Lemma halts_core_of_srealizes_okr : forall (T : list (list byte) -> Fs -> TSet) (lim : Z),
  (forall argv fs, no_kill (T argv fs)) -> (forall argv fs, exits_in OSSVerify.Core.Shapes.Exits.ok_or_refused (T argv fs)) ->
  (forall en inp, valid_entry IMG en inp -> valid_input inp ->
     srealizes (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
       (init_config (run_segments Tgt_gzio_fuzzer_both.M.loaded_segments inp (en_sp en) (en_mmap_base en))
          Tgt_gzio_fuzzer_both.M.init_pc Tgt_gzio_fuzzer_both.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en)
          (en_draw en) lim inp)
       (T (in_argv inp) (in_fs inp))) ->
  halts_core rz_cfg lim OSSVerify.Core.Shapes.Exits.ok_or_refused IMG.
Proof.
  intros T lim HNK HEX HS en inp Hve Hvi. pose proof (HS en inp Hve Hvi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_brk en_mmap_base en_draw] in Hr.
  exact (realizes_must_exit_in Tgt_gzio_fuzzer_both.M.loaded_segments OSSVerify.Core.Shapes.Exits.ok_or_refused _ _ sp brk mb rnd _
           inp _ (realizes_of_srealizes _ _ _ Hr) (HNK _ _) (HEX _ _)).
Qed.

Section HaltsBOkr.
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
Variable rc_of : list Z -> Fs -> Z.
Variable fs_of : Fs -> Fs.
Local Notation FZA := (fuzz_gz_all strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                         i_reset i_end gfuel emit).

Theorem gzio_halts_both_inst2_okr :
  (rt_contracts RTA -> FZA ->
   forall (argv : list (list byte)) (fs : Fs) (c : config), valid_argv argv ->
   gzio_name_ok fs /\ gzio_name_canon fs ->
   START RTA OUT_repA ERR_repA XENVA LIB_A argv fs c -> rz bsegs c (T_gz rc_of fs_of argv fs)) ->
  FZA ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused IMG.
Proof.
  intros DRV FZ. apply halts_allowed_T_scfg_budgets_of_core.
  apply (halts_core_of_srealizes_okr (T_gz rc_of fs_of) ShippedBudgets.lim_source (T_gz_no_kill rc_of fs_of)
           (T_gz_exits_okr rc_of fs_of)).
  intros en inp Hve Hvi.
  exact (StartupGzB.startup_gz_lim StartupGzCertB.HS_both_ok (T_gz rc_of fs_of)
           (fun argv fs _ => T_gz_nil rc_of fs_of argv fs) (DRV GzApiInstR1.RcaR.RCA FZ)
           ShippedBudgets.lim_source LIMIT_le_source en inp Hve Hvi (GzNameOk.name_ok inp Hvi)).
Qed.

End HaltsBOkr.
