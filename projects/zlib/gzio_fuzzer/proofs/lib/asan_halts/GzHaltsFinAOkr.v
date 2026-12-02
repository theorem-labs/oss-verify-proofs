(* SPDX-License-Identifier: MIT *)
(** * GzHaltsFinAOkr — the gzio ASan halts row with the exit set narrowed to [Exits.ok_or_refused]

    [gzio_halts_fin_okr] is GzAT/GzHaltsFinA's [gzio_halts_fin] with [AnyExit.codes] replaced by
    [Exits.ok_or_refused]: it applies [GzHaltsTopAOkr.gzio_halts_asm_okr] to the same arguments the original
    gives [GzHaltsTopA.gzio_halts_asm] (GzHaltsFinA's VSN notation written out, its fuel, its lemmas, and its
    section lemma [fin_cases] at [emit]).  [gzio_halts_asan_okr] is GzHaltsFinA's [gzio_halts_asan] with the
    same change. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import I_iodefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarness MUniqH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow RT_iface RT_rep RT_artfacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import GzContractsA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require IcptVpA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzDeflCallsA GzWriteContractsA GzWriteCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAS Require Import GzCloseContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require PiecesA GzPf80A.
(* the models are GzADrv/D_instGFacts' (GzW/DInstance and
   GzInst/GzModels, whose facts the fills below take by [exact]). *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzEnvA GzObsA GzZrdA GzZriA GzFkA GzStackA GzCalleeTabA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzDeflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require Import GzStkbA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessDefsP HarnessEpiP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require Import DrvDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzADrv Require D_instGFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzHaltsA GzHaltsCloseA GzDeflIoA2 GzCompPremA GzCase11Fill
  GzHaltsTopA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAInst Require GzDParamsDinvAM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require IcptSnA I_rtaGz ArtIsn ArtIsnSn.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzC3A Require IVsn IVsnBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require HarnessCase11S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAT Require GzHaltsFinA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts Require GzHaltsTopAOkr.

Theorem gzio_halts_fin_okr : forall emit : list Z -> M GSt unit,
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).
Proof.
  intros emit.
  exact (GzHaltsTopAOkr.gzio_halts_asm_okr (PiecesA.gvs_of PiecesA.FPP_gz) GzHaltsFinA.gz_fuel_fin
           GzHaltsFinA.gfuel_fin emit GzHaltsFinA.vprl_fin GzPf80A.pf80_gvsA GzHaltsFinA.fin_herr
           GzHaltsFinA.fin_psi_lo GzHaltsFinA.fin_psi_hi GzHaltsFinA.fin_wra GzHaltsFinA.fin_defla
           GzHaltsFinA.fin_dresa GzHaltsFinA.fin_inita (GzHaltsFinA.fin_cases emit)).
Qed.

(** The row closed at the trivial emit (the statement does not mention emit), as GzHaltsFinA's [gzio_halts_asan]. *)
Theorem gzio_halts_asan_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused
    (mkImage Tgt_gzio_fuzzer_asan.M.loaded_segments Tgt_gzio_fuzzer_asan.M.init_pc Tgt_gzio_fuzzer_asan.M.phdrs).
Proof. exact (gzio_halts_fin_okr (fun _ => mret tt)). Qed.
